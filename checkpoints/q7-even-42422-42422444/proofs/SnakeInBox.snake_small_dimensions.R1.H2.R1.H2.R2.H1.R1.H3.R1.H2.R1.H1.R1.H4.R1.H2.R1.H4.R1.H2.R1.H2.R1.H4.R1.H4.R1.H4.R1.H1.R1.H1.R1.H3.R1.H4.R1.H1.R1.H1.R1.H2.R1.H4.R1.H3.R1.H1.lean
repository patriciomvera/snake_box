import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s38900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260721) (lf 6493974566855176880140) (lf 57349)) (node (lf 846764701413179532) (lf 136354475335800) (lf 7969903275824812474438) (lf 846764701413179532)) (node (lf 105565935485086) (lf 819754095341912116) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245099679) (lf 1103492969312894996) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9740205138888510980100) (lf 3457383) (lf 909831588266197012) (lf 9740205138888510980100)) (node (lf 55528894275589) (lf 8855256894083166552088) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 8486466144289054965814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1103500666968145956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 1026904286984699928) (lf 114359276273686) (lf 5436219409)) (node (lf 97318390292621) (lf 98966516351028) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 963880278534307912) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1103496271471706186) (lf 2056371) (lf 2056371))) (node (node (lf 118209782145171) (lf 1026919677798285323) (lf 8191264186018032074788) (lf 118209782145171)) (node (lf 417827) (lf 8412526040109193527340) (lf 417827) (lf 417827)) (node (lf 48934106488855) (lf 1035953265735155812) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 8191075019440519381000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335429) (lf 3473723) (lf 7969759128750899150860) (lf 1335429)) (node (lf 14966579351) (lf 136347495776267) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 8486403092794760036404) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564909264) (lf 1103492969447112726) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1663115) (lf 3391859) (lf 122055723565076) (lf 1663115)) (node (lf 125906229436549) (lf 900803495471939608) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1026920777712959542) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960551) (lf 16443031590) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 98966515908619) (lf 118757591285786) (lf 1812127763)) (node (lf 7449485359) (lf 123158188490816) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1035937872572366920) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 16846143582) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945329673) (lf 1026920777309929479) (lf 118758396592166) (lf 48929945329673)) (node (lf 12685058197) (lf 7896071249239915102252) (lf 12685058197) (lf 12685058197)) (node (lf 8191327264458147414166) (lf 1103469878763061256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 7969741112153366380552) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 5903633724897170210836) (lf 2483101701)) (node (lf 123705863938201) (lf 1080949682677350424) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 1035951071677956148) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130514567479771162) (lf 15369789603) (lf 15369789603))) (node (node (lf 253969) (lf 3383707) (lf 7969732112650693017622) (lf 253969)) (node (lf 127005875298467) (lf 123155503726616) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 9150485886046581620800) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 1130514568956166192) (lf 1974385) (lf 1974385))) (node (node (lf 1677893637) (lf 126454307012619) (lf 12751994912) (lf 1677893637)) (node (lf 35737416622125) (lf 1026938373254447190) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206673) (lf 1026938369899003990) (lf 15101206673) (lf 15101206673)) (node (lf 1153058410315284696) (lf 5903624711100845686792) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805780629) (lf 963880277192015879) (lf 108863462883376) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 981902378054369324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1130522262853320712) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162395) (lf 12751798280) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 87970862596116) (lf 13221666949)) (node (lf 2886000675) (lf 7379508360984463310872) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 1008911881861595190) (lf 15369576645) (lf 15369576645)) (node (lf 61029808365607) (lf 1130514567882424352) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433735) (lf 85772108619800) (lf 7305793441184017317910) (lf 1433735)) (node (lf 96218878664867) (lf 900814493943660588) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698504387) (lf 1080987068757049408) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 2056382) (lf 974899) (lf 974899))) (node (node (lf 30238247673875) (lf 1026915282369413164) (lf 855777398694952996) (lf 30238247673875)) (node (lf 12953460909) (lf 1035953269090599012) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 1117018066544164964) (lf 14698569923) (lf 14698569923)) (node (lf 17248952545) (lf 7231799291609604079624) (lf 17248952545) (lf 17248952545))) (node (node (lf 981871590655615114) (lf 1117010364392734806) (lf 999910180702109770) (lf 981871590655615114)) (node (lf 1116998272919437464) (lf 1026915280154820652) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610245066907) (lf 134702926233612) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 8781559980984648679432) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548869) (lf 3424565) (lf 87970325725196) (lf 548869)) (node (lf 6375612447) (lf 1080989263955099748) (lf 118760544075846) (lf 6375612447)) (node (lf 21475369008) (lf 7896071253637961613364) (lf 21475369008) (lf 21475369008)) (node (lf 1008928926708908190) (lf 16845537300) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 10268844169) (lf 3457387) (lf 7305793440084505690132) (lf 10268844169)) (node (lf 11611185315) (lf 981890282084106264) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 123159933534262) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 1130534359360454692) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940557) (lf 83571944275992) (lf 130851950936086) (lf 14026940557)) (node (lf 103915728511141) (lf 900819991501799478) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 119860190068808) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 16845979722) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7896026202252887867526) (lf 98963160465419) (lf 7969759143044550311974) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 9150395803058917769260) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1117018059967381604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 855774098280972296) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3408193) (lf 96766418878476) (lf 1335431)) (node (lf 35736342749209) (lf 1117024658312331376) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197630113) (lf 1008923976355463220) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214162190496) (lf 16442900502) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 7453178242589612261398) (lf 9887652990688889487364)) (node (lf 56628540137507) (lf 1008923974476415000) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 8855473083357955145782) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 138001461362730) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 100066028249142) (lf 90170691190816) (lf 10403094675)) (node (lf 11879702699) (lf 1080969474155085888) (lf 11879702699) (lf 11879702699)) (node (lf 1513271052884099088) (lf 1117002666804592712) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 5903588682303826657288) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638421454856) (lf 1116992772206690358) (lf 972881984525893674) (lf 10330573015638421454856)) (node (lf 30239992635415) (lf 8486367059599694495788) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130494775062216712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 7453250292487068925960) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 7305586274501646270484) (lf 4630618117)) (node (lf 123705863905425) (lf 7084324427007554584600) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161633475) (lf 1026919678201331764) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130534358689366042) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3506559) (lf 7969741119849947774998) (lf 385055)) (node (lf 1450151) (lf 1026904285038542872) (lf 1450151) (lf 1450151)) (node (lf 119311039013001) (lf 8486466149786613104704) (lf 119311039013001) (lf 119311039013001)) (node (lf 202317723467824) (lf 16443113520) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 86321931657363) (lf 131951865233419) (lf 8191237162221244547104) (lf 86321931657363)) (node (lf 62125695672337) (lf 1117010365802020950) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178546321) (lf 8855473100950141190230) (lf 132505178546321) (lf 132505178546321)) (node (lf 2105589) (lf 7305577260705321746440) (lf 2105589) (lf 2105589))) (node (node (lf 10805780617) (lf 123158725189704) (lf 118759067680816) (lf 10805780617)) (node (lf 12953510041) (lf 8855401020266358947884) (lf 12953510041) (lf 12953510041)) (node (lf 119311441666201) (lf 16845438984) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293467) (lf 7969876220142187741192) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3244383) (lf 7969732111551181389844) (lf 73735)) (node (lf 11476967587) (lf 8412526029114077249560) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 8855301946572114755638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219142) (lf 16442982432) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695919) (lf 774702707851493400) (lf 8191237156723686408214) (lf 1695919)) (node (lf 94569476931722) (lf 1026915283510263852) (lf 94569476931722) (lf 94569476931722)) (node (lf 13624713357) (lf 8855464081656258527296) (lf 13624713357) (lf 13624713357)) (node (lf 1666396739890462770) (lf 1103500669115629636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832447000599) (lf 1116987273641295879) (lf 7969786163542802956324) (lf 47832447000599)) (node (lf 132504104607917) (lf 126454307045478) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973368901) (lf 131956025983082) (lf 5973368901) (lf 5973368901)) (node (lf 3162371) (lf 7969669054559328321544) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638235) (lf 14630871146) (lf 1071971073275052112) (lf 103914654638235)) (node (lf 21072527386) (lf 8855473077860397006892) (lf 21072527386) (lf 21072527386)) (node (lf 1126021967331803290) (lf 1130514566540247052) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162411) (lf 8781623031379431981064) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 90169349013516) (lf 548875)) (node (lf 10805829787) (lf 1117018059967332363) (lf 7969930299621600002122) (lf 10805829787)) (node (lf 106115691421873) (lf 8486367063997741006900) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490649) (lf 1130494776001740822) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1138699) (lf 3309935) (lf 7969885233938512265236) (lf 1138699)) (node (lf 12148121765) (lf 864774698452910104) (lf 12148121765) (lf 12148121765)) (node (lf 127008023109831) (lf 1080983769551077430) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355938164155175485482) (lf 138001461329958) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14027071633) (lf 1080947482513244184) (lf 909831588668850202) (lf 14027071633)) (node (lf 846773498580123812) (lf 1026920781068402742) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 1035951073020133448) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 16443375696) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 1080962875944468532) (lf 7674737338654227218470) (lf 18143619768341)) (node (lf 29140480991253) (lf 981884785868062764) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 9150666050922397696102) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 7969732104954111623176) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7969885229540465754124) (lf 1597579)) (node (lf 1297071879269629968) (lf 864776900563173400) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033730115) (lf 8855401024664405458996) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 1130493676758532122) (lf 6778806307) (lf 6778806307))) (node (node (lf 10537279629) (lf 3449251) (lf 7453205264187376533526) (lf 10537279629)) (node (lf 10847144912192639614982) (lf 8855401009271242670104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 9150666024534118629430) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058063) (lf 1103500667370799146) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 117658214260822) (lf 91270202834976) (lf 12013723795)) (node (lf 11745452199) (lf 123158725361736) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 119861129592918) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 6493884492663606050824) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507029) (lf 963875882702389312) (lf 7969903260431649685546) (lf 119307280507029)) (node (lf 1396180759362289686) (lf 7896107278036934131756) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 5973401625) (lf 134702926200840) (lf 5973401625) (lf 5973401625)) (node (lf 3227927) (lf 7231916385199915925512) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 855768601528057876) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 1008900884731887640) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4899512387) (lf 8855473082258443518004) (lf 4899512387) (lf 4899512387)) (node (lf 1603336999258325028) (lf 1130494776672829472) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187975) (lf 94567060045835) (lf 7453250300183650320406) (lf 1187975)) (node (lf 1351817) (lf 8855473066865280729112) (lf 1351817) (lf 1351817)) (node (lf 972888033719779464) (lf 123159933616192) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 141303419117745) (lf 138001998397510) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516339626117) (lf 136349911965816) (lf 8191246169420499304480) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 14631010410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 712787) (lf 9150666042126304673878) (lf 712787) (lf 712787)) (node (lf 7986864223) (lf 8191020976244990836744) (lf 7986864223) (lf 7986864223))) (node (node (lf 7969714099905612644488) (lf 109960223342664) (lf 1071964476205285444) (lf 7969714099905612644488)) (node (lf 16711606425) (lf 119858311020588) (lf 16711606425) (lf 16711606425)) (node (lf 136904298930329) (lf 1103472078054785036) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277089) (lf 7674737322161552801800) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3514795) (lf 6494019607249497178132) (lf 1122439)) (node (lf 12013854883) (lf 9150395792063801491480) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 1008916279908171830) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 1130494776941264932) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 819738704125280280) (lf 7969885235038023893014) (lf 2214731789)) (node (lf 26941055131661) (lf 819754098697355316) (lf 26941055131661) (lf 26941055131661)) (node (lf 13960298636) (lf 9150620994035402981440) (lf 13960298636) (lf 13960298636)) (node (lf 2007251) (lf 1130514570432561222) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279848181766) (lf 819754097288069172) (lf 12752027684) (lf 84023517546408279848181766)) (node (lf 132504104607889) (lf 136349911810154) (lf 132504104607889) (lf 132504104607889)) (node (lf 729157) (lf 1080989269927788644) (lf 729157) (lf 729157)) (node (lf 3227907) (lf 7453178234893030866952) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 125359359058020) (lf 8191246189211708604484) (lf 88521223348365)) (node (lf 12953559197) (lf 9150666019036560490540) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1103469879568367636) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 81373255860236) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 8191102043237306908684) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 1117019159478976523) (lf 118761215164496) (lf 10671579287)) (node (lf 106115691323553) (lf 7896107282434980642868) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441489) (lf 138001461198870) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 614411) (lf 3441009) (lf 8191264177221939052564) (lf 614411)) (node (lf 15369412773) (lf 981894680130682904) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093574) (lf 123157516992566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211047) (lf 1103492970520854566) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 1116976278524854283) (lf 7453376403172240179226) (lf 1543675923)) (node (lf 846773498580074636) (lf 1116992773615976502) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 8486529204579442917448) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 16443441240) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 900819990092513334) (lf 7969903258232626429990) (lf 48930482233367)) (node (lf 169328347742228) (lf 819749697295401004) (lf 169328347742228) (lf 169328347742228)) (node (lf 119311441649815) (lf 1130484879457419272) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 7231871349203642138632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 8191264172823892541452) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 123155772538904) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570650179) (lf 119858847891508) (lf 5570650179) (lf 5570650179)) (node (lf 7181459523) (lf 134702926348314) (lf 7181459523) (lf 7181459523))) (node (node (lf 11610988677) (lf 3187075) (lf 6272631657866327261206) (lf 11610988677)) (node (lf 15503515811) (lf 119856968843288) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 8412616123096857378880) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317645164718) (lf 1130534359763107882) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7748434236364146507923) (lf 15033663627) (lf 96767761055776) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1080973872201597000) (lf 16040452263) (lf 16040452263)) (node (lf 15101206729) (lf 123159664476246) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161176) (lf 7969624018563054534664) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268893321) (lf 1080969472745799744) (lf 972881984928546864) (lf 10268893321)) (node (lf 12819292327) (lf 8486403088396713525292) (lf 12819292327) (lf 12819292327)) (node (lf 8120901705) (lf 1130512367248523272) (lf 8120901705) (lf 8120901705)) (node (lf 3408153) (lf 96766150443016) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 7305631310497920057364) (lf 10000375941)) (node (lf 1335331) (lf 8855211858086892765208) (lf 1335331) (lf 1335331)) (node (lf 6778560517) (lf 9150666023434607001652) (lf 6778560517) (lf 6778560517)) (node (lf 134155788370084) (lf 138001461280800) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1302667) (lf 9060565003) (lf 909831588400414742) (lf 1302667)) (node (lf 3154485291) (lf 9150666008041444212760) (lf 3154485291) (lf 3154485291)) (node (lf 1486230763019452426) (lf 1117012567241195584) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1153054011731607728) (lf 134704671473752) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 810731505810817156) (lf 900814488306286599) (lf 8191291205416773091360) (lf 810731505810817156)) (node (lf 106114751783085) (lf 126458870857830) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 131956429504624) (lf 5839151123) (lf 5839151123)) (node (lf 25636487262) (lf 6124994647185017716744) (lf 25636487262) (lf 25636487262))) (node (node (lf 120407194837147) (lf 119861129830486) (lf 999907981678854214) (lf 120407194837147)) (node (lf 2039989) (lf 1035951071141085228) (lf 2039989) (lf 2039989)) (node (lf 1117012018962432152) (lf 1103475376589717516) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227941) (lf 7674755336560062316552) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3457381) (lf 855780696156143636) (lf 1122313)) (node (lf 1351717) (lf 981884784525885464) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 8855337975369133785142) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365720846502) (lf 138001461313572) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473609) (lf 963853892201398296) (lf 7674755344256643710998) (lf 3288473609)) (node (lf 1351104630041640972) (lf 119858848301108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 981902379933417544) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130525565549002822) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 900818890580885556) (lf 8191246171619522560036) (lf 118207768879251)) (node (lf 3557187619) (lf 7379508371979579588652) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257321074708) (lf 1117019166458445926) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3293443) (lf 855771899257683976) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 15033491562) (lf 114362363281476) (lf 720662262378037388)) (node (lf 864795044384964764) (lf 981884786404933684) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025195679) (lf 1103478675661520916) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 7453160222693544607756) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 7453205258689818394636) (lf 90117)) (node (lf 1302559) (lf 136354475212811) (lf 111063962566726) (lf 1302559)) (node (lf 864796144030826654) (lf 8855256909476329340980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 1103496267847827476) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 9740205143286557491204) (lf 3359083) (lf 936853186030469140) (lf 9740205143286557491204)) (node (lf 10773132750418740527108) (lf 9150404799263056248856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768226848774) (lf 963870382929657910) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801099) (lf 1130525563267301412) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9731940489) (lf 1026904284635267083) (lf 8191327228716233981974) (lf 9731940489)) (node (lf 103915460059301) (lf 1080962877085319220) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 8855401035659521736776) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130517869235929162) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 1035926877187244043) (lf 111061680865316) (lf 118209782210711)) (node (lf 417811) (lf 8486313016404165951532) (lf 417811) (lf 417811)) (node (lf 52232641470487) (lf 8855473108646722584676) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 87970057289736) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 3522875) (lf 93467883945996) (lf 1597573)) (node (lf 14966841503) (lf 136348770959466) (lf 14966841503) (lf 14966841503)) (node (lf 12953460897) (lf 900818888634728500) (lf 12953460897) (lf 12953460897)) (node (lf 1013431976446263456) (lf 1130514567211335702) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155085) (lf 3424627) (lf 130851816718356) (lf 1155085)) (node (lf 8412526040113556504708) (lf 8855337958876459368472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 8855464076158700388406) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 16845684774) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3422740499) (lf 98966516621364) (lf 6125057710773940551712) (lf 3422740499)) (node (lf 3154468903) (lf 1026926278626541632) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 8855473093253559795784) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 16443621486) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 1026920777309929483) (lf 855780697632538666) (lf 48930482233353)) (node (lf 12148056213) (lf 981890283426283564) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061571222) (lf 1130491476527284232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 8191102041038283653128) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 6272568606372032331796) (lf 4630585349)) (node (lf 106113677893777) (lf 1116978479696379928) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 123157382774836) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1130517866014703642) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 3408255) (lf 90170020102166) (lf 385041)) (node (lf 8486322024707295297670) (lf 1080987066072694808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 981902379396546624) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856716849) (lf 1103496269726875696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3556974613) (lf 10469851143) (lf 7305793446681575456800) (lf 3556974613)) (node (lf 62126769446959) (lf 1035945572509204566) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948497) (lf 8855464093750886432854) (lf 16174948497) (lf 16174948497)) (node (lf 2056411) (lf 6272559592575707807752) (lf 2056411) (lf 2056411))) (node (node (lf 10268876937) (lf 963880280480464968) (lf 7969903263730184568880) (lf 10268876937)) (node (lf 1499317) (lf 8412679162496524402732) (lf 1499317) (lf 1499317)) (node (lf 136904298930391) (lf 1103503963624030216) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195163) (lf 1071961174046523400) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 6272631656766815633428) (lf 13221798021)) (node (lf 3422871587) (lf 7896017195049270280216) (lf 3422871587) (lf 3422871587)) (node (lf 13490495621) (lf 8412580088802280210486) (lf 13490495621) (lf 13490495621)) (node (lf 56631493189671) (lf 1130517866417356832) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695879) (lf 85772107710475) (lf 7453367393773962166294) (lf 1695879)) (node (lf 783720904639398026) (lf 963864888726962220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 1117015865776078912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 134706147868782) (lf 811091) (lf 811091))) (node (node (lf 47830433718291) (lf 1035922479140667399) (lf 7969759141945038684196) (lf 47830433718291)) (node (lf 11879686289) (lf 125354795417700) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 126458467795046) (lf 14698569875) (lf 14698569875)) (node (lf 17248952513) (lf 7305586267904576503816) (lf 17248952513) (lf 17248952513))) (node (node (lf 981870491076804746) (lf 15034171531) (lf 13557547082) (lf 981870491076804746)) (node (lf 3422904347) (lf 8855464070661142249516) (lf 3422904347) (lf 3422904347)) (node (lf 122610245001371) (lf 138001461116940) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 114358336749576) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286727) (lf 3473717) (lf 855774098549407756) (lf 286727)) (node (lf 2080595991) (lf 1080989262411497483) (lf 8781623065464292442182) (lf 2080595991)) (node (lf 21475368992) (lf 981890283963154484) (lf 21475368992) (lf 21475368992)) (node (lf 1008928926440472734) (lf 1130491477466808342) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 13490069641) (lf 3539307) (lf 7453367392674450538516) (lf 13490069641)) (node (lf 12148056227) (lf 1008911879848329240) (lf 12148056227) (lf 12148056227)) (node (lf 127007486189767) (lf 1026940574022533174) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715081) (lf 83569997447179) (lf 7453205266386399789082) (lf 10805715081)) (node (lf 97318390243469) (lf 963870386285101110) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1080983770759037000) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 1130534361910591562) (lf 2040053) (lf 2040053))) (node (node (lf 7896026205551489900678) (lf 98965375500340) (lf 972881984257458214) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 9150666049822886068324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7305649318299359805448) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3440961) (lf 909831587729326092) (lf 1597575)) (node (lf 35736342700049) (lf 774704908015599640) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595480224) (lf 8412679166894570913844) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859683) (lf 16845553686) (lf 1859683) (lf 1859683))) (node (node (lf 1206988890464952330) (lf 3375481) (lf 6125039690877872898070) (lf 1206988890464952330)) (node (lf 56628540203047) (lf 8412679151501408124952) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 9150620988537844842550) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927759) (lf 1130512369530224682) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 105563586355264) (lf 7305658338692754096160) (lf 12013707411)) (node (lf 11879702695) (lf 1116998271174115392) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540187664) (lf 9150666034429723279432) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130743) (lf 6051162634893771505672) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929301) (lf 1116992771199516683) (lf 12752076842) (lf 88520954929301)) (node (lf 65424633159703) (lf 864785693569187884) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1130496974085505032) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7969759126551875895304) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 7453160227091591118868) (lf 2483200005)) (node (lf 123708011454617) (lf 7379472332187444281368) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235375299) (lf 8855464075059188760628) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 1103472079396962336) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647215) (lf 3539327) (lf 91269531746326) (lf 647215)) (node (lf 1368201) (lf 8855464059666025971736) (lf 1368201) (lf 1368201)) (node (lf 972891882211819716) (lf 963875880487796800) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 141303419363537) (lf 16845766704) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516339626131) (lf 136349911810055) (lf 107762877497376) (lf 99516339626131)) (node (lf 62126769446929) (lf 15034171548) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353681) (lf 9150621006130030886998) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105533) (lf 7453151213295266594824) (lf 2105533) (lf 2105533))) (node (node (lf 119307817394313) (lf 1026930675263766600) (lf 909834889619652676) (lf 119307817394313)) (node (lf 16711688375) (lf 9150548925446248644652) (lf 16711688375) (lf 16711688375)) (node (lf 136903762043033) (lf 1130485979237498892) (lf 136903762043033) (lf 136903762043033)) (node (lf 3178785) (lf 8191237149027105013768) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3277151) (lf 7305658332095684329492) (lf 188423)) (node (lf 12013838499) (lf 8486313005409049673752) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150449851752004452406) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 16845635616) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7600842271574581133446) (lf 774702701744422923) (lf 107762206408726) (lf 7600842271574581133446)) (node (lf 95668988559498) (lf 94568469839916) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027366541) (lf 9150611986836148224064) (lf 14027366541) (lf 14027366541)) (node (lf 2023669) (lf 1130525565414785092) (lf 2023669) (lf 2023669))) (node (node (lf 47832447049751) (lf 1116987274648551468) (lf 96768029491236) (lf 47832447049751)) (node (lf 132503030833297) (lf 1080990364876013670) (lf 132503030833297) (lf 132503030833297)) (node (lf 680005) (lf 136354072559722) (lf 680005) (lf 680005)) (node (lf 3187075) (lf 8191029983444245594120) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 131956025982983) (lf 999917877283504216) (lf 86322065875085)) (node (lf 172626681348122) (lf 9150620983040286703660) (lf 172626681348122) (lf 172626681348122)) (node (lf 1126020317460381850) (lf 1130525561656688652) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195179) (lf 122054918258696) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 6272640659568023879692) (lf 286739)) (node (lf 10805829783) (lf 1117018061242564708) (lf 114362765934666) (lf 10805829783)) (node (lf 12953575601) (lf 864790091615698996) (lf 12953575601) (lf 12953575601)) (node (lf 123710025179297) (lf 1130496975025029142) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 106507) (lf 3342703) (lf 108861583835156) (lf 106507)) (node (lf 11611185285) (lf 8855301930079440338968) (lf 11611185285) (lf 11611185285)) (node (lf 7896134315035445444742) (lf 1117012566570106934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1103489671985922086) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1080947480969019403) (lf 972881983452151834) (lf 14027202705)) (node (lf 792728653582860428) (lf 1035927980323160118) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 123158724952136) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 16846028880) (lf 991351) (lf 991351))) (node (node (lf 13745439023113) (lf 1116991672695062580) (lf 7969885243834116915238) (lf 13745439023113)) (node (lf 169328347856932) (lf 1008906383632285740) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610110881991) (lf 1117024657037197418) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293449) (lf 90169080578056) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3162439) (lf 108861046964236) (lf 1335443)) (node (lf 10625612834976808763408) (lf 900805697582202904) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5570601027) (lf 9150548929844295155764) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323))) (node (node (lf 11611021453) (lf 3473785) (lf 7969714098252183502870) (lf 11611021453)) (node (lf 10847144912193109417990) (lf 9150548914451132366872) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101460473106039095364) (lf 7896107289032050409536) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192058031) (lf 1130525563669954602) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 117658214293590) (lf 7969759139746015428640) (lf 14161207443)) (node (lf 12819226795) (lf 1026930676673052744) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 1080983771698561110) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 123158188318784) (lf 111062083518506) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 981894681472860204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 138001461084168) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 7453277314084833198088) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 7453178241490100633620) (lf 10000343173)) (node (lf 8265006124671624773784) (lf 8412490000317058220056) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6778560579) (lf 9150620987438333214772) (lf 6778560579) (lf 6778560579)) (node (lf 195719848296484) (lf 1130496975696117792) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302673) (lf 117656804573195) (lf 7969759134248457289750) (lf 1302673)) (node (lf 1450121) (lf 9150620972045170425880) (lf 1450121) (lf 1450121)) (node (lf 972891882211819656) (lf 1026940574693621824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140753663541456) (lf 134703731949642) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 6641530511650192507012) (lf 810742494416699403) (lf 108862389141536) (lf 6641530511650192507012)) (node (lf 11216124835161333678096) (lf 131956026343536) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 680003) (lf 125359359737956) (lf 680003) (lf 680003)) (node (lf 210014640652382) (lf 81372987424776) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269787) (lf 1080973870792310856) (lf 909835989131280454) (lf 1269787)) (node (lf 1581237) (lf 1080983768879988780) (lf 1581237) (lf 1581237)) (node (lf 1117015867454570696) (lf 1130493675819008012) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326241) (lf 7969885227341442498568) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3375461) (lf 7453250299084138692628) (lf 1237127)) (node (lf 12013887651) (lf 7084369463003828371480) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 8412616117599299239990) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 1103475378200330276) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 864774700399067160) (lf 8191246163922941165590) (lf 3288473613)) (node (lf 24741897609229) (lf 864790094971142196) (lf 24741897609229) (lf 24741897609229)) (node (lf 13557596300) (lf 1080969471202246720) (lf 13557596300) (lf 13557596300)) (node (lf 2007219) (lf 1130517868967493702) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 864790093561856052) (lf 7453367401470543560740) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 1117024659453182064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 729109) (lf 1117018066946818148) (lf 729109) (lf 729109)) (node (lf 3252619) (lf 84671522357256) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638229) (lf 125359358771211) (lf 108864805060676) (lf 103914654638229)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 1576312102153994270) (lf 1103472078591655956) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3375405) (lf 6051207673089068548108) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 91268860657676) (lf 1106053)) (node (lf 12819095707) (lf 131948912394247) (lf 122059750096976) (lf 12819095707)) (node (lf 141300197744801) (lf 981894682009731124) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 1103489670912180246) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155211) (lf 3457393) (lf 111060607123476) (lf 1155211)) (node (lf 15369281669) (lf 1008916277894905880) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489704943750) (lf 1080987068085960758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897103) (lf 1130514568285077542) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812111379) (lf 94568469331979) (lf 7674755346455666966554) (lf 1812111379)) (node (lf 1433647) (lf 900825489059938368) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1026930673317609544) (lf 14966972615) (lf 14966972615)) (node (lf 974951) (lf 16846094424) (lf 974951) (lf 974951))) (node (node (lf 48929945346057) (lf 963870384875814966) (lf 111061815083046) (lf 48929945346057)) (node (lf 12148170917) (lf 8855256905078282829868) (lf 12148170917) (lf 12148170917)) (node (lf 122609976631447) (lf 1103464381204840456) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3342663) (lf 111060070252556) (lf 1089541)) (node (lf 123705863954585) (lf 1026906487148806168) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 1080983769416859700) (lf 13356277955) (lf 13356277955)) (node (lf 7181459491) (lf 138001461231642) (lf 7181459491) (lf 7181459491))) (node (node (lf 11611119757) (lf 3219847) (lf 6493992586751244533782) (lf 11611119757)) (node (lf 12282355879) (lf 1080983767537811480) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125765) (lf 8486403099391829803072) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957436039342) (lf 138001461411888) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1220629) (lf 125354795368459) (lf 909831589071503392) (lf 1220629)) (node (lf 16040583343) (lf 1117002669220626504) (lf 16040583343) (lf 16040583343)) (node (lf 16174948553) (lf 1080987070233444438) (lf 16174948553) (lf 16174948553)) (node (lf 25233924184) (lf 8190984947447971807240) (lf 25233924184) (lf 25233924184))) (node (node (lf 119307280507017) (lf 1116998269764829248) (lf 12752126000) (lf 119307280507017)) (node (lf 12819292311) (lf 900814490588217388) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 1103492968507588616) (lf 5973286937) (lf 5973286937)) (node (lf 3424537) (lf 891817188951375880) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 7453205263087864905748) (lf 11074117765)) (node (lf 2617548835) (lf 9150359763266782461976) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 7379562420672666271798) (lf 13490495683) (lf 13490495683)) (node (lf 1099004218327990436) (lf 1103489671583268896) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433739) (lf 131950455947275) (lf 972881983183716374) (lf 1433739)) (node (lf 7181017131) (lf 810742501396086828) (lf 7181017131) (lf 7181017131)) (node (lf 12175328513094792527882) (lf 1026943873228505152) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663295664) (lf 138003206357080) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 810733704834072708) (lf 900814492534374444) (lf 114359947362336) (lf 810733704834072708)) (node (lf 132503030849709) (lf 15033663594) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 136354476015736) (lf 14698602707) (lf 14698602707)) (node (lf 17249018097) (lf 6272568599774962565128) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407060603027) (lf 123159664713814) (lf 13289111622) (lf 120407060603027)) (node (lf 1581209) (lf 123156845903916) (lf 1581209) (lf 1581209)) (node (lf 9150593986187843141784) (lf 1130496974353940492) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3309861) (lf 7969903241739952013320) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3539301) (lf 7969786154746709934100) (lf 40133852274697)) (node (lf 55528357404707) (lf 1008906382290108440) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687883331) (lf 9150485880549023481910) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071983720075411622) (lf 1103489671851704356) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957257) (lf 119856969080856) (lf 7969903249436533407766) (lf 5435957257)) (node (lf 1351106279510409228) (lf 123157383184436) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 1008923977697640520) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 16443293766) (lf 2023603) (lf 2023603))) (node (node (lf 118208171548823) (lf 963869285364187188) (lf 108862657576996) (lf 118208171548823)) (node (lf 3557187603) (lf 7896017206044386557996) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 131956428636266) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7453205256490795139080) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228692) (lf 15033524330) (lf 118760409858116) (lf 846764701413228692)) (node (lf 864796144030826654) (lf 1008906384169156660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 134702926299156) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 7969669056758351577100) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 7969714092754625363980) (lf 155653)) (node (lf 2214846491) (lf 1035953265466703879) (lf 8191291226307494019142) (lf 2214846491)) (node (lf 105015575691422) (lf 9150404814656219037748) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265145767599913156766) (lf 1103500665894404116) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9740205143287027277830) (lf 3391851) (lf 972881983049498644) (lf 9740205143287027277830)) (node (lf 10773348927599370608674) (lf 7379562404179991855128) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821735768159698950) (lf 8855401025763917086774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801067) (lf 16443015204) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10805715085) (lf 1035911486239457304) (lf 118757322850326) (lf 10805715085)) (node (lf 95119232770189) (lf 1116991674104348724) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 9150548940839411433544) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1130525565817438282) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 98963160465415) (lf 8781559996377811468324) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 810742498040643628) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 9150621013826612281444) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 6272631650169745866760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 3350935) (lf 855780695619272716) (lf 1138823)) (node (lf 8191210140627843104918) (lf 1117024658043895920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17248559281) (lf 8855337974269622157364) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564909216) (lf 1103500666028621846) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 855768601662275606) (lf 9887652990688889487364)) (node (lf 1368103) (lf 9150485864056349065240) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 9150611981338590085174) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833839) (lf 1103478677137915946) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 100066028216374) (lf 7453223284083444187168) (lf 5570224147)) (node (lf 7449468971) (lf 1035933477881299008) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252492816) (lf 9150620998433449492552) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 16846274670) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421454868) (lf 100064887128118) (lf 7969786166841337839658) (lf 10330573015638421454868)) (node (lf 9002857884217955877012) (lf 1008911881190506540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1130493675550572552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 91268592222216) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 6493929535256949604372) (lf 1409392645)) (node (lf 123705863938193) (lf 6641602569237720039448) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 1080987067951743028) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 16442933274) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 3441023) (lf 7305658333195195957270) (lf 647185)) (node (lf 11879637157) (lf 1117015863091724312) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 1008923977160769600) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723713616) (lf 1103500667773452336) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3556941829) (lf 10469851147) (lf 7674728328156437577760) (lf 3556941829)) (node (lf 35737416605713) (lf 117658214023254) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353737) (lf 9150611998930776129622) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105595) (lf 855765302187819016) (lf 2105595) (lf 2105595))) (node (node (lf 119307280490633) (lf 963880277192015883) (lf 111062486171696) (lf 119307280490633)) (node (lf 12282405017) (lf 8486466138791496826924) (lf 12282405017) (lf 12282405017)) (node (lf 123709622509721) (lf 1130525561388253192) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244315) (lf 7453367386077380771848) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 6493992585651732906004) (lf 7231862348606289805445)) (node (lf 6644097059) (lf 981883685014241304) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 8486367065097252634678) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1103500666699710496) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 85772108652568) (lf 7674728322658879438870) (lf 1433759)) (node (lf 783720904639398026) (lf 119858311430188) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027415749) (lf 8486529200181396406336) (lf 14027415749) (lf 14027415749)) (node (lf 811059) (lf 138004682752110) (lf 811059) (lf 811059))) (node (node (lf 30238650343447) (lf 1035922479140667403) (lf 93469494558756) (lf 30238650343447)) (node (lf 16174686381) (lf 1080989265364385892) (lf 16174686381) (lf 16174686381)) (node (lf 981902380672499858) (lf 1080990369036763238) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248821441) (lf 7453160220494521352200) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 126458467762187) (lf 1071967774740168778) (lf 981871590588432522)) (node (lf 21072592938) (lf 9150611975841031946284) (lf 21072592938) (lf 21072592938)) (node (lf 1126021967331868874) (lf 1103490769752735756) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 8191327221019652587528) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3506485) (lf 7453223273088327909388) (lf 548871)) (node (lf 6375596059) (lf 1117018059967332359) (lf 122059079008326) (lf 6375596059)) (node (lf 175926222913568) (lf 1008911881727377460) (lf 175926222913568) (lf 175926222913568)) (node (lf 1004422578034032798) (lf 1130493676490096662) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 13490135177) (lf 3244399) (lf 107762072190996) (lf 13490135177)) (node (lf 15369281699) (lf 8412580072309605793816) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 1035947773277290550) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545428901930) (lf 1130500274633703462) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940553) (lf 83572212711448) (lf 7453223280784909303834) (lf 14026940553)) (node (lf 103915728511117) (lf 119858982518838) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1117012567778066504) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 1103500669920936016) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551422750854) (lf 1080962874132037639) (lf 12752044070) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 7379517379178834346028) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511405016791359471638) (lf 1080990361923174502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 7453223270889304653832) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3473729) (lf 972881982512627724) (lf 1204363)) (node (lf 10625612834976808763408) (lf 810733705034629144) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 8486466143189543338036) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731940485) (lf 3408249) (lf 855771900197208086) (lf 9731940485)) (node (lf 10846928735012479320070) (lf 8486466127796380549144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 1080963973644107830) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 1130514568553513002) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 105563585773579) (lf 7674593220167616217120) (lf 14161191059)) (node (lf 12819243183) (lf 963880281889751112) (lf 12819243183) (lf 12819243183)) (node (lf 1513271052884049936) (lf 1026940576170016854) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577781975) (lf 6124949611188743929864) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 900825487650652224) (lf 1071961176328224810) (lf 84122774184073)) (node (lf 1396146124410372118) (lf 8855301941074556616748) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 5973401673) (lf 1103478674856214536) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 93467615510536) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 7969669061156398088212) (lf 4630683653)) (node (lf 123708011454609) (lf 7895981166252251250712) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 9150611980239078457396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 1130493677161185312) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 81605370723245044590002182) (lf 83571943604235) (lf 6494019608349008805910) (lf 81605370723245044590002182)) (node (lf 1450149) (lf 9150611964845915668504) (lf 1450149) (lf 1450149)) (node (lf 7969930299079227113608) (lf 8855401031261475225664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 141303419363505) (lf 1103512762401538096) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86321931657349) (lf 136349911933048) (lf 7674737335355692335136) (lf 86321931657349)) (node (lf 11215908654132681342992) (lf 125358956576868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609906933904) (lf 1080981565830152278) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007229) (lf 7674512142180183867400) (lf 2007229) (lf 2007229))) (node (node (lf 14563942553) (lf 1035937872303685639) (lf 972885284402954308) (lf 14563942553)) (node (lf 1499289) (lf 123159933452332) (lf 1499289) (lf 1499289)) (node (lf 136904298930377) (lf 1130488178260787212) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211553) (lf 107761266884616) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3318163) (lf 8191102047635353419796) (lf 319495)) (node (lf 15235063971) (lf 810731502924365848) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 7896107283534492270646) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400238163494748198) (lf 1130534359092019232) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187857) (lf 774702708119928856) (lf 7453376400973216923670) (lf 1187857)) (node (lf 1417261) (lf 1080958479038808108) (lf 1417261) (lf 1417261)) (node (lf 13960298692) (lf 1035933474525855808) (lf 13960298692) (lf 13960298692)) (node (lf 2056437) (lf 16443277380) (lf 2056437) (lf 2056437))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 909831589339938852) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 1117019161895043174) (lf 16174817457) (lf 16174817457)) (node (lf 679957) (lf 1117024663613931632) (lf 679957) (lf 679957)) (node (lf 3195139) (lf 82472499068936) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 131956025982987) (lf 14497071192) (lf 103914386186389)) (node (lf 12953559221) (lf 1080958476085968940) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 16442818572) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 130851011411976) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 7305658327697637818380) (lf 548883)) (node (lf 12819112095) (lf 126450951569419) (lf 118760812511306) (lf 12819112095)) (node (lf 12953575585) (lf 8855301945472603127860) (lf 12953575585) (lf 12953575585)) (node (lf 141302345490641) (lf 1130500273559961622) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 221195) (lf 3375473) (lf 7674755343157132083220) (lf 221195)) (node (lf 15369347237) (lf 9150449835259330035736) (lf 15369347237) (lf 15369347237)) (node (lf 8486430125394151096454) (lf 1026943872557416502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 1130511269750145062) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7674638256168252833928) (lf 1116976278524854279) (lf 999903581216423962) (lf 7674638256168252833928)) (node (lf 846773498580123788) (lf 100066027978806) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 1080987069293920328) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 1130534362313244752) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 1116991671687872523) (lf 8191246172719034187814) (lf 48929945346069)) (node (lf 169328347856916) (lf 8412535047308448284716) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610110881943) (lf 1130480481410842632) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 6272640657369000624136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3211591) (lf 7674755338759085572108) (lf 1597587)) (node (lf 88521357631641) (lf 963856092365504536) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 123159933517876) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1130496975293464602) (lf 6913024067) (lf 6913024067))) (node (node (lf 95118293049477) (lf 3506553) (lf 8191075027137100775446) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 123159933288472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460469257547055112) (lf 981894682815037504) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131957436235982) (lf 16443064362) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 14631010311) (lf 93469226123296) (lf 12013756563)) (node (lf 16040452267) (lf 1035937875927810120) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 1026943874704900182) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 7305541231908302716936) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805780631) (lf 1035933476472012864) (lf 8191327239711350259754) (lf 10805780631)) (node (lf 1396180759362191382) (lf 1008916279237083180) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 48934106505241) (lf 1103489669972656136) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 7674638242969750470664) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 6125039689778361270292) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 8486276976612030644248) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6778593349) (lf 1080962874132480052) (lf 6778593349) (lf 6778593349)) (node (lf 125909316706469) (lf 1130500274231050272) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 15033491467) (lf 7305703369191469744150) (lf 1433745)) (node (lf 96768164659336) (lf 1080947480969691160) (lf 96768164659336) (lf 96768164659336)) (node (lf 972891882211803272) (lf 1035947773948379200) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140753663541424) (lf 138002266832970) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 702645114753925252) (lf 810742500255236140) (lf 7969903254934091546656) (lf 702645114753925252)) (node (lf 11216124835161333661712) (lf 136354072854648) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 679955) (lf 126458871365734) (lf 679955) (lf 679955)) (node (lf 25636552814) (lf 5903633718300100444168) (lf 25636552814) (lf 25636552814))) (node (node (lf 1270031589404983306) (lf 1117002667811340360) (lf 936857586895552582) (lf 1270031589404983306)) (node (lf 12953493657) (lf 1117012565899018284) (lf 12953493657) (lf 12953493657)) (node (lf 1008925627905540248) (lf 1103473177566429196) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178789) (lf 8191246156226359771144) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3391845) (lf 7969759133148945661972) (lf 1368199)) (node (lf 15235113123) (lf 7379517368183718068248) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 8486403093894271664182) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1103478676735262756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 864774695634010123) (lf 108861718052886) (lf 5435957261)) (node (lf 26941055082509) (lf 900818891990171700) (lf 26941055082509) (lf 26941055082509)) (node (lf 13960249484) (lf 1116998268758081600) (lf 13960249484) (lf 13960249484)) (node (lf 2056439) (lf 1103500669249847366) (lf 2056439) (lf 2056439))) (node (node (lf 87421443301523) (lf 864790088797028363) (lf 7453376408669798318116) (lf 87421443301523)) (node (lf 3691421747) (lf 6715425585324827770924) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 126458870448230) (lf 5973254165) (lf 5973254165)) (node (lf 3260675) (lf 6051252706886319079432) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 126458870685798) (lf 111063828348996) (lf 103914654638221)) (node (lf 12685058205) (lf 7379517383576880857140) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195735) (lf 1103473178103300116) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391789) (lf 6272568601973985820684) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 855777397084340236) (lf 1138821)) (node (lf 14966579355) (lf 131948912394251) (lf 122060286967896) (lf 14966579355)) (node (lf 12953559217) (lf 1008916279773954100) (lf 12953559217) (lf 12953559217)) (node (lf 141302345441441) (lf 1103490770423824406) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1269899) (lf 3482023) (lf 114359142055956) (lf 1269899)) (node (lf 125906229502117) (lf 8412616101106624823320) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1117015865104990262) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 1103496269055787046) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 98966515908615) (lf 7969903251635556663322) (lf 3422724115)) (node (lf 3288719403) (lf 963875883843240000) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 8855464086054305038408) (lf 16040714439) (lf 16040714439)) (node (lf 974935) (lf 1103512765085892696) (lf 974935) (lf 974935))) (node (node (lf 18143619751945) (lf 119858982379574) (lf 8191291208715307974694) (lf 18143619751945)) (node (lf 12148170901) (lf 9150404810258172526636) (lf 12148170901) (lf 12148170901)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 7453232278088559411208) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3424585) (lf 118756651761676) (lf 872488965)) (node (lf 88521223381137) (lf 1035913686403563544) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624713411) (lf 1117012566435889204) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130512368456482842) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 7305649325995941199894) (lf 6346382602072256233604)) (node (lf 15503581351) (lf 1117012564556840984) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 900825485704495168) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317645164718) (lf 1103490772168654896) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1677893651) (lf 126454307012615) (lf 936853186835775520) (lf 1677893651)) (node (lf 8781505959783715651750) (lf 119861130002518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399313) (lf 1117015867252473942) (lf 14027399313) (lf 14027399313)) (node (lf 16712130777) (lf 76974940848136) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563877015) (lf 1116998268757737483) (lf 107763951239216) (lf 14563877015)) (node (lf 16577454263) (lf 8855337969871575646252) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 1130514566271811592) (lf 8120901657) (lf 8120901657)) (node (lf 3490073) (lf 909831587460890632) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 7969714097152671875092) (lf 13221601413)) (node (lf 2885984291) (lf 6715425574329711493144) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 7896071254737473241142) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788124324) (lf 1103490771094913056) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1695883) (lf 136348502523915) (lf 999903580947988502) (lf 1695883)) (node (lf 7181033515) (lf 819749700650844204) (lf 7181033515) (lf 7181033515)) (node (lf 12175328513094792527882) (lf 1035951072483262528) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 138003609010270) (lf 974947) (lf 974947))) (node (node (lf 810733705035423876) (lf 119858310512647) (lf 118757993938976) (lf 810733705035423876)) (node (lf 16174686383) (lf 131956428996720) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 125358956167268) (lf 14430134467) (lf 14430134467)) (node (lf 17249018081) (lf 6493929528659879837704) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194820755) (lf 1035945568885194759) (lf 936859785918808138) (lf 120407194820755)) (node (lf 2040001) (lf 1080987067414872108) (lf 2040001) (lf 2040001)) (node (lf 1117015867454455960) (lf 1103478675124649996) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162407) (lf 8191264170624869285896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3359079) (lf 96766955749396) (lf 9739988966106397196292)) (node (lf 55528894275619) (lf 8412535036313332006936) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 1008923976489680950) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108012517094375590) (lf 1103492970386636836) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 123155503964184) (lf 111060741341206) (lf 3288604689)) (node (lf 97318390292645) (lf 1026919681556774964) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8412679177889687191624) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 16845946950) (lf 2056419) (lf 2056419))) (node (node (lf 118209782161559) (lf 119858848161844) (lf 7674755351953225105444) (lf 118209782161559)) (node (lf 450611) (lf 981883686356418604) (lf 450611) (lf 450611)) (node (lf 52232775721031) (lf 136354475212906) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 7674566185375712411656) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413228684) (lf 131956428824688) (lf 122058944790596) (lf 846764701413228684)) (node (lf 105565935550638) (lf 8412535051706494795828) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162911) (lf 1103489670777962516) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211569) (lf 82472767504396) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 8191075021639542636556) (lf 286725)) (node (lf 2214846487) (lf 1035953265466703883) (lf 114362497499206) (lf 2214846487)) (node (lf 1581121) (lf 7379562419573154644020) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 16442884116) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 13490004101) (lf 3441003) (lf 12751896596) (lf 13490004101)) (node (lf 10773348923200854310916) (lf 7896071238244798824472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497987) (lf 9150548930943806783542) (lf 118210990497987) (lf 118210990497987)) (node (lf 61030076604459) (lf 16845668388) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 83569997447175) (lf 122055857782806) (lf 11879456909)) (node (lf 103915460059277) (lf 864791194482769974) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 123159933681736) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 16443326538) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 98965107064884) (lf 118758262374436) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1080989262411546724) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3375425) (lf 7969786150348663422988) (lf 1204359)) (node (lf 1318945) (lf 1117024657037197323) (lf 1318945) (lf 1318945)) (node (lf 17248559265) (lf 9150485879449511854132) (lf 17248559265) (lf 17248559265)) (node (lf 1153045214564843680) (lf 1130525562327777302) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1206973497100812292) (lf 3539315) (lf 7305604289999667413014) (lf 1206973497100812292)) (node (lf 30239724199971) (lf 981902376712192024) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 1035927976967716918) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960527) (lf 1130500274902138922) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 100066027552779) (lf 7969732118148251156512) (lf 10134659219)) (node (lf 7449468967) (lf 105563586117696) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 1080973869248757832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 5534653800828964536328) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 1080963973643681799) (lf 96768432144426) (lf 10330573011789929414664)) (node (lf 1499191) (lf 8412580083304722071596) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1103473177297993736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 6494019600652427411464) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 855766402504769556) (lf 2483134469)) (node (lf 123708011454621) (lf 6715389545532692463640) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 1117015864970772532) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 16845586458) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 647175) (lf 3473791) (lf 7674593214670058078230) (lf 647175)) (node (lf 1368229) (lf 8486529178191163850776) (lf 1368229) (lf 1368229)) (node (lf 119310502109321) (lf 8412679173491640680512) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317723713584) (lf 1130525564072607792) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182836929063844724740) (lf 10470121578) (lf 7969876233336327274528) (lf 10182836929063844724740)) (node (lf 62126769446957) (lf 1080981568782991446) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 1035945569153761366) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056381) (lf 7231790284410349322248) (lf 2056381) (lf 2056381))) (node (node (lf 14563877013) (lf 119860190306376) (lf 8191327243009885143088) (lf 14563877013)) (node (lf 1581239) (lf 963864885371519020) (lf 1581239) (lf 1581239)) (node (lf 136903762043081) (lf 16442785800) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277083) (lf 7674728314962298044424) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3211615) (lf 7453223277486374420500) (lf 1105927)) (node (lf 3422904355) (lf 1008905282778464280) (lf 3422904355) (lf 3422904355)) (node (lf 15369543813) (lf 864791191127326774) (lf 15369543813) (lf 15369543813)) (node (lf 65427854647335) (lf 1130525562998865952) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695903) (lf 774702701744422919) (lf 7969876227838769135638) (lf 1695903)) (node (lf 95669055742090) (lf 123156846313516) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027415693) (lf 1026926275271098432) (lf 14027415693) (lf 14027415693)) (node (lf 679987) (lf 1103490773510832196) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 94565113888779) (lf 855780697229885476) (lf 47830836387863)) (node (lf 106114751766673) (lf 1117018062383415396) (lf 106114751766673) (lf 106114751766673)) (node (lf 729171) (lf 1117019166055792742) (lf 729171) (lf 729171)) (node (lf 1157561459784024256) (lf 7674521149379438624776) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88521223397517) (lf 14630600711) (lf 13960200272) (lf 88521223397517)) (node (lf 21072592922) (lf 1035922479409578028) (lf 21072592922) (lf 21072592922)) (node (lf 1126021967331868826) (lf 1130512367516958732) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326247) (lf 118756383326216) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 7969732107153134878732) (lf 286731)) (node (lf 6375596055) (lf 1117018060974129252) (lf 130855172161606) (lf 6375596055)) (node (lf 12953575613) (lf 8412580087702768582708) (lf 12953575613) (lf 12953575613)) (node (lf 123710025179345) (lf 1103473178237517846) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7453376399873705295892) (lf 7379382255801213173892)) (node (lf 125905692565667) (lf 8486367048604578218008) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 119858982109238) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630361895557480490) (lf 134702926446630) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879587985) (lf 1080947480969019399) (lf 7453250302382673575962) (lf 11879587985)) (node (lf 103915460010125) (lf 123157517402166) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 1026943873765376072) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 1130525566220091472) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 1080962874132037643) (lf 107763280150566) (lf 1253401)) (node (lf 1482805) (lf 7896026213243641315372) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1117019159479009382) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 7674584199774221926408) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3522881) (lf 12751831052) (lf 1335435)) (node (lf 1297054836638023696) (lf 819740904289386520) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4765294659) (lf 963869283418030132) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1130491477735243802) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 3424633) (lf 7305631311597431685142) (lf 95118293082253)) (node (lf 10847144907794593103878) (lf 963853890255241240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1116992771199942710) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 1130517867088445482) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 109961632866376) (lf 8191102054232423186464) (lf 10403111059)) (node (lf 16040468655) (lf 119860190478408) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 1035947775424774230) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 6272523563778688778248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 963875882433953856) (lf 108863060230186) (lf 10268893333)) (node (lf 1396180759362289702) (lf 9150449846254446313516) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 8120901719) (lf 1130500272620437512) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 855780695350837256) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 82473304375316) (lf 4630814725)) (node (lf 7084274890716363292816) (lf 981879286967664664) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1613893) (lf 1035926877456089140) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 1103473178908606496) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187979) (lf 10470088715) (lf 7305676347593705472022) (lf 1187979)) (node (lf 11879620745) (lf 1035911484293300248) (lf 11879620745) (lf 11879620745)) (node (lf 936859236700815496) (lf 9150548936441364922432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507191877809) (lf 138001864179780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339658901) (lf 136349911810059) (lf 7969885240535582031904) (lf 99516339658901)) (node (lf 11216124835161333678124) (lf 126458468204646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728595) (lf 1117010363385987158) (lf 1728595) (lf 1728595)) (node (lf 140754267570364) (lf 7969660047360073564168) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 14563877001) (lf 1035937874518523976) (lf 13154893892) (lf 14563877001)) (node (lf 2039991) (lf 1035947772606201900) (lf 2039991) (lf 2039991)) (node (lf 123709622395033) (lf 1130491476795719692) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244321) (lf 7453376393276635529224) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3342687) (lf 91269397528596) (lf 581639)) (node (lf 11476983971) (lf 8855247886883911794712) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 981894682143948854) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 1103473179177041956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 810731504870522904) (lf 7674737329858134196246) (lf 1140957193)) (node (lf 26941055131685) (lf 1116987276057837612) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362766885004) (lf 8855473088855513284672) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007267) (lf 1130534361507938372) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 1116987274916986924) (lf 972881984123240484) (lf 84023517438318590189256710)) (node (lf 16174686353) (lf 131951865233514) (lf 16174686353) (lf 16174686353)) (node (lf 5570600981) (lf 125359358820452) (lf 5570600981) (lf 5570600981)) (node (lf 3219847) (lf 8781325793804024987656) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 125359358771207) (lf 15973466222) (lf 103914386186381)) (node (lf 12953559213) (lf 1116987273641803820) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 16845471756) (lf 6376054863) (lf 6376054863)) (node (lf 3260715) (lf 7453151215494289850380) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3473719) (lf 7969741114352389636108) (lf 548899)) (node (lf 14966595743) (lf 1117019160485757030) (lf 8781623067663315697738) (lf 14966595743)) (node (lf 17248559295) (lf 9150449850652492824628) (lf 17248559295) (lf 17248559295)) (node (lf 123710025113761) (lf 134702926315542) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 352267) (lf 3408241) (lf 7969903248337021779988) (lf 352267)) (node (lf 12148056197) (lf 7896107267041817853976) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 1035951071812173878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211051) (lf 1130512369261789222) (lf 7584211051) (lf 7584211051))) (node (node (lf 1204243) (lf 1116976279532273688) (lf 7453367395972985421850) (lf 1204243)) (node (lf 846771849111306380) (lf 1080963976596946998) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 1117015866312949832) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 1103503968992739416) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 1116991672963498036) (lf 108862791794726) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 8486322023603420708908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415303) (lf 1103463281693196296) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 6494001586253917896712) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3227975) (lf 7969903243938975268876) (lf 1597603)) (node (lf 106113677910173) (lf 119857237655576) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 1026940573888315444) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 1130500273828397082) (lf 6913024035) (lf 6913024035))) (node (node (lf 10537246853) (lf 3539321) (lf 87970996813846) (lf 10537246853)) (node (lf 12282290339) (lf 1026940572009267224) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039078920) (lf 1008916280579260480) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131957436235950) (lf 16845717546) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161240211) (lf 14631010443) (lf 7969786161343779700768) (lf 14161240211)) (node (lf 12819226791) (lf 109961632628808) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595529) (lf 1035951073959657558) (lf 132505178595529) (lf 132505178595529)) (node (lf 25233924214) (lf 7453115184498247565320) (lf 25233924214) (lf 25233924214))) (node (node (lf 119307817394327) (lf 105562445267008) (lf 118758665027626) (lf 119307817394327)) (node (lf 12282388631) (lf 8412616112101741101100) (lf 12282388631) (lf 12282388631)) (node (lf 66526426882073) (lf 1103490769484300296) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 7969786148149640167432) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 6272613642368306118676) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 774702705905336344) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 55530236715013) (lf 1116991671688314932) (lf 55530236715013) (lf 55530236715013)) (node (lf 134155788370116) (lf 134702926397472) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1695889) (lf 126452897726475) (lf 7969786155846221561878) (lf 1695889)) (node (lf 1400875) (lf 1116976278525526040) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 119859653197888) (lf 1663051) (lf 1663051)) (node (lf 132507124760752) (lf 138002669486160) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 810733705035423890) (lf 819749699509993516) (lf 111061412429856) (lf 810733705035423890)) (node (lf 11879702701) (lf 125359359230052) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 15034171498) (lf 5839151171) (lf 5839151171)) (node (lf 25636552798) (lf 6051207670890045292552) (lf 25636552798) (lf 25636552798))) (node (node (lf 87421711769747) (lf 1117002668079775816) (lf 972886383914582086) (lf 87421711769747)) (node (lf 1482905) (lf 1026943871886327852) (lf 1482905) (lf 1482905)) (node (lf 1117015867454570648) (lf 1130494775330652172) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195173) (lf 108860778528776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3424613) (lf 93468420816916) (lf 1630343)) (node (lf 8338730055520019054755) (lf 7896026202248525037592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834057990211) (lf 900819988146356278) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108016365720846534) (lf 1130500274499485732) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731785) (lf 900803497418096664) (lf 8781541974282720559126) (lf 2214731785)) (node (lf 1351106279510458380) (lf 963869286773473332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1103503967784779846) (lf 2023651) (lf 2023651))) (node (node (lf 100615582834835) (lf 864790093830291508) (lf 7674737337554715590692) (lf 100615582834835)) (node (lf 434227) (lf 7084360466799689891884) (lf 434227) (lf 434227)) (node (lf 565269) (lf 1080990369439416422) (lf 565269) (lf 565269)) (node (lf 3285391) (lf 6125039683181291503624) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 126458870415371) (lf 8191291225207982391364) (lf 103914386137229)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 1103475377126588436) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 6493929530858903093260) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 7453250294686092181516) (lf 1204357)) (node (lf 12819095703) (lf 136348502524010) (lf 130856380121176) (lf 12819095703)) (node (lf 12953559201) (lf 8412616116499787612212) (lf 12953559201) (lf 12953559201)) (node (lf 141302345375905) (lf 1130512368188047382) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1400971) (lf 3359091) (lf 118757188632596) (lf 1400971)) (node (lf 125905692565637) (lf 8486403077401597247512) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 8486529194683838267446) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 1130525563401519142) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 98966516588596) (lf 111061009776666) (lf 5570207763)) (node (lf 3288719399) (lf 119859653607488) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 9150611991234194735176) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 16443490398) (lf 974903) (lf 974903))) (node (node (lf 48930482233365) (lf 123157517230134) (lf 114360350015526) (lf 48930482233365)) (node (lf 12685058213) (lf 7379562415175108132908) (lf 12685058213) (lf 12685058213)) (node (lf 9076798002144061571270) (lf 1130488177992351752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 7674593206973476683784) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 122055186694156) (lf 1409359877)) (node (lf 106113677893785) (lf 85772108382232) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161584323) (lf 1026943872423198772) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1103492969715548186) (lf 15369789635) (lf 15369789635))) (node (node (lf 139271) (lf 3359103) (lf 7453223278585886048278) (lf 139271)) (node (lf 15503646887) (lf 1026943870544150552) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013063) (lf 8855337980866691924032) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407076245678) (lf 1130512369932877872) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3556941843) (lf 126454307283046) (lf 972881983854805024) (lf 3556941843)) (node (lf 1450033) (lf 123159664885846) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 8486529212276024311894) (lf 16175079633) (lf 16175079633)) (node (lf 17249018073) (lf 5534689829625983565832) (lf 17249018073) (lf 17249018073))) (node (node (lf 88520954912905) (lf 1116998270033264704) (lf 7969885249331675054128) (lf 88520954912905)) (node (lf 16577388695) (lf 9150485875051465343020) (lf 16577388695) (lf 16577388695)) (node (lf 66526426767385) (lf 1103500665089097736) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522841) (lf 972881982244192264) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 8191075026037589147668) (lf 11074183301)) (node (lf 3422855203) (lf 7084360455804573614104) (lf 3422855203) (lf 3422855203)) (node (lf 15369543875) (lf 981890284097372214) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1130512368859136032) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 85772107710471) (lf 12751912982) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 864785696924631084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698537163) (lf 123158188081216) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 2007230) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1026915279751708679) (lf 122056528871456) (lf 1237015)) (node (lf 132504104607919) (lf 136354475507832) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 1080989269525135460) (lf 14430134419) (lf 14430134419)) (node (lf 17249018049) (lf 855766401699463176) (lf 17249018049) (lf 17249018049))) (node (node (lf 711654513434574986) (lf 1035945571099918422) (lf 972888582937837642) (lf 711654513434574986)) (node (lf 2039961) (lf 1117015864433901612) (lf 2039961) (lf 2039961)) (node (lf 122610245066955) (lf 1130500272888872972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 111059801817096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3424615) (lf 882809990501924884) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 819738702179123224) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 8412679167994082541622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 1130514568150859812) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436088337) (lf 1026904284635267079) (lf 8191291199919214952470) (lf 5436088337)) (node (lf 103915728511147) (lf 1035926880811532340) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 8486466154184659615816) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1130534361642156102) (lf 2056403) (lf 2056403))) (node (node (lf 100615985488019) (lf 123157383012404) (lf 7969903257133114802212) (lf 100615985488019)) (node (lf 3691405347) (lf 1008905284120641580) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 1117024664016584816) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 7969714090555602108424) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 136354475212807) (lf 130855037943876) (lf 846763051944411276)) (node (lf 105565935550622) (lf 8486322028001467220020) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245099727) (lf 1103490770289606676) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 7453178237092054122508) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p38900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c45c8796a647026c02880bca6431d0c6b2531f80e61d1c98f808f036606b40fd531f8e8e2fa6028805303fd1f7634b8be88eff1a1c6b1477b819a1dfc3d440098fba1f943b5877b0f1620e4004531d8fc2083498dc77326331e8c0665313843e4c4a004c00901014c5e4548836a62b087c75b931386664c461dd8404a61f1f74760530d8fca21b441c4f1380da01bc74b4f0b84b20baa760c261055d38563a1859d0c19079604e81e4818f0cdc0638dd38406372e2008d95878e10125f6c6c31e250b665f486a117d9031e792930d05b20cdc96d8325012e4b949608337058e0ee416583fd080a101c111821f018e38547608dcf1b96374c9598d949c2b395473b8daf25663852760c09705e203cc78540c78e86031c282850b0a123b049358ef8a61b0b64972930ba5823ada984c07d000a05b2983c0a5069a4c163cc930391761ff216cc2c705b14c0645487b0a5ff33cc3508ceea5fb1ec497cc8a90f45200e3bd8802801300242404f0b86421d0c1a692b90ff6002c035806f0ed6384c70f87e924d60b7c3438e229d07025404b8e3485b30cdc16c83b90809393671a820b1c25383604d81f11e15136e42284da9b4b22e43d642d9866e026c97c8f250406088c10f82151d6e025c19282d91cee38347268e8301fa142c97d81970596369216ccf25066e026c97c8eb7064a025c10a821f0446080c16c8e551c2a3b1c28592b3059636ba97dc06b25b14ace035804101ee065c743c07d019a4acc3c542d99e4a0cdc04d92f905b23adc12e8325012e085410f822304061d1c18880750e861bf437a82ef1d0e0ee41fe82c3080e0d3433b87fb24d61dac3f482df0d0e388c0358ec09d0f03f40808e871cc6139c73047c7911e1f1a743c7431d0d0b660198eef006e1d1c19b809b25f20c4479287450e860adc15c83fd080a101c07382030446087c10a84e305961b5497d82d91c2a383471182ef1d0f1a1c5e842d980d63b0434382d917da1a645f342d98a0a0b641778e8685b339546d7819701ee0b6297dd2fb1c253b0619280971d8239fc7308f0505de03f428592b8a5f7394c7538e351d663ab407e8321012a0484285800ca5f309bc17552f788264bd61dc83fca4cf499c1a652f3863e01b406692b90f46101c3b983fd0fc20e9c15652f1a5764bbe20392ed874e0ff2967d2cf0fb94bae105816ca5bb079c96e52e991721f72973c8bb0f854b963a392e3862a0c6404f833325c309a41754849842a1d0c306860301d2091c2004833917220ca3bbc8bb0f4100360ea87c30f8e1dbc3bb87a11092033400684d8a5af0854196841908010b66035809725ae0b6406652df819a4acc3e552dd8e86078604e81e0a5b7085420a8400a5b3033496bc79f1e2b1dac77fc7cb045d3bbe10d92aa9c5b049c0c2452381fa38b4036822d0f961f3c3e8876b0ee61ddc3cf87dd0f1e200406682af010a01f41a9865f08e6148c0218eff1e2a181c77752d58f66223c3f152d382da01f4968c7ad259f22e43c552cd91761eaa965c8c1113d4b0604f92c0a4b7028492d52c98ef61f92963c2470c4d4b164618885917a2212961c7e5019a1dec3d341e58e860792960c33305cd4afe1dd92bd882a0ff2716c2030e8608141038e491c5a02740f252bb84c20ab20f2c12f03c94ae61a692b7819a4ad63fd92b391721e7a785c0590179226e3a185070a063bfc9358f0a8f071e0c44d52b18e261e243aa52af8dfa1bd415f8678a55b148427652ab8e8648b604e81e490331c4c91643ff8dfe1bd424a84970a36168a1fec3ff01ca0ff23c3c78710314a0e941881a8f0b1e1445a52a9a5161e263c488bea54f1c5439a52a58e261d5a93ed27d10354a8e1bb92a18e724a7e1ca929d915a201e45e88068f0322bc3c0882b08111e263c488ab0e714a6e19f8408a5330fd43a752978e4211d42c4529584461004074860aa5271c2c3ad8740a5231c4c39c528f84d600e2946c789104d4a2e38f8756a513102c1d89287904e2046460881090132024205878110554a1645f928391822012940c375072949fe0b483b09147228c37447bd8f0a1ef293ec8c1115549ee3858740a4f3091c31452778f0220541d8485d918221721b8c8b110110d7e1b8835f01d549d637e86ef24710b8e19982e2a4e70d2c115840ca4e30cc4172526f8ea61b1445f88c1112949b638f83aea4d7028428a844309c549a61a892678fba499645c87faa4c70fbc3a75261894a3f5a0dfc071021606fc047525f911e1eca136c0dd01c600e2135c26b04da1c222d0c72d0b4201dc28a8494a4bb01dc28a8492a4b7145c271525980e204440e584c9011d495e36986db065e495628f80ea8acb04b42b252538dee1c0c2d146058a22085c3024257821601c40e584c7011d094e12b80d304a5494630b85110a99493e0878372a49b149441988b91099492e19786bc8b4f169c37c85a0a493187c3a752478c2a1d3a922c70f05321972921c7650e9d181e2878077097210ec24a46038c0e039c301523f8a1e48fa920c071021a1314047523f8982153291ec3f70e9d48ee37f86f124730fc43a75237866a0b9a91ac7370c9e48ce4568875917a21d2918c12d026e07ea917c5350a8e03aa916c7370eaa22ac915c8c1117d48a638b85b70e7134ee2d78d3aa44f1c6439c5225868e1b22911c37d07c9488613783310585) (ReplayFast.packedGroup 6 0x1d0c37e86f51c223a2c7288e9f0cfa01ac18e80fd24d63bcc2818e9a85b3141c28182d89cc7087c9884dd382064c8a6e7c1291ddd279e98592b700e2374c787833b25b60a9496086fd0dea372c73580d301ce03cc08080fd0d7e373c73189e70cf94ade6e98f0f06764b6c960876b1cd549a620283c9080139ae19d831f054a01b437e86f51b96039c11186bf0d761b0410d867d1d0611ac9348ef31cd6140c7594eaf80e6087c757526986760c7c036826125e613dc35f86bb0cbe1b049348ec09ba73c3c19d8dd29e1f0cfc0844eaf8776061274bc1c9082a042c1274e4d86ee393273fc06d0f4a1f8c06686ab0569387e45c87e89bcf1d0c9358de71c3e00f40cb807c9cd71d0c756926b1d5539866f38dab807a029a5f6c8a90fc120de41b8e7e979f1f3c446c8a90f1d0d260368f0e85b33a6c9358e9682e701ac06692fd02e504265e7810906923c9476580c70e8a1bf437a86d50cf23c243a1926b1b56223416c92e509ce2fb46b24e4d87264a0c1f34e239182206a446c88d05b63ada446c0a10e860ccc175803709c6039c6e5483785da0bbc9608eac8fd7044430d82548ee710f427a476f81260bd40544109821238ac0638ea3018e1bd437e87431e4a3b2c1a4883707fa0e9c084877300d63c249358681012e0c8413092bb0fbe1dbc3f582df0e8a1b5497883471dfa19946c647739e4a388c3b98ead1d36027c19982e705d64b6c20082ed04b239841018223043603f47828e410a160254979477380d60ff41d38f2506421d0c37e86f5014249ac3408e6b01d20ccc2718e8b1d5600d428486651dde33b450a82b31c9a1f843b987a3111a03341a586ae9cd71d0c93580a10dfe1bd420080e70446138c2d4803705d64adc7454e238e86388c70980a106660bac200803701ce138a41bc34902121d0c73588371c46384c05092ca906f39ac1a481091d96031c79287430dfa1bd475780a124d61a0441b8e8b25970ccc175803709c60f1c0738404906f1d0c93580a100d60c8498583c7082a4b2c074833309c63aac7298035085a142433280fd040e3bbc6538acf02d2121441b8e8326354b2e3a1926b01421bfc37a840501ce088c27185a9006e0bac95bceab1d6619942c28d469d5f3ab474d809f06660b9c17592db05da00cc12c8e611dde0f1c07e82071c82101404a822325e6142c7824e6b812e0d240848ecb018e3c943a184151d4638ac73582071e1203f4757926b0a123bf26f3c74324d6379a3b5c0fd01f2368a1a4cecb0ed603f41a484151cd50d263b58bcf25960984792868700da026476583210e8a0ff41d392bb0fbe1dbc3f582df068a0d2436a8cf28ed73c949658687256e2f3c28280991d960c847578203040e082c3b582f11cd637bc96e8e46a5e333b434c92fe8ed7098403682df0fd21fac3b5876f0ff61f7c978834ca6170f6c981c3cd07f93abe0368321019a1e7c3d1876b0ee61fec3f08ec11d5e4aea97cd29d0e6d4b2e9858eb725ca026c17692b7179e3c9428280991d960ccc17592db0066096477792cb25e603f473552cb840e082c71752b7821238aa94fc7eb26060d420dfc053037d3c3e01f807c9e074a7c39b4109a62604245e7479991761e62779d2b706a12f3e0638ea2821304245e787431e0649ac7844de79de6139c6f34f039e4a36ae3328efc979f3c945e7868702121d143a18daa9dd748ac4394dcd8dd24b2c4394dab8d321b546b44bcf843e079474181091e4a3b2c19080c70e863a2c71a806d0cca3aac9358bcf1b563ab47598505041a03343cf87a10f461dac3b787730ff621143f08dcd055a3abe1d383fd080e1a641a94dcd8e861994755926b1d5a1414775477f80b602f2084c21f03ca3c947658321018e1d0c3bf926b179e04249898e8b1d6638d4756850b013236ac036821f179e3acc1068f03019a4ae43d184070ee60ff43f083a7056536ae03980ed01fa040407c80f31ca63abc6d58dcd1bb53c0e10f8bcf1d66083404c806d03ca0bb478180cd01da040407c80f31d5e36ac6ed932309824c7a781c09900da1e843d1876f0ee621143f082af1dd7005c26c4e43812e01b41308ec105be38563ef8deb91761faa084cf25018e3b2c3bf821f021237ac34387430dfa1bd433c8d629bd7025c10f8bcf0e8649ac0f280731c823a6c782820d04c2142c97980ed01fa040407c80f31cc23c0c6de8de91b9b06cc4f3c0510982023a084c097179e1d0c93581e506420bb417782f11b9a1b0c1a383490212390474d8f05041a01b4760850b2585136e97c87e082131d0c34389e70a0a1a1c26d8097263a04243b987e11d823a8a084c09b0e861e8c066820d041238c47218d571c5e335c02d8109048e02f226dc0971bd63a7c787806d1d8213ac3ef8eeb0ede10c426d4dcd9b9a1a1c70a4f1380da3b0270ac7450daa1d0c6b44dcd979e1d0c93583211d363c140368ec10a161f843b9888d05b61aba5e7c51b1c291dfe06386f50dfa1a047928ecb0e8a1dfc36c8bed26411dfe98a8bcf018e1bd437e86811e4a139c78487430efd2f3e98a80c71e261bd437e8681043e07947928ecb06421d0c97292bf265237341788bce9b9b025c6eb8dcd1b9e3b0407e820525854ca63a184f709fe142c2848de71de63be417886090a7e0b665f3869705b14c7604b8dd71b9a37ac98e8ec0a64f081406680a7264b)) (q (ReplayFast.packedGroup 6 0x1a43328ec09bcf1e3c3a1821f0a16080c0348095019a1e8445d87c3108a0b64935879f1172213476b8ed1094e149216cc0950a16080c76a868705b122863c78213043e1ec607b8e588f1f089471544dda5860aba16cc4dd002a0752158c225044238aa112cee101ca08943c782b12672039c96d8e2f05b21ec418f8323064e39547298e6d25820da435d47b181ce039406c80690826395407c87b11cda1afc35d865f0d820d4c3ff88a90fc20abc7608f0a8f631a4c084478f844a4ce4072878f1c764b6c717478f880e0b647704523917a228437442d98562089407380e525b60ff41d382d9063e0c8c1938e551ca639b496083650d750b660348121012a080c96987e510da1f240ea42b1844a039472892db1d21089611282d91d46088c0cb80f700d20ac46f38e370f9e1f44454888f0f1e1ec43f087a5100201f40cb820300d200140b7857b032e03dc07380e501be01a4042849d0a4639dc76383231d82161432f84991d7d148e003800301ee080c07380e500d20c7c1a980cd055e1b0434d86bb0a4538de0cb80f7040608ca6f3c19701ee080c5e787ac85630ac46d5c3a7256d1eb60348de6844b0b640cb9339044a38ec090930a844b0b6474882272672065c07b820301ce039406f80690e8e1d1471d8259012a048411281fd1d1a08b421587cf0fa24cb4454888f1d521dc43c787b10f4a0c8c0b780cd0af61eb403f8019093a11c421684931da11eb602082cd1cf1089699c8e3b012a096407b820301a603640348dab1c6e3b5c112803b007a01040218de31cf23b3c05e877f05da13a475d8ed5063e13e495c42d9880e3a3416c4225a67238ec0908095044e057c112819701ee080c07380df01b201a43a1874500fe1e2c45c87690f5a00640b7842d0af6138c3018ed50c5210c421a8ecf1da212ec2494e379b56065c74d803d008638dc6f14e9b81ee080c034933700fd096607280d904b2098474d4dab844e057c99c82250e86127474f8ed71b563b3c25184af1da23b6c2c9860f0c053a7e25384b11d3e3b442c98eda9b574ce471d8121012a089c0af8225032e03dc10180691d7205bc3d688b90f2e13ac6d58de29d73039c06f87430af6180c3078edb0b0239c47684e8da6720e9c1fe8e3b0242089c0af8225032e03dc10180e701be01a43a1822f0f9e22a43c787b11c6205bc24e857b0c063a7c76b860f1db616042578e8c9d3f127407380df094e12b4746ced11d9e39c621d84929c6f13ac7674e31832e377e07b87b380d2021216cc19701ee4ce41018069267a0ac47198095263a1eb43d988b9111e1e2c3d282d9019a377c7388de7808201f26efc0f701a60364034807d007600f46eb877f017a3a341828de68fc700f405242d985b23a7c1118e908563065c07b933904063a243f18e37056238c417e93411c690ac60cb80f72672080c07380e500d2096c0099309064e21b472487e505611f8e1018e89267e065c07b8069263a1eb445c878b0fc6377c01e807c9d13065c07b831f00251f8e034819704064c743d9888f0fc61eb445c878b01ee039c0729343002601f4193800700823a24158c2b10cbe1afa744ceb905fa3a229a1c197040603dc9a0c32300254cf699e8747044e4ce40fe933f80d2065c101933f263a1eb445c878b0f66223c3f1819701ee080c07380e500d2004c03e831f06460c9c00380411cee0ac4996865f0d7e3ae299fc19701ee4ce410180e500260c7c1918e37265a38d299ed339032e080c0348e33012a048498e87b111521f140ea533b863a3aea16cc74305b1226e285850711361afc33a8efca673074c72352d381ca036495d82ad1e173c2c729401380d24c2443687e5055a004c00392d2a61301a43c987b52611136e26d82b2a66f1e3c45493358f9e08ba78acf150f594b8698087c48eef006406687770ed93a9e43687f09cef39dc753809f25c14cce1dd92b6a6630cbc35f42fd84d20bf2997c1271d5d20ee412883aa65b026c18082e6a64b4c94066532b8f420332994c32f0da51eae01f806901ee01fc3d58146a647027c1985321a5e2103217ec09f05fa0ba25e7cbcf04594c7e446879aa63b04840b6531b84364c561968400a627102460953119186207645e881ca61701a407b8207045a05b498087ce8eff026c083830b0efd4bfe11f81faa5e7092c31452f1915e20aa3bdc77b10a10cc6137833105d54b9658092dd828628fa965c86d0ef108c696f82308f0b1e1442c52b788260ff270cc7130e6d22be45888ae8f4f1e9c06641e59c76079470c528d90c621c44644855917a2152932c19107293c861bb83949d370bac75447e98fd249941a64e479dc2398c74d8e4690371024946881a9de34a741c94eef8a7e1b6274dc21b1b953a2e34c8d869cd70ddc1c94e67843610120f2c21903c9398e19d832d0211397e1be83e69c1b041470648bf918222fc95247ab8f5622ec3c64e2786ee0f9c40d88c111561cda709c6fd0dea384633e86be9c17144c0754de7863a0c7c74549e78a3e18221aad2c1067e1d144f3810906764b6c7318dcb01ce080c10d82230d7e1aec74186c10db6148470882cb057e19d43b583fd080e0d543ff88a90f1e397c7098d9d1c16389c18e80691bce3bca72fc76b00d639ac7298e671cbe0c742838ef29cd701ac75b831d1de63c846f3c5070a0636e46f38ef09c23) (q (ReplayFast.packedGroup 6 0x4982040c069010101f6034807c810701a4041407f80d201fa156c06d05590b7e04b82de83ab02540ea448180de1202052c093014911fe037847e890b01bc242448380de120a15ac06d05690ace03682b282df01ac0b7417180d605c20b6c06b02d9136604c84d8814f024c05340ab812602aa3a0c70b0e8121de45888a290e322c443f48619162218241ec8b11079205645888148f7722c43dd4843916221da3fac8bd0fe91dc645487708fb322a43ec4259917209623b4c8b90ed120c645c8842905f20c441748239062208a407c831101d1efe41887be90c721c4431485990e22162420c8711081222644e888891032274440483f913a20fa43cc89d10f11df6460877c91072304441487d918221f2412c825112521be412886e90a32094428486d90da22423edc86d0fb521ae447886a8fa3223c3e8476d91761db23ebc8bb0fad1ba645386e8913f2294374477d913e1ba200cc77d00311de63bc80188eeb1dd400c47718ee200623b6c76d00311da63b48018979f03dc0348bce9bcf01b46f34edd824201ac9754e97842a3a5a6e5ce631b953b5e04f927085c7027c1714ed5821a48fa768c11124a119663868658874b1c3c1d242c380ea0b0a175c09f05d50b9604f82e485cf027c17342e9813e0ba22f3c7430bcd17a63a185e88bd71d0c2f545e58e86179224ac077092906160398184831701cc0c5418d80e60632047c071011d02f604d80bc831301cc0c4418780e6061a32bc70d0cad1976386865c8cb71c3432d41df813a077a0f1c09d03c5125e03b8496893301dc24c449380ee124a767c1af265d3b2e39392929d8f110c92e425780ae095a760c075244137160638dc49b83031c6e04dbd818e36f26dcc0c71b7136be0638dae9b53031c6d44da3818e368a6cec0c71b3936660638d989b3f031c6cf47e98fd20b7a1a4c0fd040a067499b83489c5b049c0ac4bcf979e01f20d5c21300e606ac7164ebf85f2202c3fcc89d0ff13aee07c83489d731d8436d4eb7884e1d3a756c105013602f41278ead1d670fbc1884ead820a026c05e8251049e0c3c92141b380e6084c0d981849d570fcc18847418b8e1d02738c25507c21d742e087418e521d023f8c2df0fe221b43ce80a48c0b0bc4177900c8937185c302408580da021424d878b0cbe22e4987408580fa0214021849d1ce2472a754c61b04a53a8e10b861304a13a7e03b849a9d371824305855b0bd5212e412884a8f8322e43e04e95a5760b6c9334e91812603cc17a804701491f9600c92cb0fc936ce0638db29d1b04640c8816c9cf30b4c6e44e77842603aa736c43b08d1398624685a49b93031c6e44e59813e48da72ac0572481394e19a86be9ca3146c34042af80da0aba3d2c0711ca103363d280cc9ca317142e0808e9c8f03c49934e3b8b9e18a271bc1130a1e03aa717c51101d502a699280a89c570d74075479f818e0b4c6d942b1819a0ac43cf489b90661e2a084c33b25b5031e0638ee10212226c7704e11813602842784def88b6133a063c0c70f463b8226dc4db0199379e19192ba908b20d445d88449bc7027c19480ea9baf01a4066879f11721e2c040800709b922861b580ea91370cec0638dca8f470cb43d147fb819a4bf40b747e18e86138e05084e28f8701d419580ea8f6314fc36d47a98d86149a3d1c41308011e8644687ec8f1f13e40348435094e1202198c54301d5089604f833505d600dc3a1851909c5079628986fd0dea027c19883351c21031e11280c701f203dc0f28e5525ee1ec406347458f5203321aac0cd0f3e22e43c5808085b301a40cb816e818f079416480c6856322e44268526818f031c7654225842a3b82063c22503ca039c07286bb018e3b82112c745044a1b5212cc79f0199089611282b105e21d140f286db01ce039435f86750d824ce49918e83040601a477e82591bde14042738f08844b1d140f286db01ce039435f8675044a1b0499c93231d06080c034874705b20c5427383551d663aac75682230a021e3c77943558e8a079436d874726460b6418a84e7044a1b0418e835504463b821aac1e501ce039435f867526724c8c741820300d23be478285011de50b661aa8ee0844b079407380e511361b0499c81e526463a0c1018069044a1e3c16382d88f1f4cec75442d99de63aa41778e78844b079499c93231d06080c03492f5080e0ac418e822501990ac60f293231d6d09669918eb7063a03343cf88b90ff60d4c770840725e907960f28ea2844b4ad41a941e58f42039c07282d90d7e197c3c78213043e0ac4112820300d2079472c82591dba025407b84dd0e86140c2838ed524d63b423d0c0e701ca0b6435d878f043e03643d1831f06463aa43d08eba8f471e3c10f8e908f430d9417342d98f1e087c16c8ee5064e3a4216ccf250f1e087c1588edd11421e3c10f87a105b21e8c74887c3043e09623e1c50b040601a404a80cd0f3e22e43fd821f09ba039406c8ea91d760b9c176869906a11e8e3c7821f267238ea16cc78f043e4ce416c8e3a8f43391c28588a1040601a404a80cd05b21e7c45c87970f1e087c04a80e501b23aa4173932d05da1f8c6f142d98a1622841018069012a03343d188a90fc21e8445d88450f861e7c45c87970f1e087c07380d90e860b642718de7087a14842738dd71c5639826ebc0951d2a375c02180a69c57) (ReplayFast.packedGroup 6 0x3d9405e83bb03f60fc41fe421f81fa089c02892eb011e374c168906703f606440cf83f5217e45fc1dd821f0316171c1f051738fde1f1c102909b02360752560c22704c20c7493382df05da0bbc93891731f1a016c05e81fb07e22a441a38ad50a7e2b028b9c051011e395416884c922e6419c2ba917ea4e30bb411392711f1a016c05e81fb0e960fc454883472575499e130831d0fda2fb415683a701fa400e10287ef0fa208b47f7c40707f91fc621d8e9e835707c497b4173874e05ca060d19b04c20c7406080f903563fbc3f890029fdf478c7f780d525b5494613092e920730ab41d383fa9fdf06ac060919b23c63fbc0e080f904c20c749289267042a09840368097082a3b3c12a8ff90416066c81b861b0c2640d49659038a4cf098492884151d9e3fe492cd2ed256d3fbe8f181ab0182466c13092511fde49641d38de725921e4c75d819307763fe292cd2bd23c5494607c831d0fe3025c178803d0fe106ae0d591569c030e8c92841ab8182466c8f18e010355449613582a29c434b3c6f34e01831e041410a841504aa093c0f881f50936380406381930342388474a90faa11722340404e01a0963804063819b212e3a5630e874e8d37147421d8494835706ac07c81c1036a073434d92c90f263aec3d98e95212e12c427590948d371fa4130806d063a025c1568f130e46197c845878b0f1a4b341f19125023600fc0a387691cd618d434d51258f82412c847c20b02420752845c0f91d761ecc74a9097096212a484a8607211d3a5607c8ebb00fa010c84547e981f20c7417787a08357041410a8261063a105412781f103561fa43c592e9258139c6387870b07c11fa6082824f03ea07c412a80f9018e3aec3d98e0126161d3c84a861d0962425a0d5c26100da0c7404b81ab05de419c08d8ebb007e1e2c3c692e90ed24b341568f130c6a051c39183e31cd61a6e2a9877d100906ae07c8261063a1e8416f90670fda223475d40c1a3360c748f180c10356400c7bd82f101e644920d5c1ab01e640ea0d5c26100da0c7404b92fd1e6e0bc444782df253e197c3f68deb1d4e1b045f6879d055a499c1d381ab1eca082c99584f70d363f8420dc33b0d7903068ab80c108363f7a24dc3bb07f9106e8f1919b05a204140c78051011e0854130831d082a3a5c959825503e20b7c84d87ed2306012c3ec8bed05060ab4783838f074e0f8473885cd031648540ca90fc81831fa407980c120063cdc16883130c0a072452b40c18fd2455c08080ed2336478c10a92591b7a36ec7ec930725a603041768e0d09d61d3c20d930b1f8a3d2c0e685751fb503068f1919b24b24c1c0808fd9018203b4130831d111e0b7c32f87ed260236ec6de8215082a22f47a5811b261606d40e68f651fb605bc2bd857f0b023f747e7851109363a5474f530ba5a6492412a53079b7636f410a826100da3e34177888f260e22f47a55307863a3e3417782df0fda4c0432f81011fb236ec6de80c1012e046c0258771085a4c1c0da8f6502de15ec23d8fcf0a1e3a7a983c415042a03b4127825503ea492292cd1e324b207c474b525982024c1c17782d100a2419c8be925909d645fc2ba9172a60f478c16881c900a20854076808f082a3a5c983825503ea0d2c1888a591d7314e475c5307882a3a5c52481f506211fa68cd831d0fd24c1c8018f7b05e244968069124a613049c0c2530784c201b418e809725fa3cdc178888f05be197c3f68ea726022fb43ce82ad074e499c0d58f65041604840b787a70af611f427b8fcf1d3e10b421d877900923f12933cf3724ce3d2a97ec2d10c0a0c74961d183201a40ea933c04501491fa68cd91e324ce1fa47bd912504c20c74177923705be101c96187eca5f70c441f992508fd3098404b8215020a38340f882ed0fd2101c97bc1c1049d499e9339156a5eb14ec36d529f863a4a7c16f512585a244921c8c261063a0bbc447839105bd4bae04b84070fd20bb46e983f103f5499e9338fdea5a7016c082830f03ea02f2965c4fd26324b0e5f692c1a5da0ab21c8c261063a1fb45f682ad0e461f64753806d012e0e42933d2b324cd4aee36d8ad4a56f379c96a8edca56b0cec07552b385de49c61689182a4cf478c10a919b04c20c7404b82df0fd2101c933439180961de414182870c6a0e44229864d0aa63732933c261063a1fb45f682ad074e1f64028810505a2072412a808f2136460c0258573050648541c785cd07c14986446807ca4bb1e1c374524182420814920525180b20572920c78b0f82075291fc41707f91e8612e804105be1e8403e5237812e0bbc12e87e8a4434b4403e51cb8f420202806c04704ba3c2e16f8ea70f3a0292784c82f08151106220843f0e113c1610682589dfb01f49688edc9df30cec20148bd838222f2772c3af1d5b20444024e958ac217aa746c7d90fd93a26079804705ea22a273fc3a31c87017c0ac4e378f1a1e640534e278fda2fb46f348c1832e3b7245ec05903e23ab245dd30d090122e60368e949163083497d400d813200323f4c31d0fd122a604993068153024c05444dd80da137226dc06d09b5229e38c8e26914b0c9c73f400980de0022451c207256516862d085a28f57046c3d543ff80ee0ffa44ec2071d19224e03b8e3685b3081c16c4891840e3a223f1c0930fc5223e1918e42906f20dc770487f8962)))) (q (q (ReplayFast.packedGroup 6 0x7c41869249084207041294083813600fc888832d08320854449925122321e2c04184a309d6445a0d5c08520ce03bc81d808520ce03dc076805b0852438c0d591568da307dc36841ab883206aa871c429010a419c07d80f7018e466c061805b22ae098470681f105da0c3416f87ed17da379c1d391dd2153108c0e082531ce24922214c08520ce466c02d91e301ee455c07d80c308320cb410a92510f164afc214803f0106443c19682150136224c85490ed094613ac871511d879a0fea887d2bf215243e2214d0a92095108621484210e9d1b463a786d101760dca886c50f0929434628884c90a9942fe25f8498835708540d55073842a4c52833c05b05a63f7a713c3a71c4d403609381ad02a9021604291b29b57096c3d692cf0559051e261808e810b466c02d81471b560212801c78b1fc313f412c4dab9fc21e2c9748dab1bcd3f863d682cd23050216042911e8f4710743a74085a336016c042810720560c8c06087a28f431e54366c8510a550f8e10983e288ef08840c243e3884606d41274085828e466c02d847702be021436690030646098404b806d0f423834840811b007e01f43c592e90ed2379c78986350e460f8c2a986e90f0e0ec2042c147010a1b366f5902a810b016c8cd8147010a11da23cc6cd0e9d021619187a1010a44ec0af833f08f21e8c19187ad0f164ba46f38f130e460f8c1d89287081111e65e782cd008245b2042c09b00e60c8c130809700da084c7069081023600fc03e878b25d209643b48f1309ee10b423c80eb23a60cbc04291e50b3a142c8f04477a1b2403409084770f470b348b644778646098404b806d00821eb43c58da525d209643b4816f1e2613dc216857b08ee197c74f91d28f430bb418587a122d9051e8cd805b20ce41cc0a380d30f45051e169814715834ccc7b2414788260cb41918261012e42a47bd814705be0bb41b98ac107f6088c7ee88b10a1613f47f086cf1fb140e61918261012e01b498c8bed207142a610a8419065a0fec1d392b6a0e70b4c7b85067a03e3ef273bc0731ced407e169805aa01b082c86c5003840a44ea6f5c03d1bd53fbe368874e9f9f18b43284f0b81de00f403e479d84461e72746c25d05be3a341434ef9885e11fa76ec127031939f61d38de69c6f08bc05387cd8f321f32700c44108d1106e28f841a8f3b0cec92a46058a36124a02dc05b23890306179900c80b7016c8f1919b018218143ce901f1c0206740cb90731d9e4342700c03d01fa37ae71b807c917b0ddc1f2479d863e098481d803d117918168d9826101fa0c7c3028f3705e20b7c753879d0155181607e831f05a2181496148bd81fa0bc478540c1a3360c7c02d80c1221e3ffc13082f101e60b7c753879d117a1f8c7b848bd85a2403488640c1818246ca02dc05b238921362878492906f0e4c3f7c8070fd320a4204449ba4be1dd202dc05b2365105e06a80d3080108c6187874e828f1fb48019301074e3b7202dc417233608c48f1849b01fa016c7b8814720a63b3c8548197040e13ac88b804306934cdc03e405b882e126c8cd91e300b60d2476785271d9e13ac87e80fd23ea010c920807c8a4f065c87e44178fde063c8cd823123c6105c07e85271ee2446c0a390531d9e071c854911d040e12c499b87b28a4f1fbc20b919b23c6016c0c783491d9e071c87e80fd2426149c2589214882f063c8cd823101823dc488587e9038206d482990a9007e3aec08c84168fdf1fbc88f414784c20c740ce803f1d761fa43c5878d25d24b341568f130e4639341be83e7103e051c40a811907611fbe24d919b046236f48f1805b06923b3c78390fd032e22443f483a7230638040fb923f0e9d149e92087b286930d2484d449ba33608c46de91e3018238fc7b8910b042a105445e9053093600fc854819302321fa475d84178f1a4b347268146846347148d9911f00f2016a10fc0330545016e060919b23c6016c10f80d501a6040c7678f650242081420283a71bce08b63ef92e703a9087e8f1919b0182016c7ef8ecf00b208140e1808f05a2087c0fb822d0462132490a819921f908c607e826100da0c7404b84170462149a20bc31d0fbe37ac20b423181fa098418e82ad074e484c27d8231217e45d40cc84c322fd08c67f79236845b0b4404780fd040a0984036831d012e08c4260822d0a4f1e9c753841785be0bbc8c1422d863a0984102822d05be0bbc41b8e7d217e45d495b85070a121d3c1d39181230a105c1118ef8845b03f4130831d0fda1fbc5f687d1055a4bbc1164231909a127404d820504c201b41188526909b048487e452781fa0c7404b87a704b23a9c3e5884d05be08b417783470a4e45f2118c07104c20c7427b8fcf05be0bbc8be84fd09fe460411891849f9f08141c8c7ef0f8e075210fd2fb1ba5016e10f818f00b6040c833405b843e063c07e822704c20c747e78f4b1582046c1c88f8d00b6400c16f82ed017a07ec1f88ac107f945ce0b792e103a93f3e0c780fd044e098418e92eb03723f3c16f82ef05a2496485f4fcf81fa1fbc3e88205045d08c611192b4843f03f4102806d063a025c10f80d501a6040c7a590670322067c7b28fdb0776062c1fd85990b2a101c7e78fdd0a0e08c2833c0d301aa1014560c3a707764adc7b2421f844e098418e8ac122e60b7c17682ef043e3d2c7c6819100b6) (q (ReplayFast.packedGroup 6 0x24ce1b88e6a91cb239406c80cf04a2410c49985b702d2251c06780a1013e02748698ea30bd224da821c0a120853d0e1ed83d3266624a47a1894785b6251a821c527126d3d0e472802d003a054c067809f1246415c8218197033205a47a1907512661e9449c5351a05e0bcc8b8502585e60bbc8125167915a201c735500ba0160bc48b3534f8142026c29f84f0a69b18bc327534b81b603642028ee0a567091c0fe492391ca050c491527f8e4a49fa4a8c95107e2026c016801d013a0f6c1e992b2a693203c42d534387e64d0a9a2c3ef0136027c9a25347911220829a2c36106294d0e1488316a6670364016818d267a4ccc49b53418e324d0293bd27711894d061d887390f0e22da885c70f22154cfe2a684f0a67b028404e933b8ab617aa999c02d01b24c940c2532f8e1e4a62996c09b013a09040fe53278a7218a2992c09b013a06d40d781f8a63f026c04e81fc84eb21dc462427384e609d4384531d80da096c3b4530f8a0a10d4332848489071994241530d82421fea985c0990a060962983c0f301fa3ca2982c25b05054bf638d8754a5f7043c97bc21501d54bbe08792ed842e03aa975c51d0931015602a808ea5c31d8436a48bf917e22aa969d21f2342199490452cd8ca64b2e9198736890f121c01c43b580e60ed2961c62f0ca14b060318e00a57f407c34552bd8d8e4aee3c188b2a56f416c913529f8e524a7a425c62d0c66328200cc84b00310ed603b85a6875b0eb437083b481071b0c3438082a0270c7418f9012a56b19d416152b382b207fa94fc5c3247d47d602391f4a4e349843cd5267a63e029292cc0ef007a029a92ac09f066603aa928c43124831db43c647fb80d61fea91fc75d24f548de3978708a427035c06a86baa4230c7412e82ef05bd47d617a80a5260a0d428f2c219025e06328f0c59323bb146c24c51b38a2a46ca8e9c21b06660fea8e2c371105546b616d86972359461605d8200a2eb0cb42024a198c5a193a50ac87d10e5281e2e8862493ef1d7c3a749e58ab6179a0aec12903bd055e0ae801f02ad259634b8754928325044f2917514321c2c3a1896513ee1d3a4c1c70b2309259604a80990126025c1fb83f512ca260c1bb83eb10421fe444482f904f209fc5038659142a18ac34749f78eba27da8d9c4430929466e3268843110d46163ad874ea3070e5c3728650a30349ec37b8658a2ff203c1c9517d844e18928bad13b22db22b470c51578dca193289dc81d21b1447e0be911b8e6216a288cc76306da1b5288bc10f0c42085c92b51158ec21d3a888c7610a8a18a2887c3750761442e1f6874ea1fb17b495250f98482188a876c81f06e23c82871c5ed0bcd437634b868ca1b3025404b83e8a163190401c50a98e961b4a852c08d09a9426623084f4a12f1c343a750958ec61d3a840c44f0c9941ce320863f007122861ad88a0a0cf40e4313505ba5e2102a81cc245047203aa81bc34705ed40d61bb83eaa057026404b8fd8a03f22bc4434ff9915e1ce27ecc62f0d1d399e1998e66907301b441c931725923ef698c800f055d3d9604d810501d53d2e21d84bb09251dce3b984e29e033d2c1058f009e97429410791149e03083486e4ed38902226c0404e2f842e044471741b3825e06ca767c5ff1c4f156c2f24dbb843204bc0ef4ac18b9e188a3e6c0a50f9a08ba368c13503bd149e2ad85f50bc910660ef81e1026e1792041c2ef04ba4a7a02dd1b30106016c8cd841901da149c07b80fb01de455c3688423018e2b046dd8e271ff23b3c8154e27831e066c81b861b04aa08548154dbb8646098470681f105da0c3416f8e2721512b060c78ac10426095430d92bf20712b060c790970c36095410a90988da340d478080c7031e108c36890f90326066c84a92111c1a07c41868e9504a51b4695f91dc8a4f3b4c20c808300b6149c56080ed05a63dec078822b1e6e1b447b28ecf1f791b4602c82d31b7636f40cc8fdb1f7a0cb420986d1164202f430c8f4a95830b4c56045279da6106402d852705a603fc7ec4ed380b6108c80f90731f79149e1698f7a876f166425f8189076e213220cc41920ce020c02d8ed323c63b3c2935053817607f2825c0410101149e29391568ce719bc33987089da73b4c9999081033a44ea769ced3216206748254ed38326065c82d4419a23e016c211907300b6020c8cd90671da6108c8718323031e414c10990d90336477c30d841904a5414e0878323031e414a871c05b0106466c8338ed325ae063c211832304c201b404b90e30406085c8ee91e109fa1e9c75382df05da383481582cd05e645b2871c10f0646414e127841983e21062769ced3021e063c2119053042a095430d9333212f425c0c981a121f5425e825819b212d414e211905304264266840819321b1414e087818f04aa186c81cd0810342477a769c10f031e108c769821504aa0cb495f90fd042a082c0c9819b212a425c309903909fa4262769c3231da6106616684189da7108c08780c7031e42047698193034243648ef821307c6095481dc1f51d293d2e186874e95833dec7a5819115823ef27ffc53b06e538fe1968372885308541274419a05603048b643b7876e0efc0d5c447088a1c22061c7db0ef1020e04191b2810b4b3c1574083810a030c8cd805b20ce031c07b80fb01de06ac71f910b22363ffc04190531c1a) (ReplayFast.packedGroup 6 0x3cba8acc71925f24a028a8c2f105ea3e128a6c02b00361c34234514980e23faa870d0e100e23fac13293830c22071c0388dc91081450e013801b0e1e0562872c0711fc543869c1826521c2128c25680c700ee439430786191dee43fe0e393af0e9d439603b8073004e006c90290ef038e184c0ac914d074603dc0cb820721d245da870c265270643843089142a1c3031c03b90e121fe187430c90e4a1c3438403b8073004e006c07b914921e6071c1038159074643a48bc5149894e486c30c9143818e43fe0e38840a1d34cdc3d650e1818e127403b80730056009c00d818f21c211a40ac81550e1a4a6430e86190c2243940cb90f3094e43fa872d159094e4542870c07700e6439425391f121c2184c8a150e5a1d247dc8728613032e4512874c60f0c3643a40cb9148a77f4f648a5466781fa199a9c1d38327ba09929c1cf51140201c42dc8fe71ea228042dc93d311aa4efc132849d01c6034403b807500ce00ac00d84a727e611a438691a127be48644fa854d09d64b4c239903d0d961b3c01e88410e9e47240e09383063e45747239120a7e7128c8fd53d39ea22804132849d0b724f249e953db915a4e864039280890b481c258920884cb19fc0388d99093a038c068807500e64edc25384a309524f6c84f909d211a41bc82790a10c1e23542a684e509d6426c7f88501090a00f407789f50cca4e84851426384ca098c3be53f18e6a4fbe3be88aaa7db06642c088f8a7d701c47f353e99f021d3a9f3c1c127b14f9631e8658a7c71c0c37b85a4a76701d413c939380e20b52420c0270036056499781548f4f210445a4667863e019c99587a727261db496486670cc6048c09282ad0efa4ecc4558735122d4f8604c88a2a7bf128c25491fb24324874272848524294f7624e8f5127914f669e38f8121294e8636786cb20fa1d3c18f8e8727b24182743c0672742081c7434845900e0e62242c4350a02038c06f865f0c1615ec42284848cff01dc849467b8cfe1bdc33d53c781be03449e353db8056006c38684691bf94f660e68f80a7af3d442e941f783ee02f29c1c0df27054f562f184e903f14f4e03b9208a287065c8a153d18e261d4a9e7c57b0ba54f3605d84f4a797096c9c953c9838e17729e3c1cd04a9211642284d8a78b037c013922ca787038406f93c1881e100a9dfc0e301be01c43a186091b894ef64038392a77718b43265043a0861cea9dcc27f0ca54ede0388f529da7005c0038ed2a76b0f3c4cf508980e601c47b64f4980e23e0a7a3c0771e8e129c25690889e8f01dc0388f49093e3d1a9d9c16502c21dda85ac4a71fd5417e03b807109a520de1ba88369fab45fc50c4f6b80ee01c47f486651fa53d467b58fd51ea23f9607180df00ee01cc305905f0c1116d647e89db0b6a27227eac0e301be1ca43054f6b87ba3d447b580e101be0f3c20191ea9ed73d449d98fd507ba0f7c7b5807301be034412a90b5034623f27ead3b31ea23dac0cd93ac9ed701dc03980711fca3dac2c08fd4a76701cc7a880770b4e276a9d8c71b0d3249ba82fc55b0b493d469d6818f1ea2417c7c0807327624ecc0ce8193216d4ece9d68f5120be063c7c093af27624e8483053b1831e4ebc0388f53031e3e040388f8300e601c40c88f6ca75f009c00d83a102b1417e07180df0c121d0c385873f0e9d3e0606f80d104aa0fc41284f51a75a063c0388dc50e16009c00d873f27623e047a88155253205627c0c18f004e006c82f93af1f01417e03991069f03064c0cb905e9ea301cc0388f6b1ea23e029d8c18f01be03441ee82549ea306447a853af87b205629d6c3df11f94eae94593a988124e9e41788caa30b0fdc8c253a5900e0e529d1c33f05a94e86039939f832e0674827539da72e11a29cdce6b11dd4dd69ba88e0a733241447b847511f14e5e03b8075272b18f433e5393863e1372004c009055d4a261059288a7231c0c3838276a71f096c845c327055d213e292908b109d01460288103011d4e3628e8494a717035c06a86bea71310bc2748fc68bc31784916538780d6083c3d3538588961c2215ac32305693b3e26f8ecea2e7082c090819122e54e0e0f6815ca703074c26b85e8a6ff220c402424d849a1504313537d89ae1a229bdcafd028628ea9bcc76126ef14fc31453758286247a9b9c8ad10ea19329b8c7310e11460e3b2926290af115442b85790dc61b9c3288e610729215e42b885b10f2203c8c1536f88aa4db6317864ca6d7156c2f291b30b514da694e8396a4ab085492a53678c7a195a9b2c7310b3d455e8ab8394a6c71a5c8cdc62f23361a229b0c6950c661a229afc3f701760c5222ec45d08ca00e244cc84311314d76317864f22ff45fc43d535b8136027c14e8316a6b30a441894085810a02029abc0a1013a17a29aac32304b14d4e9158754a6970db436d5345811a172424684d0a5670a6432c50578b92168a821c8ad12a3201c79048e587ba2544472934512ae0f4c4aa83db11da3d0e1be87190b7a050c9504ea38c9e398643c880a93f7026c04e81fe928f0fc404d809d256524de3968e609253037406c80a1013a4cf430585e891cb4d2c47283f1263e108c12389290136027c49b902305ea469a49bc3d307e24c7c1238929013e4594176801d005e0a8c38683f11d6e4c7a494c2db13f523961ed83dd12a24ccc7a188e51251))) (q (ReplayFast.packedGroup 6 0x1cec45688550af215540b788db8be621bc3db47a380e643aa1d5c01304ca17b424e802b004e006c1d581c708d205641d187a30cb123663b080970132237446d873b115a221486e88d88f47071c37e867f10821cfc2ec43ab80263d5c3d18835276e4274275861b1fe20eac830483580e6413a3d1cdb704ca01cc3d18585209d1e8e7ab82651b6e127441a8012884b10943d14835a76e01c46cc8507229a038c068807500e6019c84e906f209e1394275854d041e426c7f88099007a03bc41a930f21461b3c83e831f000a3a1c0c793d920c120d6077809900ea41bc0708067005220d498b879926321f8c19182ed05ca41da7abcdb700e2129c7a9477b8ef614a26dbc0771b6e424a774c1e9049d37ae12d82ac9b6f01dc0388db9002609942f6849d0056009c00d81c708d221040ac873f0746176433f865890b70b6c91147a78d3219a23c2c7850e7519fe03b80730e061bdc2d4461f8d324bf21d5c197075512ce3d384b28b6b216c40783988afb1c5c39c43ab81ee37aa009cef700e615f400984a9220a1274132861f0afa031c2da8013094612a41d58ee90bda0ed484f91c90cfe36dc924819722b90eae03a91a0802701dc03a919700ee01cc87a861f00ee4704132861f0afa16d406385ed00ee004c0cd819721223bd48a7867f2491004e18f857d01f20994107861f0b6a17b41da8013074e0eac1d48f570afe23e41ef83d713c23c0c4bd4f57818e01dc8488ef523ae19fc3a780e101be1d942014db78a0e019c107858511a6001607c831f04b21fec3c5800500f916d62f683b50b6a01d403980671ed63d5c8e491a1220a139427580f9063e083c90a8db720793dae2f683b50b6a01dc03a807300ce46fc87891931e6a03e4107831f09ca13ac90090311b6f4c2c01e8797014d16d624e85b513b616cc1ef8a008afb09942f683b51b6e4fac2be807700e601c47b54db780e23f9c13285ed276e19fc1da849d00e236dc8a68f951b921d3c924875d21c13e5603b80711fad3ca607092db1dc119fe3a58f270c49187e038861f1ea6187c33f84a9213d187e132861f1dee3ca43a585ed076a127407180d100ee01d403982cd1e4e18942a686cf0cf63e5425491a1220a487c2c2866513bd3e5603b8f3509ca01dc03a8073241e45ec8cb90f522a6480c285832727c13ca63a585ed076a127407180d100ee01cc0388f270c4a15343678f291fa63dae7b1857f13b53ca603a80770cf617b41da807300e215f47b48fa11ed616144ef457d8afa276a30fc61f1ded36d603888a91e51187e6da84250e9239e424e80e301c203440398fef0a9a0b341b9875d0c3e0bb47e891791eae12a4275915d220a461c7ca903ca2f309942f683b500e23f9c870c26500e601c42be89e11f063db470c93ed115a0f5c1e6880712f64a044cd4fd180ee01c47eb80771e6a13ac03b807322a645ec87a90331f2b03dc0cb804124ce1eb279ad1f3095e48226dac49d00ee3cd48a68db51eae3bd42578ee69eaf128c25491fa9e6b39e43a748a9895222a277bc07700e23bdc43f8f351eae3f4279ac4a91fc53bde9f58f571153129c90c426584ca4e0c87088a91dee3e5424e84a309523ba479a80c70e9e3c9c8bc51f1804e006c1f983f702a545e603982cd230e457488291778082454607b8197040e0d228a4c26109b93e56132938321c222a477b84a91f2a3c9c07080df00ea01cc8ae91a1220a472444883a7278247b2809c27f0732194e73086529f2b127425184a91dd23cd47ca4ee9a29a3ba27cac0c70e9d3bde87088a900ee3bdc2424f1386463c4a77bc8a9270609948708ef70c2e3cd4063807722a63bec7ca874f2786476a7cac07300ee43d4103819701ee3bec03a9197018e0384068802700360e9c44891c1079a3e543a783a1083a054c1fb83729f2b01dc03990f500ea465c367920f064e004a7c5ca25068e26ea77bcf35018e01dc77b86251e4e1d3a79ac0771e6a3d5c30a920c9eaf01dc2424f35894e12a490e8615243122a6870807700e222a47eb80711e533f9c03884a51fc522fe45f8e189e4f0704013801b074207cc0a94dbf8cca24123fec7d70ff922a6870807111523f9a054c31f04b60bd405441f781a2006c0fb40a981520294239879b17da0aba454c8a91b6f01dc0388fd7094301c42508fcc9b6b01dc0388dbf1b6e12846da48a9a706099487091490c2e185479a849d004e006c27284eb229a491c1d088a91e520b347ab884102b607b4038930701c2037c0c783cd07f63e2c7938fbe9e5309949c190e122921394275849d229a22a479a9247074214fc07080d1004e006c7948f5706e60fdc0a980e101be0f341fd8f749f1701dc0388fba9eeb01c47e04f5780e23ee2794c07500e24e8a793c07500e601c47b68fa51f063f7c7b98581063e081c04c8501261922a630b8f351e4e3ca44544f3581c6037c03b80730dfe1bd43a185a50c193ca61d180270036491c1f883db02a53c9e03888d1248e10747dc48d180e239e46d748a9880e0cfc45483ef063122a68a88071260e038403b807300ce00a417288d11e4e3ca44548f8b1eae3e447ba8f8d040e3cd428092de9153011c4544f358332081c1194f2980ea01c418f831d1f293c9e038930700ee01d403980671e6a3ca479b8f272026081c28092b8a2a30384038802905da0b948a88f2b05de) (q (ReplayFast.packedGroup 6 0x3f1e03a80711f720c7c7d24fbd893a14043fd857b1f6b16149eb4fa181c2037c9348ee09f2b3bdc04c807109ce3f7a77bc0931d7701c479e47e58f5e1f949954e7981923a1a6dac119279e1fea46bc7cf0f964c0412c87e588e205ba30cc0c909420eac0028e8700e2371c30c86cf1fda01d403b867b00e2046403a8067059a3e947e68f930cca10bc026825b11ae1f949c74619893a038c068854d0c1e18642e28e7901c2034403884250e9e0dcc1fb893105b316147f540c9894207341d584a31b6a0b6406484eb2295032616c84a1039a01d489882d90756001401f84a102323aec0e6818f00ce402407780c9059a44a275dc2d91b6a12840e683ab000a3aec07780f920013aee24e81cd031e046407180d122723aec3c58da51c8e3bdc7ca90070d82183c2a64ef79d761e343cc803f1dee02927cacebb063e1e4c401835120123bde176802905e24504171913485b336d41d584a3000a063c2508ef701ee00fc910849d0232391c16c8f51279d3bde10380f7007e063c08c860f1f2a38dc77b8e47207d3d1e10381191e2a3d1a7cac0f709d648847a3ce4723f93bde07b92209b6b0eac0028db5094136de10380f702323aec18f878b111a369497482d908ea11c47de40c98126096c06487ad08da4902064c25b012603bc3d6878b1b4a4ba498e816f08de03241574db5839a129c6db915a89430eac6da83ab000a128477b84a91b6e457277bc0051dee185c1d584a1032604647a3820f0a0e16147b0c8db1c8d3d1e1d584a924393bde1d58ef714023d1c7a84ef787563d1c0388005027601cc250819311fa0744113849d01c6034477b84a927e6153425380c700ee01d4015801b27be27d4969871508d21b2c39a9097116e107c417840b13653d1e2f68585076a276a250c3ab1b6a00149f58195075616042508f471ec2185c12083b512613d864ed807700e6169c2f68f510b7228027a3c07700e623e42d3861711f912860ca8581027601dc039807103a223e42d388fd0bea128427593c5027607e44704f35879a267a153c04501260464103804901e21e6c3cb93010ee20964153816c9d13161447c4e47841e16140b748e9a5e21cea1d5c3ab1f2a001403b88e923823a240028f951c8e01dc7b04e479c8e064c03b80752066465c75d878d0f324962744c49d1e6a45340028f95075601dc0388db91ed63d1a3b7c2f504b60c7c744876f080e1e6c3ec8bed260a0ab41c783a707c13e3e06f80d10036093c128918301793d1e0e688e91c8e064c4668f47082a4f1c309819300ee01d40339197240e4704906831f01f63aec10790029e8f01dc8ed4f3587563e5403b80711b7212747a38f351ed63d9a7b9c34708193dae07180d1039a186c9ec854c91d33d1c4744f67a3e612b490348e9884601dc0388db9093a038406f80d111d212147b98f6b1ece093a7b5c3f71ed53dce07180d124923fbc2a64f6b80ee121421180711b72038406f80d106e63fbc29f8f811ecf0f341fd91da91d33d9c211807700e236e407080df01a200a40e693c7049e18743a783f705ca0b3403b807321ea45ec8d7903303260bcc4744f67884601dc0388db91e8e3d5c7b0c48509d63cd27abc0df01a207349e3903b049d3d360fa874e9e8f01dc77d43ab875601dc8a94f27833a00fc1038bce9b6f081c07b803f1b6d07be06f802703de077a1d5c3ab040e391e039807721e9365e93880488ccf01d49c943ab9f2a00140ce80f7007e0eac93087ce87573e54002819d04cb03dc11741f7812e09843b641ed808a012607880a680271cc41e0400584ca004c1d580050cce3c9c7ca80711f9a12744ec85071b2e038c068854d00ea01c4033802700363d4c0e393e71f063e947a386cf0d963ee418f874f074207dc0a98f3d03da024c0248e471ee53d1e03b807500e219ec7f6866513e93c9e1d580051d0f01dc0388fd71b7f3f3424f8fe28ccf00141d5801300ee01c43338fd700e23f340388dbf0c363e0a6dfc49f21c9199e002807700e2199c7eb4d998c321d3a0fbd1f103ed236603b80750e5a19f2333c26513b2004c1d580051b7e365c3a786190cce01cc0388f61093e3d9a333c265075600140098d9713b236646df874f0c323a1c01381c7003605641d181550ec21d9439f8507041216ac07080d100e213d446c84ed279a0dcc75b8fc727123e3c7da825b009e199a75bc49f1f993a1e0388f471e9927662f6807700e601c437f86f50e8636742d4858513b1365e038802700361c3c6cb81c702b139760ac8f529b7f01c47a981c7275d3666002884180ea01c47d240059b32010c002801304ca36fc420861b0c32397410480f700ee01cc6db90f49cbb031c03b90591cba43fa420c49d000a004c03b9093018e071c9e4873f108136fe6cc84ad000a01dc9034db7832e0d226ccc3ab000a01dc8f9455591661cea002c4a709460eac8fc84a307561e8c00984a30756155430d8005032e452a2aac005031e129c25180c70756004c24e8073211a15540cb90ea8aab450c06f80d10aaa45147938eb704a915568a180e301a24efc2a6400580260eac2518005038e4232002c2650756128c25387a30b0a083c283855523f2233403b807500ce463c00291bd0d9e19ec6df91fe8aab0eac25184a701c6034424e82650026141c3d185850aaa15348fc455591f2083c2d585c3122e) (ReplayFast.packedGroup 6 0xeac00280c700e6129c880874d00e601c46ce849d1ed61e8c85b807309d600fc07b819d1b2e3ff2053c049000a029c0f680c6846701cc8a68e1a83db183c30d807303da07bc104910683df01cc85b41ed8c3601cc85b819d01ee00fc1a440c780e601c40248f6c814f012484483ab0092013603984a7220101261d5804d0946129c05391f9009a031c02484a1093a07b47b5861b0e1617720f6c049000a01340c988cd0756128c05384a10232127407180d100ea019c0f781ed0a9a15ec2ee8f512296463c107850701ee36dc3fd91bd064e1b3c8ff41ef800a01340c983ab0946029c250860f229603dc7a3404d814e0124250800507561274038804d032211b40f782330a42186c6d0840e854f1bc437585a88467029c74341ef893a1774236849d00e21c2c6df8521081d0136053804909420eac24e804d03da17747a881ef0bda19fa0f7c0710cae240422a8fcc83db0a9c2ed404d814e012425083ab00e2013448b85c31b7e23e430782d8809b0124250849d0e66176402480a7000a04641d5804d093e13ec2bd807111f617d47e5820f1ec1013625085ab0092029c39d88b3107e22b440388ab000a233408c83ab00ea01c403384b7085e01342b7845512021c3438981ef1b523e7c6cc860f03d907be91582630eea497c723875683db19fc119865a814f029c24e84a1000a07b40f7819308dd11c62f384e288df11b48a6840e88db01c47948da2881f01c47f18f6b1f050a9e7448f5083df12840f7873d093a01241d5802b003611a49cb93990b8623f20f7c049119a07b4053849d089e12842d5800502320eac015801b122e11a42ec85dd03de1ce445988ab107e0a9c9cb890508de11cc25b803f081e083c45f440f80e237242bd914d00ce05bc3d787b710de1db42078f6b0c1e17cc8af440f80ee01d4039919f22b6098c309854f0b510a9e02489170056006c24e846903de12842d5914d0bba1ce4456880703da029c37a86f70cb208cc6cc874f0c3a456a119c279073e4e6a0f6c0050322012425083ab093a00ac00d88fd03da1cf42e1939d273107b600281910092127410384a102320eac015801b122e11a42ec857b02de1edc43781ef03da141c2f941ef8e221c549cb890483db012425080050322245c2d580f58e7222ac9158756818b1e243a940a7800a029c0c88049119a03fc10383ab094e01d403880c51e7a3e942748fdf03da3ee407a804b059a3e4a0f6c191063e11b207ac3ab086a01c425380751f4a00140c8820701fe012446681191f720b347c9931d1dfd03160228e36814f0eac253849d009212840538f491f020314794914d0e9d029e05383ab094e12748a68049094201c407a8f291e7a3e3c1238f5681eb129c7a440c98fbe0aba053c3ab009212840538004818b109c9e340a7808a12748a684a70056038c05182330fc2031407a809309f6038406f80d100ea01c403380291e923e9430e86130e9e42d420f820f049e0fdc05382e50f2e4d547d640c5893a177439f93e91e91012600283ab094203240f680c5009207bc05182338a4213c20f7c0c900ea01c47d284a1019207347a4849d018a12841538005075603240f680490a4213c42e885c509f63e848a6818f0b56046403882330b0a103c2368099012a3f747b8861103de1d3a236c0ff040e046403388d7045d103e1d58005023212842d5818f0192031402484fb054e17142e882330b0e03fc10381cd063e0c9c191840f0fa608ba207c3ab01fe13ec00288510a52103c09d86c7112e1fd417b894d230a25aa207d2bd0e6908ce07f820711a62784119816e854f0eac00284a10192031402484fb039a063c2d58119054e15ec2e58f49040e03fc0b788d5140208ce98087fb0f9e0c7c11987810e750a9e1d584a1093a3ed44ed4049881e07340c7804500ea01c40248f77040e03c471b404980e2019c7c180450126046410380f1054e0122207d0e500e213ac79e41ed8942031427280c9039a063c0028119075601d4038806709d23bdc20784711f3e3df410380f103da0a9e3cd879926021f940b780cb08da0a9a238c005008a032425081cd031e03d47a482071c6d103e0648eba818b032425081cd031e001408c83ab00ea01c403386191cf23e542078f49040e369c27380c51f323ec4799831f01fa07b43cc87e4818b12742738207023201c4033842f009a11c42f68f511b6a032c06287e50f32012479e4db589ce081c03a80711b863cb4798831f01fa36d26e1c07500e2019c1538fa488e30134217807500e2019c6e1858508e23cec1538fa29b87081c08c807500e205bc3d7879900923cb47988f3b063e141c6d64da7831e07347ca8f490232183c6d3842f009a081c03884e71b8603142838e371e75370e03a807100ce370c7cb82a71e61370e103811900ea01c407e8e371e5a3f1c79d4da7840e01d40388f991f623f2c18f80fd0b0a141c3fd440f81923dd41d584a1019239e47ca8619039a063c002811901c201d403880670052103c7bd8f9d1f8a3ecc103842f009a03f418f87e50f321db40fb825b1f523e3417282ed060a029479b440f81c2037c6d3840f223936b610380fd0ff5369e1d58fa10942032473c8f950c3207340c780050a02046403a80711f7a183c6cc8dc31b42369c6d68fc7841e161407e831f0ff53ef60388f49040e3f1c7de80fd1f71))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec0ff810504a9402e80584f2a77b0ca417253b78e264a829cec69727a14e6e121842aa7331cbc15f863d0cf14e5e9d48754a6d34da439c5393a57a38629c7c6990d894e2633e8679270b147424953838d2e1a2436e8754a6e7374c267535b84fe4d563899330a697201c42f5337868e09fc41b53319c3248d445686e527794ca613f92cd27721b848bf5321830a16a2987c6930da94c3639786450e114c2e02c810701794c1e44388710cd14bee9198734851b19041468658a5e31cb438451afa35e4b0a96fc2b90c8a09da96dcea307314b2e28c86d6a57303f49e552b58d4242d496292fca5531d8c9a5529d8f021cda94cc693067e1b62938cfc70b3d49a6965936ca29b0cfc8a64dc39b8642d292cd0b5258a4962933c1431e6d49860318468a4b31a8438d8752a4430dd49f8521b8a764f32906c5ab09a5481637586ef0ced480e8cf9024a40316ec42b51ff88ea16cc8ff873890fb21f445551ff9166220433451fd84fe18b438a9234a3ef0dd4391877ca3e30dbc36d51c18c661a8474350b18cba196423390b0a37f1d8c97a51af9cc20e628cfd3290db5465e9d48fb2a3274cc436d45cb8b961ca493d518f8e524a4a8bdc55b26c945e6072824ea2bf18bc1ba871f223a202c40288790efa15ac961515b84fe403680692269de30dd47788738881f0db4207514f8a7e189a8a6c2270819452e29f8620a28b14fc3694e2b86de38aa8a1c53b0da544e62e69292a26b1c5439b51318d261b62894c27f223b0dd41c9510788924e1287fc75b0da5439633d82c50dad438613c93e49a6b16bc69a50dd84fe0e6285ac6330d421a2284dc7d9050542461138efea1171464075507786d21b6a837c50b1de541661b28310a07f0cfc188503d857e19f2225c44b0c8d40ee1b286daa0671cb433b50318d424bf2812c5190d7d3c2678488caa03f00144e4500d86ea3bc2286c50d0a993a0e1f78e829e6f3cdc39c500b89c6143427a4ff9903e1c4c7fc500987de3aea803c88710864db2054c0f30151400e00289d4935b00144d65001800a27427f7c033006a0bac07484e29f2703940738f929fdb086c2004feb83a640d27efc035004605627eec375072d3f4e23093cc8a7b14f40754fd1844e102a7e5c70b0eba1d3a7e3c7030ced3f162ae80389f7b4c8439c4fb98ec218827dac3650631220e44188949f671c7c3aa4fb1846a03aa7d6c13b03a607fa7d4c44b09c53e963b28f609f431cb42cf404d8c661c540264f9da50622f27ccce1924fa22f27cbcf21253a38627cac44b087a195a7c9c2eb006e138a3d1c7150f464d827c7cf471f1b38d44624f818b72344a7bec5b91a293dee38186f70b3d3dd694287549ee311849b34f6b8d324ac27b3c5190d753d8629c86209eaf22147a4c8970d893d1e38d86990ea53cf61b883989a471a5c3508d229e771a5c3508d7691d323a42064f37908a22b2799c55f0e113cb62d4859f02f21772794c55f0302446a78ac14314613bfe3b086269def1bac3a74ed7805203841754ebb8e1627da757c0e504a93a2681a92831cd53a1e23a86688d2318cc35086909d070d8418c456f8ade349a73cc5390b9a1882724c6972561391e9ed92269c83437434b8e3d9112231c3aa429f88ce0a7c32d4e3788c2133a71ac8af1c3138ce10880ea9c370da42074a39828628e26e2c00512f1370e80f92a69b7f0a5432e4dbd88aa4b326dcc713246936de22a92c29b6b0a5432c4da9800a24ba6d3c08d03a1368e25f867a9b430d8c18c4d9f8d2e20626cece5f1b2f4c443aa4a0791124d824ecc6a118a1240634c881891f70cd435d484f81f6213a468c71f25511f3607887cc876f06f41db43ab81ee0eaa3d3c71b0f4d22a6812900a8bc31c5c2f045878a42161a0fbc06d03ed22761208a0689071424241432d865a4bea3d5c19d0f551f8e19c92b487c7043c1f1476b80d62272306c0ef0fc5089604a8743013239049358e3d012e38d49918e33044a392437e86f5115105ce01480e105d6009c06f92ab1d0601cc0388d9d1b3e048403b8db900561d0c07184e31b7a140446880751b520c7c4ec8dc50c1a15ec1058ee125b61dac0b984048a53087429448d787e64d6a469c2d30dad233604a80972069230628f833501d522a63328681128121fe28d85931e951fee13f82f88fcb17b445f47e1a05626223e9c01f006a11a23d1d01f0e711e6e382867c8f131b2495d873a8d6f03e400446b58a320cd435c40099da6002230cc51f0446182215ac261056917862d785510b19176e51985b91485161e2538f668adf1a6434b8d20890b12147f1887f1fcd1216454848480fb00f403e4529826e1782250c053201911ce10e815c88df191401c40c58e260312236c43b1099103e3b186d884df09bc76b407d81de499c03e43ab8416065c78a88c0869304bc75742d987ee4452128c6b501d21ada119c05d017907b61289183049d031e38a862d26e61cda053c5af13b501369f7873680931994845400580e60eac0248005211212a4882400580920eac0029089093a128c119807300e236740268f6b216d00160f680a700e601241d580050276127411380c70946129c11982d90402440403980711b3a038c068807700ea15343a786cb2196442433d8665127d0b662518073009a13ac87541ed80920eac039807103da128c7b641ed8092) (ReplayFast.packedGroup 6 0x4dfc345552585de1022a91c5c50bea1892a90c2ef1179547e34985ed0eb13cce3968f32aa3b027401c55098e9608028d1c14d00c9458694888b7105e102c5d248a99152468c80e82f522c1447e05095089e5b1c0c37b8641223e16a49998f2ca6e31d2c36a4f959f2a138c965c533259546963a19370a2c7458c8d2902705e645a28b1d16305de0bd48105163a01e0bc48b15371a9aa4dc2a8dd33b0bd25466288860aaa2f028432e90b109ca076c85481fcaa2b19eca508ec6aa2707348f654bb83b652eaa88c32905cd4dc62ad9370a7b352849ec511fa23e4d92a87c2db07c9086610c8186875744fc7df90db0756444aa86c26905d1542e10c812f030923dea8288f6a4cf30d49338ab49b9f07f41008dcf1dc1542621e8038aa0b541482e8f4f032e4132a83c11902dd5416a818f69033a42caa81c19103263dfaa71d4e317110ffe1ff85a4901320241c94fe59fca0ed29eed3dd0bd5540619d86bea9ff146c24a54fda2ba3f9c8e4910511224682a7dc1d703f6084c09c510f8e3e443a9e2c5ab0b4e4f5a796c6f70e063cb49e254f9844618240748400a9ef138427653c584da4f1401c538da21a4e3436b54f5824236b2756d11d1d5a443aa79c1d90bcd53c616d94c2a9df4a448b38c1ca9db1cbca6a8708a9d70cac33c54e983ce0742a73c43b29b553968dc916f05de46a2a71c2db18ad53863988f32a9bf1964382863f0c820e94a6ec14b0071534ea69851f043a076c30454db870a0e1c01c54d587125352a6cc5fd1dfd535ea5593eaa9ab0e2c01c54d38a3e3a6c07286bea98b53149df54b983b617aaa58d4b9296153460eb8149046a07e230cc7310abe0e2c38446038bda4f42009c6190c12180c1108012a99f02ec278511f8bba447c2e954cd99c616e465b54cb902a2312095c12b025a1c22a64d4c703f951be389946ea98f035c07382549f63085c305423d847a3ec2a62c21703f5530e7ce8e6aa98309540fc54bfa2ce3862a5ec0af03f952ee2b185e6a7a33e349e854b98b5e16f45434aa78b5e16f4553526f8d2e49ba449c8930cf92b061208ac0a96f089c31452db84fe4b6aa5ac51b09a552ce2d785bd155d527ea4f85bb0b6234126a8cad90b623542a58cccf0b622a523b9c77309e152be38994ac958314e456054ad8ae249a2a55c5b90b7a292aa54c5b90b7a2a82a3fc02d28fd529e2d785bd149952962dc85af1a01528e2dc85af19f152863968678a93f2a942d68ab2a93b2f2c2d88a5aa937194c1c9549982d22e7223bc5a508ee167a998c27f2661525e002895aa92b0b5ca49c4d70d1d524606a80d30805523e5f5827f18a5523621d8496a91718bc34454898a8a134aa43c2d103a1521624685c109a14b162e092c4a57b1a5c95e9290a907113c06354818b9e4442993c5c1264d51fe00e815913f53a1e34a8e86a8fb2fc413f8c589e9321d47a4547b889e132aa3cc71f28e551de2e69110a2731cac89c54758a7202342e784d4a8e71a5ca38c347272d51be38e871f190d1dce28b8772a8db17b4963546ba74e1d52a34cf091f65519e39394658eba173493d54638eba173499350918bda4242a30cdcd1431517e120945d8a7238eaa2dc53909a514c62a0853101d551662d4848d0bb9515e27481fea8ab1cb4384846f8c8611baa01c6452805514e38e816925164a36946858a81eb1c4c07a45558aaa193a954c53b255145fe8bf92c2a8a30a2c14b8038a89f100c19d83370cf551361ba944b8e3e21da962c48d099520c634b9407258a1a2a3cbc8310f2d155643c8554a8930a5c1d25007a00e50ca910c719244148ce39a923326992aa62de85af15514e6e26b8fd8a6a74e6c0754895a6a62252a23c697232d4d2e1ca934b0b155116066886b0be548060a19200a7530d1c9d45443816e0802a20c37502860e52a1fc27f284d50f60e981fa908f1dc4282884709b1087e02f821ea87750cc9628758a8731ca42e39292a86f4a2c942911ca86b1c7438f8bf69c7b38f4a19c62f0d1550c61ba935d84fe4d72a17c347244a50b64168408a38b47141ca542b835e06d40fd5429804200cc0ac51078a32441c271453d8a5e14f2a13c3751fa9509636d82cf099d508e2d185a50a361822a10c1fb03fa01640ac5417a82e33ec2d88a9a905b1e0c416541f82660622956c4d72559507614c865aa8371a5c9c9541989ae113c27654178b5a16ec55442a182a20a841d2541580ba07faa09c5ed0b51504622e8656a81f1a5c7d9540d8e3633faa05c3470d8d50260a18398a80f1a5c38f8752a71f1a5c1a39392a54f4e3c95d92a6a80318f4a0053fd8e5a4ff2a02c48d09a5500e15c867ca803123481953ff8e5e4ff6246867ca7f71f1c3ba53f982862a929fbc05705a948de386863d246d4fd614d865ca7e7117c32d53eba7d62b129f8c5b90b7a2a6a95fd2bf0e6d4fbe2308656a7db18cc350868aa7d716ec68b47858f0a15e29f4c3750e320eba9f3cc470b7230729f0c5b918e1482e68b8d7d1a7a35e423a86a124154f7e28884df09d94f7628b860aa67f026c05080cf01ba4cfa9edc00511ed4f5e9eb85af0b7233ea9ecc4930cf54f5e68b85ad1a794f4e3208656a79f18cc34a868aa7931c6438b8bf6a78f19f433b82bd0d754f1606f86090cfd4f0e34b80c4a63f033c06c8255263d4f0638c871718b93e2e7c5896aa77f)) (q (ReplayFast.packedGroup 6 0x373c146845f007205d42ec80b10bf6147479483e082eb1d8436d836f026e467c36982410292171477f92570a3e075c0ba93f50d7e4f9431e82c5271104de3b086210c5208e492b40b1a07253640754089813602842794055811204246e785dd00aa009c038807301a2037c0ac8255200600149f888f680ab02240848dcf051a01549b3865d0cae1c0c38286f70c7e02c409b823d04da00e4a5d93df0c1608841f09295077909b604e80a10bd508f62ee933d27c623a401c413780aa4d9c32e80890212373c09b827927ae356c3899266826f0a3432b863f2016026c01c80b10bba05fc1f040b1a36644342764055811217740848dcf051a117c05880550e0618f432a83e1026e52ec0ed94ff0bd613a426f817f0c16039410b86bf2a2d05fe0c093e2826f0f8417486f70e0a1c0c05885dd026e4f5c24b823d04da0aec093817f066213ac2a194c086631774278805106610aee2ee81390576105c1dc808f05aa0cfc1ae840101ce1afc9eb8d5b0e261ce43c094ee8663121468342bba7ae0e9c2ee83c105920b2c15d84eb22c62f3215dd3d709e207c41d5426d89d23ea493a94c8847b1bdc382802d03ae04bc094823d04da0f0420b8fed011e0d7416a426d85960aec19884f1090a079ca828a9a847b13a47d49275298e080209bc3e103021694a7f85a280ab022402a828d1b9e042422f80b10ac6076c2f584df09ca52ec38681370c0e1acc0ed94bb0e8600b43968601025609b209bc659005a1c341f091a50c16039435f82cd0dad015632c8279011208f41468dcf0212022422f80b10bba1c3402a86070e5a23a42af802d0b4653e4770870929aa0f8202ac28d026e373c084808908be02c438680550266049c09883e102fe4efc3a383bf0e11015622f83ff051a04dc32c8dcf02120224058802d07c2535402a86f90aca0ef4166871101ca0cec9b893be8e23100407382150d7e4dc40fd43bd858e0f0202ac6590bba1c34388841700aa37041de47118cb21c3477087090e2209e49338d5a87ff0a346e781090112117c05885dd07fe23a60c083e087ff157c016870d07c2535439883ff29c109b69df80eb0e9647c209bc65904f2022409b823da7ce4faca6b94f1295104de1468dcf0212022422f80b1025204dc09a812f03ae00b411e85dd04da181ea9f83e084db0a3417486590e1a0f84303826d1fda398c1dec3bd0e1109b6166826c8c0f4e2c02a82552a0a2ad2136c6d71e5a0cc211ec137025e075c2ee94230e620f82058c0392a6e027404d80cf01b25302044d01f1b9e0a3404486570e061bf4382863f0162278c01c826d013a028406c8e9b26ad02c604486570c7e1c14381828d0212373c805809b016200e40a48607047a04e40bb817507fa195c31f900b0136197414682e91ab61c4c94888ab245623a4276853301d60d7479686930ea93cb6163833c91d34f1432e423d8292195c31f900b0cba373c0eb812f03ce08f42e99486847b18fc37b870326ce23a42768533221a182479640899b9e0a3422f80890e061c1411e89e3223e00e404e85ea93c70524a5d81db027217ac0bc817509be182a11ec9e30112195422f90b10c0e08f2474d26b24b616a2303c1490dee1c1438185ab27ae05e4a1181d7027108f6044865508be42c40a4863d051a0ba40848dcf047a13ac29985430c0e5344075860906ba3cb42e9916328ae2f7c8b08693044e542436a423d8112195422f90b102921c14381823d027250aca7490a8847b022432a845f216218f437b87050dfa1c0c08481d3025e23a427881e7079a052411e85d303a2234c34992b11ab508f611e833f0dae4e34a6985a8847b3e546718bdf047a10227cac7130e7222b445b881d105e102472f8c5e91d304bc0a4845f02121c342748f9524d6496c93a9107067e16a410085d3044e5504474920aaa83174c65b82d309090226044809d0136028406c84f12a36278aa89c4910d6240ca359c35d0d661b5aa77d2d319a908f6414881d07d20b6c6be40899b9e0a3422f80390cb208f43a594ef0ac6076c2f584e909ca137c8cf8088a9df1d2c16686d529d31a4ca2bc8191ab549d627284e30a3242a211ecdcf051a117c01c8149047a158c0ed94570bd508f66e7828d08be00e432c82e902121c3493a85d327ae4f141e6814907fa3b843a7823d03fe13ac13c82cd05a21b5c9c2848529de356a9fac6f90df604e211ec149025e0b3416382d129d208f29e2c2cd1f2949d66e7828d08be00e432c81090e1a49d41e6803905d20ff4770874f029209e416682c7047a13ac36b8693278a05e42af814903ce08d40e681390df6508a9e2c14903f6074c40c8e4d188d08f627882010a661b2c19e823ca4eb05e40a4845f021213a47ca926b24b65344100835d278a1004a894dcf88ce4fd2044c0a1223e5344075823d06de0222084c70d07e21d8c1b6911924ea1d3c36d865709d6373c0848ee0aa7f1cbc15f9388aa7b0b241e054098bda18929f0c2230801045640394088113022408a4641a7c23272147c641051e1962a9dc6b305d53abe06a8eaea45b08449165539840207f40948e42aa6f01840ac43318a660cc2a9ad38b0db154ce18b831906b60baaa98c5ad199d54761fa820103fa052ca8e4f759eea39aaa97c2db07d154b62fa952903d21892a95c5af0b7232caa94c5f513c9549e2f68756a6ff) (q (ReplayFast.packedGroup 6 0x5596538827f1599558e0a18b04958716f456155618dd61bc403980770b4930ce3a48c32a22f075c3694c338a8a3ae488b9110956730cc0a18ab2aabf16f4555555d82862b62aadcad30286314a2a3c7490a8e092431455598e5e0f02aabc37705b60faa95fc6330d2a4afaaaad22308120b5c81f5553867e23da2efc5931d8d112622485df09c55546095803888e717ac23985e4aa9f03e43d6554d853a4f920ebc51f03ad2e0e5d482db19d90de61bc83948ffb2e0c16d8c4e869b03e418e825d00820bbc1a687fd0505552e03480f9063a0332aa4c7430e9d4a3638e928d0ead551e9b785b925f5551634b868aaa871f7c3cc8e90aa8304a409685e6aa2f14fc27642bb813e0cd415d55099a9616c456954ff89c21132a7cc72d28064acc01c40ef81de0202a77c33505d553a62878498a9c3206c91154d9902a21841d886e70b19535e31081110c49534e2c086c8a9a3284c4b7827f132d532619d86ba90031f4440054c1a982068c0cb90d6a9833d740cc8fb6a93b04840b7549987e207f25e7c407179d428685085852125521e25c846c890310d42808480a8af04cc0c6544f89ae1792a15c21d03bd508e110818a81930c8c06453f594b652645e54441806e00d41c68440a7bf015c72a808f098e18a29e2c3f71f954ed63ae8628a75b4efc10981fa843304bc10c538d80a6056241cc18b0312034c00f808e8a2b14542218e9e802320e42408011002e13728d2c40723490ece035806d076503260fb80c8a6d34c043b885572a0d4d5e0d79331824e0622977c14327494b1e03182a2a57717b49d552b38c86123c33e52958e2a1a843a9427584ea1d5a944c743130549de38386fb0b4529462de8a50a4eb529ca4e48678be607549738866a4831a5c7a4934c9133226432651c59102231a259c4b30e69469659083dd24822d5c5908b5f234a22b44038819238a47649338b5ca38b09e414c91c4a4cf1a5c5ad524196422d7c389926716424694456881d100e0fbc1b0927506220b5c45e9240a4eb09e414891c4a4cf2b9c998924187a62bea905c80f1cd547661b6876327ca1b6c36a865d0a261afc9c5833905aa0f6c02b84c5011d47167358afaa34b0f7470c8b5ea327173c87c48f78c5e21e444488f70c9d458e1f783690ec610aa7abcf570d114586031911e9d5b1c7c75646b7863e1ada883c71f24ee4a2a874ce2f0a1e167a812c21103bd1dd6218804f0ee90d560348354a03f140421a847e9de3046c10281d493eb27d44144a018e3228047784fed85460b527f2c0f901013e5634988ba9f07074c4f84f35a50a3c82794cf092515280613c82d493fb0aac33545098e660f82024c50904b601224fac81d13e30ddc1f349db8aa216224e4c665018926ce29188130765267e2278521099925fe25191f88b8f11ec23e8776886f074c72f40a78b8e280405389fd086e24044fa48b9a456187a33fc3f50749029e33f899f078619fc4cf88b912fe16ac2e38a01086e27d438a80a713b6407c2e4873911fa22b40a189509173029c4ed87311fc919fe03b8071000a272433f80051392171c500843713ea1c5405389db00ea01c42d585c911fa27c416a8279117226cc1e9897f02860dd49b448b984f20e9c21b89f50b8e2804203922707c222e445649f18b56171c500833f06da26cc3c09226917321d414c8a1913e119fe29d84d2886f029c4ed85c7140201dc03988d90cfe4f8c2f685ab1171029e05384371e6a25fa4fcc6c70b034aec39b4437886e267c05385c714021c5c1e688fd078e16dc4d9873906ee22dc950882f0322102a21bc07513f227d403b867b0d260e9c053857b0b8e280407180df0c164ac42bf858123b210dca2749f98b8e2804794899f1f0625fc1ba8551009a27e27c1c0a71e6b3ca44cf816907ae23f2794c5c714020f3447e9229115a201c1e383c312fe034406f8255014e01c47908dc1832606447c148d586ee1df221bc0a707b60f1c47e8169133d029e05385ab1b82171c50087170e6a22ac42e8f290aa2178479a9089000a171c50085ab0e6a22ac46a807300ce0f5c0e681c704c625fc85b904f244203dc01f813f086e2ad2796c041109d3ca62e380a70af6175a731c4fb109d029e2e38a010af6029c03991049b8337042e38a010e2e15ec1e683d7133e25fc1ba83b30f0e22dc05387389b8301cc03a85c7140215ec47e85b70bae432255ad2410101171e9da8ab51ea217b400289c90b8e276c0b493ac8b8f171c1da4ab5a75a2ad41ec897e956b0e3c4bf818f004e006c0ac81431069278e1be83ae91ef50cc13c82d7062123a63b183690da922ee03b80750cf522e603b80750cf61a4c06248b184e60baa1dfc191077d227605d84f285430fd4150476f8eca4b1a388c75d1139181e077876e815301bc0544565840a4a2216ec2dd1171150e04a88b087ff03dc87440498cca22ec02443bf840e541a1b3c36706b203aa1d5c053011d0cc61f9874e85770444705423da0b61cda0ebc32f25dd05d68e2840a826f464c36941098c7a4aca058c0e501ce1aea02ac70d00aa0fd414c865907a60f5c37e8705222a0a8498f901f29bd015602a83f701760a547da405580aa1d8429f81090db61b4c19f8693026e02c44d690030e264e5a09bc7610a7e467c3699367204a13b2058c0550a7e4d3c3b086db06de04dc8cf86d30212) (ReplayFast.packedGroup 6 0x189c1238c130e161c742bd82271ee6209c61c922b0e86187c3aa8fcb1e9a313c34981e909e21c9c2f38ec71f8d416e91e8ee98e8630e2358d05b2451031635880c52626315a062c53f018a1d847748c23229616ac8a78227189e170c61785d114da419c609876f1601419e23a8721079e419a432c58d03521efc4325067980205a4a6c882b08151ac606287610a7e261c4c586d3233e1ac48338b00a62703148a782270ec2452c2d593131826584682d9290ac1f17142d35313a6262c02b06c1d32a514c4e0628247229d3ba62a280c50ec2261c4c5960d1d721b4c8cf85cf262630e43a18627021e03ac28c85e90bca1bc42108ee90e9d58362a280c51f714c4e0628b010472453e3b0914e818b14fc3b086d32626315c2f686932c1a16ac062560d8ec2261c4c5960ca6274a7c617871d0ec2583c30786db067e1b4c34985ed0ea630e458088cb0e863f2c1f8882f2625583e3b08987131614fcb06d0b90c51582e234805d09e13f5613f8fd4ac1358246c886a11b25582634b86991b1d581e270845f09e5581631986a10cd5580e10480f4883310642f456018c0253caaffc64505d54716a778312a22f18b47a391c50f4d3d2634b8f4926d9225644a86c4952f16e42de85af152d42e688b86da9fef01842344ff5a1723fdc7fa55fd821e0952afdc5a5024e11daafcc2a524d90e5e1bb839685870cdc16140c984c20322afbd287075d57d634c93928b031c542c086c4abe72e3c1e78bcaab1309fc43a88072b12193a8b3d167252124ce4998886a9271b94a4953e186be1d8c8d34d958676088c6ca833b27c156ee2ca94229f0f1d6c7c3549b86ee526a9b2c7650eba0f82243c4610cb90606add93650302121aa73c07729cd078e0ef81e3043a1792866c0611fbe11a285cc0a31fee42e417a90cc835706ac24955f1804200cc0aa517981aa45e2af7c033006e42c423455ed82a2052c23755eb80c23802af4c05d1c01579e34b9432abcb07f402c81faabc70b6c9e74fc5825a3f129a3c68b268e0f92af0c1ab092d577e38794db1dc21c22aeec5f929e5576e0e295a8a50b44749428fb2a0ef1d8c83b55d987e6536c1d255d787ee07eaab9c74b2ae550b6321848f0ced4bb61b287b0a2cb50b4363508b82862c0a814c14315f134f62de8d3c8673028403a83392115408e050851725d940468b2902920220bbc8114d3d8b6234f2aeac53909e92aa65548ac4801f0c8c00752b583a617ac26b92b4aba71d0c198c70f0661574634a86c4aae355c4456457f876215fc9454391a446397c1c882deab9f113c26b889cab9b0df40b485b72681438e72f81d321c603d2ae5c2db1aad486e227921aa5ef0a549f252d186764bda84ac3f12129469e1f8842a828f014c0a3516b897617647e585d4a2cb45948d382f322d5459617a82f122c93f8619786cf06e503fe07f8fe09c170c7422447a18f4245226ebc1131c15000e0018dd682df4b440b755c99fca001c1564e0b865e382aae3c023011d4b4696887b2a5ab03941754e9f8b32176200bc51d1d3d005600a801702de4b5415742b3a59e0acaae2c221030d452607d808088930bbc1a840858a2e1122007c0972291000e001800f0109570e87689f085c70fdc17153eba7e24faaae0c3652b2556fe89a887d2b7d165e2cb858f0e1156fe316866ca1771c4c3aa5041833606840d190409fef42ec17982ef1fed42ee7f982f1217529465288bdeab7b060caddc7310b4556e6515814315b53bf607c819b1df905c60cb8170ab6f3c8c77d86651d4156d602c815aab67442c18b4dff9dea15cc6ff556b80ba55aaad8c43d08d156be11d8624ab5b28f40a18afeab572fec5c9827f192956a608683aaab4f1544a2955a58aa2568e31695a186fa148aa06c71d28193ade2538eb6ab3f0b4c36d559d804200dc2344e2d80c238b2acdc53f014d52061209480aa3b09fca785343a44e49f4911533f8136027c9a140258136027401281f912734d3c49c510b803a00bc8854025804a026c018802d003a00bc0aa951d02b1442e1b282a2a0cb0bcc17890649f0f0d9436a4f318df61c1433b417586ee05d2797d33f08c20222795cf2f1f0e3cac1778f309f0f0bc41798f869f4f0b2c33e479b8df61e6a7c2c76322153cbe7978f8505ea3e9a81dc74b2075566601b8035071954ee15f836505aa0f34028831906261d2c36d86d5021a54ec010808e9daf0c5c18c8de39dae378aacbc0350ac250ae2f5942b0bc95656594861f16494bee97d936ca6a70fdc9a9536389ea13c422784d726c50d9e1ac83670a62137c278559387e60a44188546ba8d6102a4fac9f5081556463a485c50c51562e6e3958b1e21563e26b948aaabb1c2c387955d18b1560e25384ad2b0540f637786eb091a40f2ac6c7490db5560eac18efaab17129c77d4ec381f603e476147c38f8619e297cc71925f24472ac4c6e507254d4e1b39352ab0f0d9497a5585848e1892898d1310ea537366e6864cab073bb4031956aab0312bc7764ecd864e0c7c766557f863e0abaabec4fb0a4955ee27e884eaaf318b48fb55778e1a1c2c5b355758e9255ce11d85fd0c49558638c823ca1d3559cab086eb0de243a40755571903a397aab7c7490da6467cab086eb0de2495c075851d0b3d55b602b8e6caad71c347365569810e118c26a55678dd61bc410b82130b45)))) (q (q (ReplayFast.packedGroup 6 0x15cc7905311a6560fdc1f98afb0ab64c442f385ed254a0ddc07a88c3100e15cc1ca531183a64e0c2f6932b07ee0fcc57d92a5262227c29c1c3f70b962d7c2ad83f71b76168c1f985ab03a64e0a208c4112a794e0e7fc8afaa657172c1fb8b5e9473463444791aa8b97156c1fb83f307de1d2c2e5929f15f62c845ad8a391e42202c4028807111248ac711882913e210240e9833f2676179c26b85ed27061d649878b5ca63748ac97e530da0c2370485b51938ab6464a1c5c705071650427fccff913e14ace38f80f50e7217b445689e5103a10da8c9d1930bc94a9e1138174a51f3ba429385f50c4214e48c952718bea212291fc71f0e962014403922b10521d5420491ff8d260cfc36a51f585960f028eec2eb0625464e2ad89e51b7616828a5cf352549416e13c8e4c9d1b0c747465025aa5217d481286268b2b16546dd89e4a0371c1437d87010e0e09cc99194ef0cf103c610280f09fc31c6cb024171840e05c2774c4e12b2d3b7604b954a9d6708340ea441188224c6a464c6ef119139e63b295849b7f1cb4a164147838a051a62bc1131fc131562e29574989f0da475940ef807a03ba2a3c5cf0a8d312639692b29887146447d4c398eba39e2617c4c92bb5308e37a86fd04a219f428e94c91dc1304e1fa94de8027147c0094c018e2e47fa079c0f323e92e163a5952c832b0654a814a97952e527a580c389261929b63ad9142849b1d94126498b91b6541a236cec708da13c202fc05f251d03c6078822e9313082ca4e4987898226160e195a891931bdc38286fd2bc1218e29c846109d921263b0914a907f0cfc29086c88fe320541d7478984d253ba358c72727ca0b1c9ca469f89aa1fc4269445783a617aa097c3f71305031616082768157310c580845718ae02ac94f8c2e815704bc062845718ae1d7405585ed079e49ec60085ab0ba2569c53640c58af6308c22b8c570156031462a872704a2313c8ee869908ea483a097c12f08ae315c3ae80ab0bda031462a94670b9a313c3148521276104be22b8c57018a31541208a6d0d3e1cac394872718020944617812f189e05a434c91088d3f02ac3098457247e315a34ec37d24fd137638e8409274e1d5a097c45718ae02ac1108b01031a04c409781270d3a04cc26e469d8e8e07ec4248ee0831b061c1e8818c89bb30bc38e8b0108ae315c0558221185e1d7434e84dd0aa2057c22b8c57015617b40628c550b561744add858b246e218c62788c91e8d1a76617845718ae02ac2a8815f0e1617b4624869d0b561744add85cd0b161cac611885f0e12115443a862b0c991a76580845718ae02ac110875d09bb13748f28edd0316090431481f909ce17ac61c44dd88ae0f3c62b44db8a3e1aea25bc13b2879115e3f280aa869b123493840ab869a1d7462b87130eca304c0628c55130a262435884b718461a7c624883f0b7e38649538789115a22cc45588b7068e0d0c1a588750f06204441786c50d3a261c99587d70156115c93684dd279618c491a44578dca0dfc91a864d08ae0a0a055c75d18ae386445b882f130e313c60082bf170a26144c4932b09b61e6458080ab0176406a4c3c765182608a4205483f8d6212dc41f8a6d018a0d343ae8c570eca304c62a89851312386445988ab116e1e0c915882f0d921b141a1834b0d3a0f34600928b288a0824205483f94da03141a6875d18ae308c3898765182631542d9873511661e0c36486c506860d2c34e83cd069a1d7462b87130b661cd445b882f115648ac3b28c13130a2624600928b0be209643e5822f081512de29c84b68d63031462a834d0eba315c3b28c131c3222dc41786b10d861022358c75d1032315a34fc0c5069a1d7462b874b18aa1a7c97b8295189e1a649c9833f063202ec580469f818a0d343ae8c570eca304c34f8c54896f0d343b28c130eba315c0628c55096e1a7e5c283470f02386225bc4b7130e262c231845b160230e48c994cf2976137c01c9537230a40e4170835726bd12de9e68b00896711846df434d960250bc60984b318921ac40628c5520b616ac7748c57252222cc3c186c9107e22b440e87130ede14e461183c71b7a115460084b706fa0d341f244b3818a31547748c570d62416c2d592a7189e18f494888b30f061b1434987130d3e195c7b8844f18461764259846b206550be0628c551dd2315c358905b0b561c4c39c88b30f0650bc358869f20b63ba40628c550b56315c389873911661e0c364833f26262c0411383f7017654e418c542fa44a2e12774c6b107ba304c0628c5516023ba4385923d285e2e12b09c7270c7a4f941639388a0b7416c60995851601416e82d8c5722fa4c4e389823ca0b7416c833c72724f5416e3588c4f018a31547e3c6990e36225234fcf6118461a7c61785c50c4a089c1258c1307be315c2dc96108d3f1a7c1ef8c568d3f031462a83db18261ac438e88950d32313c34f869d1ec2308c0c7898513123f1c45f88b30be220fc3c192250d922e141a5931925ee223462485b31b7a11543d684b69ec3173c7b04fc78e3a3f1c3108539184616cc39a4fc78b561cd2358c5210d622c040b3c2410c4d058e0b381630eed1ac6290862114da14842d58627044e1ac461785c318ae1c4c39a88b7105e2c04123840b18251ac658085210c4e089c1238c130d62315c38585cd20b62e140628c550a42) (q (ReplayFast.packedGroup 6 0x10462a88b0506ee1b4479088050efa10063178b70866f0fdc7b88b6d0c662dc2187c2791cd50c0e317863316ce0bfe97b8b6c856f06ac34042b583a627d2132d5f70815077e1e78b0c80cb0b5c1f4403b8dc24e92016c02d00ca0fdc5a5402d805a15cc01d405b8c4218a42f681de807700ec02d837d005a4a7c032857b07e6099461e8395100a201c91588111c4620a49118e5f119a1c7c0ba87552516443c204850b064a0664a7a42658076016c3a5802d0b561c64ab08737044e22ac312922b21f907b614a83650cba1b5414786db03c313ac8e2403b80b60fcc01d83f700ca00b494f81e10bda2fe42b9914b163107863a585ab0c4a089c2b9817517f1077e1138f2883a33d140cd90468373066479f41b58e961b6a01dc3cd07e60fdc032802d00b60f3c01d86d10e2606d42f692a5119620bc205819f146d06d61fb83f30da21cc401685ab07de1d2c31285cb030608542d3927724a60f0423582a5057e36d4ad695bf26f500ee1f983f707de019401683cf02ae1cc41d385ab0e9606d42f68625076a10442e580d903060854ade927720a2411c1e0855f0aba0b2c16482b700723d1483c803b1df906d60da8c3d0b7a28b20dad14b16a906be4a8882881e30fdc3a68747021607b202dc3ef00ca0fdc58f404580ee134c4d6402d805a0f340ef402d83be00b41fb83ef253e1d2c2e286290c4217b411380451e5203d458c4045960e2344595402d83be0f340ef85c500ca0fdc02281e1005a0fbc1fe9112808b1714ab9402d83be17143a580450c4a06d40d7805b03be1d2c2e280452b5e535c0e9818f00ca15ec1fb83f30b4e3c0493580f106ae17142d3850f076a063c2bd80eb003a00b40ad921d213e441490a8503131506be02d81df0e9617140228625031e01942bd83ef0372169c93592d701e3471c8e181d121ad016e0ef874b0b8a0114ad783b50c4a535c0e9818f00ca15ec1f781af0372169c078850f24d643ec92a898923621ed496483fd074e100419b833b2332016c90b86a1056906e60be83fc81e30ed40c7857b0b4e143c92a826505fe440c106850301e221ac76e81b885ff15ec0c789890f5e4b9c8474265a36a434c0e8c20d0a06236c4c441b983923da20d7c1df0e9617140228625031e01942bd91eb041a06d486d85a7131249ac3db91df10de03c628185f280ff0a241498038808b011430b809503be17140c783f707e603c4034807f035e401482e84e7060e0c3c18695b509d645548999127226e045c8a3825d00824944aa741af83be171430b804501e201fc0c7857b01ee06bc0dc8ffb13121ed492f92c90f22074481383090f5a403a0e8c3ef2a9e403c8168303058e0ff48108e7d202d06e630b81df01e201e42e2804500fe06bc0e8818f0af60fdc1f983ef09ce0c1c18795b509d6045c9818069012a436c8ef91a922de47344c4843104ba010424d41af87de05f40d783fd210901fe03c818f07de04ec01f81d102fa16741fe913f01ee06e43e7888d00fe40b48eb84eb094647320dcc20504c903c6022861703be17140c7857b03720bfc92f898901e106e60ef85c50c2e01143d2811b012a063c2bd83ef0f9e1f2c98089890eea05f40dc83fd1f7d1dd67b48ffb09ce0c3c27590fb2182439c218804b263a0b2c86442ff83be171430b80450f4a063c17f80f18eea081411780fd01e206e47fd830d21ad1dd67bf81b921650bfe08d80450c2e17f404a81df0b8a063c1f7806b04160bfc3e684e7061e0c3427583cd07fa215c8aa91270eea451a42bc22f01fa46e23e6c3ef200a08bc07e9027262a40b217fc20b031e1f34802822f01fa409c17f83092042097480747cd8276057c0e8820b031e0c1c187830d05961f34893891d22d11f3612e825b23111e960c7857b10ae2624980925f0f9e1e943e681c31e720c1c1878fab04ba3e423e6cff1060e0c3c83a825d20d11e963d28857041604840358095031e1f340e1905d123b03f411747cd9e72139c18784eb1fb63e443ba8fc88f4b03c40e18ff1061a41ea078cf39061a3eda022c1df0b8a063c2bd82ed0f4a081407887cd0f9e011401e93011312215e42b81af03863da242bd04d03723d3a3d2c6170af617140c787a5131242cc0dc807d1efd1e960c787af0f4a1e6416982d1226e3a4489347a5a602497c3e7879101e23c2c7bf41df80ca0fdc1f981df15f1172ea6b824f0c49077e03283f707e628dc0ef929f16a9105e113940883bf1c4c39c88ad100e40a4790406587ee0fcc1f785cb247e54a42fa806503be10442d58b2b15e628c41bb8143276d10461fb874d0e8e1d2ca6b8625042207b20efc3f7247e1d2c2e2928e80cb019491f93110b8a16ac1f983f72a52074c2bd81df0822248448e929101ea584445b92b10a1608a4115882f288a0c842044411a47e54a40e993110b563fe403241df9ff228b2032c3f70b9648fc98885c507e61b442e090030b5654a46dd85f507de0f84398936b057e4bdc03283c10822105c10d81df003e1e9416a8279160a2d9c42b8b3a8da3558c5214065a47e17141f9855b0e9a1d1c1fb95291b7617d42e0873126d62c04293911b08861d2c0ab826d0da204d4a6a80e5204a0a4c27384e500ca0b4c8ee53118e9648fc1fb928ea567397c5f9523f87e60fdc57d93110e620fbc2e583f70e5a2d7c5908b59161e24049598b5d247e) (ReplayFast.packedGroup 6 0x1c4013801b005205642058409044e0cfc8c28fec8d7b230c1e18fb3135119fe35e807500ee100c3cd80e30b5600ac038887510aa029c2e6891713c2154429c84cf089e4b0c2bc82790276050c4c9867f12991af6071840d8b82029a201c07500ee19ec34980e3076b16ac95840e388060ed4070807700ea19ec07186ba876b0ed4002807700e21d4c4e74403876a100c1da802b000a029c4cf900327b6273c2de807500ee3dfc33d4403800a3b2c4e7899f014d0ed607080df076a10343ad927b0e56100c394802b000a01cc053899f27b626644e185b782d2437a206c3b5079e1034070865f01c61af403a807311e616dc36490cb0cca4422364c0e101be100c038819b1f8116de03b807300e23f5c0cd90f4881b038406f84030cbe038c35e802b12221a648f743b5881a0ed4015800501c20344039807113aa245c50786c90b6e029c4cf83731f165302364c07100ee00144ea84d30a421344227862d00ea1b2416a82790522526c4c946c9867e0d9451288990d9116de507862d00e201dc00289d509a6038406880750b6e3ffc16a45b7941e25ac0388077000a275426984d1089e011413c865110f620bc7b9853b1449103603b80710b6e0ed4015800501c2037c80193db07b20f3c6e28999080610344e9875b231e46044e182791e01103632f80e301c21b044d686bd23dd0ed601580050e2a0ed4206895b0e6e22dc4178a0927b6272c4e882cd052a3d3ca4b49d180ea01c416a89d120013d3e022807300e20d1ca608f72941301dc038875293a30cfc3f4440d805610349ed899f11f9103638a80450b7a1ce405387610a7e212431485ed044e10324cfc07700e252224adc00500ee01c44e98a090b6f118426843b5933e256ca4183b50b6d26d6a9292228b6f0f0c89a88ab245600142db8fb31331256ea4180050b6e274c6e2935b12b6566c9e68da88b6f01dc03884d0876b18b489a88ad10ea26d4455922b00ee01c4a4183c309a200144cc85bd0b6e05a44e183b50bda4a2a4dac02b00ee01c49ed908109a1267e89a88ad10ea01d40388a1904f24e8c4cf45b780ee01d403985b72191267e89a88b30f061c5401586c7133e1a4c9ed85bd11e500ae1e6802a881b22ac45b922b105e103419f913091b30fdc18847e98e2a3d42015c00513a200ac1ef89d4805727447a789d1000a26641ba871900ea01c401582d504f2447480688050b5648ac408928b0afe17b41da89c28f631d843d8402b808a0cfc16687e913a200144cc802b11b2196431583750e3224be40385230ada4a0246cc00513964be49ad8279125e256c1b28f08805700144e889990e32038c068802b00360f5c6e2837511b2272c234935b1e06256c09d892f279a4614120854c91b30f5c4e88dc5000a274c4cc807700ea3da44e7863d11b219ec4da8f7f8d264ac27b4c71900ea01c497c827905aa0cfc8008f518d2a27e27a7c3d71b893ce638186f900ee01d433e4f0b867e3c223a9c75309a53c261fb80bb0631267e03b8071018e267ca6949d1814e173c03b807128b526ee180837293731d8419849b58b7216bc4e149af8b9a029a4d6c69713a125ce31684750c9a28543d3492ba8263d42479c07700ea4b4a3a9c539014d16de33290f0808b029c2db89ad008a26bc2e088f2808b01142db897313761c4c39c88ab24561d4c02285b712e626ec3898739115648ac49589b51f2a1d52495c6c101c60384039865f0d321af44958585221124ae03b920e8ea73d1c495875292e71b044d680e301c2519c2e689b50d7a1a6490f492b8d2622ec4da40458b5626b40388539008923ce4d6807700e60ed49f185ed11e626ec3ae874091e723647c789b48b6f26b44dc892b014e3c2c4dd87131e7226bc4b985ab0b6e444412088f292e73ce44d78f0b137626b42a28739115a215478489ad0a8a01dc03885cf11e615447a7897302863d86267844f0af13d3e0b98f3f8e1e0fd488a4f39935a01c42a285c100893c2e4d6854500e217340224f0980e20112121c243297925fe03094148b0f161c7f1897f240d3adeb0491ee8b0f161c75b8fd69e0b1a4c9424f0182d23ab277ed1ef23c61a1c8d54edd85b635ba748c7490da538ce9918310813b02747194e7d8e92188269ed52b2a612aa669e8aa8990f1d0c3848b018ac6158401c47a989fe1ea2503c629042e18824c5c715257d26262a586d8923b34ac7cc8c2484c3098419182de82df066c0b748db9e7635ea460c5630271227e92994a090df027c460486b812a3c1242bc0d301ce15323e7c5b917691f3603880532aa107760ee860113c91ede2ad85a28f6b422c52047ad8f5a2a0c2d78a768f5b16c42de8c868f4b41947f847918bee17a23bac45b29ed1a0604b831d263116763b0853f0a071b6c27881070801126e784861e88231bec3828678880313c411984ec85ff0fdc17f8b5f0a7e40ec17f43098e964f9418486da85ff0fdc0168b490e3a0bfa19bc44f06070a5432d42ff87ee2dcc19b8b3b005a2d242a883f3160a0ddc17f8b6708aa37341fb840085ff0fdc17f830316e10bfe1fb802d16922dcc19b8b3b0aa20fcc5828377113e22045b88b731d0e0bfa19bc3f7005a2d242a883f3160a0ddc5af871d08222d9c7b8833710c62db444f84d7140e2dc2208c74b07e60fdc0168b490e3a1544582837708223d842f6840104e9))) (q (ReplayFast.packedGroup 6 0x38406f807700e2009c1fd922307ce3d147dd840903aa39fc33286630f8a1f247c48523262e200c2248553027a1602131cf2112f507be00181a90322038c2d5840300ce19fc05385c1028222b442a807700e215443a941a980ce038c2d5961100890696974878b1fc9050639c857d0e2a277a09ec4fb08fd0296053800301c600ac06f807700ea02943f5860f1082065c8958141225d029600180a5032e2102068c3430fd102960718003014a098c015800500ea009c09e8141034a064c068912d20aa39fc796912281a301d4309919d20da07c40689018834b01d40388f770c263e8a0a0c0e30006029433f85c100ce100c2d58005041e16144ef87150e7222b44558855102205040a1897b0786278c4cd41418be621a498b8ef908fe154c2bc413d80ee01d403891911f3644ac0c9906b03e24054068c03d109d029603b807500e2029406884fb09fa3e6c8ca81970c2644aa068c07700ea01c47cf9191032e141c89686132339029601580df00ee01d43f5860f014a065c8958507225d029603b807500e23e8c2838f9a800701d403990cb00ce19fc20180e30b56029400180a70b82277c2be87170aa222ac42e85e10a0e162a001c0a7014a03440018403008a019c33f80e30b5600142e089df0afa1c5c455885d0bc21adc7de4003808a019c33f840301c616ac002822b0452029c00185c1063e277c3c0857c81a30294033867f0806038c2d5807700e601c47b180d1014e17044ef857d0e2e154445b88ab0f7e21740d3858b0276141c09e40d180ce19fc20180e30b5600ac06f80d100e601c40d48f550f7e095445b85c10afa277a09ec07300e2366c03b8f63014a098c002804502e603840688029044e08ac1148011001e0c7c1938f5b1ebe3d747b782e308f226ec10040a580e601c47b680e3008a04f4114822b00ce00ac03b8073004e067405281a5008205048248e7f217905062d58140834b038c03385ab000a02043c687950fae21440d28141005601dc03980270036412473f8159217a0e3c98241a58cfe038c05380670b56011438a873911661e0c002807700e614e40a090ef09fe502c29641418a0e2722052c0e300ce16ac02287150e7222dc4178733005601cc0a081a5014a07bc7fe8607081107be03990c2814b00140d280810f1a1e64015804500e6009c73f8ff1059a024c052904506820d520d2c02b00e6009c020803d1fe239fc7f9414181c6050433283b500cd0506131802b000a05cc07080d100ee01cc0138e1d20924ebc73f81eb217a429c020809506aa0c7c191832721aa433c87b8479137504f603380e30b561c5439c88b50f7a00ac00280df01a201dc03981a5035200fc09e90af1132095209ec06701c616ac38a8739116a1ef40d281a9007e00ac00280df00e607bc3f58e632201019e01580e3080619fc3dc8835122e011406f80d100e210340a18141027a264c1e189a90b8e019c12a8dc103dd019e02280e30cfe100c3dc88350056245c2068141027a050c4c983c31352171c39188dd000a037c03b807500e601c403385c113c215440b48853218a42ac7ac847b0fd6431c07d8ab50c6e0dfc4d9485381c6100c33f87b9106a00ac48b840d0286264c1e189a90b8227840b48551008a050409e85c70e4616ac00280df00ee01cc42990af10ca22663f5861321de55ec879485381c6100c33f87b9106a00ac48b840d0286264c1e189a9055205a40228141027a171c46e800501be01cc033847b0eda1e348449149216e1fac88045c791ba01dc03a807300e2019c0ce8191045608a47b18f59014e0aa415585c10b8e278241ac67f135e038a3dcc9af142d103633f80e3135e103433f80e3005601c4013801b122e029c2e089e10f72065c0b489a9078639723dcc67f014e14e433f80e3081a029c2e089e10aa21c8411385ab0f72214c915885d0b1617b477f861f14491ee633f80e30b8227842a885ab00ee01c47b0440d8cfe038c2d5802b01be01dc03880a70b82173448b89e10aa210343f58835135205a40d287b910aa3d8241ac0e3014e1034309802b0cfe17042e689e1122e16ac013801b078605644c989510f72069403b90a0881b19fc07180a70b9a17044f0802b122e009c00d840d13520f0c0ac9060881b01cc44c42638cfe038c206867f01c6098c4d7894c84c700ac4708931080624fc06f80d1049e01cc91488ab106a4dd413183c3124a22660b490b6906b24c401588e1245222b442a80e30e66175c2a8867f0b5601dc03887538af2113c29c84ce84c700ac4708045045208ac2a88721119e01dc03a807300e2019c0a0813d26ea06740c883c31ec63d64492847d08f6098c15587768cff36a433f83d90e1e038c1fa8753005605cc88a85dc8ea7038c0028403139e19fc1ec89d50b560f0c4cc9227115648ac30f89d28cff100c00280e30cfe00ac1f080730bba176439889c70d9317d49b5467f9b8a00ac9ed800500ee01cc013801b0e7a0f3c4cc81590286271c41a816913864a7c2ad892a880701dc03a84030cf61a4c33f9003079e0f646e280051332011401593db0d7b0dd438f8fb311862314a348807102a49941d8467f8806038c33f89af143d19fe07189af080619fc03a80770f3600ac0b98a0f1e7248dc08483e08cff029c33f840301c617344a688290c9201d403b867b0d261af4015804500ea) (q (ReplayFast.packedGroup 6 0x229c2b98f96914f392463b43b5814a31cc60f8f97114e0ed409d814303a60fc497f8a9c82831a5ca4540a58282029468f8d2b18f61c7c221c9051046110a482c8cb12ca34a2221c71f1cbe074c68b95291a0a34a42a889650c5e568446140a5828202941fd85ab0b5e110c1ea8f7d084a340a1eac713120a208c46583d4920b397c0e989052a522cc2221c5ab0c8231b4212d5290bea149c8c98dbb0886169a1fdcb39252222ac915871307ab259459b400f86fa1c4c9589227256e22b445588b711a2082440e8811105e142c91183af081203f400740a5828202941fd89c307aa4faa1fdc141014a16bc49284251366397c0e989af07f638624d7c3f5135e053c12081fa936738d440f49afa95e52a2492c5ab07ea19044d689af18d910962d583f5124a343c2de85af117e089c54e8cfd0bda188c0a789b30a4d02960a089cb139e029463c8713252222b407a881d0bda397c0e984250bcd029694888ab245622b440e83f50e1e274472f928b1c92074c2f689e507aa17640528d1293a31d0c9218c70939f34747248d1a939705044e58c79197e4a4495880f506fa4adc45688ab116e142c2f69341103a20444178e5f244610240e982d7064a0cfc07e935f0a8627944c949cba52239247b588ad115622dc40e8811105e1c4c65e8c772446272620489e3068e223a4e3c69702e5270e2d58e7907aa17d454b49bb918625924d9c4e7040126be120814f0bea149c10084e70c4505065978d0d028226a42d583d5014a4faa4d6c5bd14e926a663787190e6a22ac9158d0b12ca3422052c0a5117d227e349889e828334346378d0b028232d24cfc3470811266e43f867a93330b6ca1949938d3a488c5d882db1a0125ee22792cc8033006426c497985b63f621b1c35706c603aa4b8c213031525ae06b80e7049d01ce03981fe92b7245c726495180fe06a241fc83f2799253688e928104f204ec498493f84fe526a441c2db0d2a4f3c441940a80571c9401543fb916e20bc456881d1a2a32dc1fd8c70926346148a68f08922f245c61341a987ee06a21dacd1f1a3a32e463983b5183d24aea8593ac924b347c65c956118e5247eacc81aa856f1c0c38382b6922f09fc5df491189d618a2484d5f10749241659d85af165923f629f88f9909223bc314486f8a9e135c22b4003800621ba04ec003013923ce0018c8691e3000c580405f8006017a03fc00300fd0e2e001838a91df000c85c48e1800638aa46ec0032bb1233e00190229177000caf748a180063f12237c00308dd22660019454912f000caf6418180060602434c0032bbd219600193e090a7000c8b0484f8006375a420c00325a10d9e0018366906b000c9a9482d800653b23dfc00320e51ee600194f88577000c15d479d800630ca0ebc00303ad1e060018c128ea7000c88f46b78006536a298c0030a6119fe00194d48a7b000c29e46678006514231bc00321611176001845c865b000c1964607800622822f9c0031ec9171e00190388b17000c717458180061e721afc00306bd154e001925681d7000c075452d800648ba01cc0030071141e05c831688ff482c43d447b8c5a1c84a304449881210be16b833f26bd10962a78d27081b18bcad044038ad656821fdd22308120b5c19f834726be2ed21dac71906ee3c0c453929d2ac204ec0e98347044e575c5db437f879e2e321b5c81324fd0d6e1ed93ea86ab100405e802324b50c8e26b951685c70d8478442638c5e349a114c37724d215dc78141ef848246120d4c0bb062d05ce3c195530d8d050638c8737165e22b445b881d105e488c20482d7067e0d1c9af8bb281c302ec0ff40df820e0dca053c897281501d67b9882d281501ce916820080e307c40ab402780060544a6e4005800602ec784835b06d646140ff809d0a66533c26f9533006648b2001c00507ba000a00dc6331d0d001600180050846104c00d8075004e0f4c0ac807102e6109403984071cae37ec7938db080e701cc70b40778eca49e2014c42f0091001605380050a7200a203ac3db000500a60a08029000a000c03a83c712e21c6403b88ab10ba417c1ed88ef014e000c3b287190b5617044bd855102d2247ca36858a80eb01d400183c70006038406f80a7124a1d941238405234d01d6002802900ea01c482f85ab140101de03b8071241a1ce2014c1a9141e4ecc01441a9800a01dc0388e36805300140a08003078e26a403b807500e200a432481ef035222ec26782d5258e2534a678c4326bd07be001807700e200a4267866720ee4b1a0d4ca17284e264a0a0c3d3000500168018003000a0f6c1e383d327b626647a1897881c7050c95140a58bda39e2033c1652681011616d9006805705a41ba934a800700ac001804511de029447c855100ce038c2d58403120a1c5439c88ad06ee148c3198908808b000c01580a511f215440a0806701c616ac0228403120a1c5439c88b7105e22ac40888ad103a001407080df00ee01c41c783c311e20fec4f195a11cbe102c33187ab1f750506001802b014a23e403380e30b56100c48287150e7222b442a87330cfe01dc03885510ea6175a09ec6952815029601580030cfe038c2e088fc800719fc07180a70b82100c0f789df014a16ac0338045028222b440381a90006064413183c313360aac1d481610e2a065c114822b116e20bc40e802b000a) (ReplayFast.packedGroup 6 0x401e15e90058162136c99050038b7a29f276ec2d7272127cea078ac893df1c6461f89ef13e635bc8068e470e72012c2b6813f115a488440e863b0c721da43ea82871dba22f27fdc6430912116c2b094fe8abb57ec381855d11421f347fd5001a81e02aa6c3cd871b063ffe35092b0943b17d47c54a0b943a40ac50549d983b654a222ec9d901550e163828385070e1174a0e4ffd8532121a7fdc06129092d8e5888b6315d22d042d78e369ff32c5c5b7885b15d93fce93584ec9fdb1d949794fdb8b5e2d027e4c765049651727e2c5af0b7a2ac27dec5af161530a62d78c289f7716bc63f4fb78b5e350a7d5c6f90e064f1a7d1cf131f3f0ec4116c20b024208b27cdc5130d75394e29d94cf06ca4d7c36b92cb1ca51b2e24687b883cb0d9414895c11c664c8c260867b03ca1b2c1984c7d8b5e31f2719ce3305a93dae38a8f6a94f716f453d4d11a14a02342e48d109f2b13d428a93729f2316f455f4f8f8e1a42527c5c5490ab652ec9904f8987ea0f5c23b83a502a22284afd44778e0e0e1c23b4f7d8912009a484c3851211285e2a28a169eef0a647b9c7810cb21c141504f6f87e6570414883651d820c6416a83d700a13dae38b871919013da614a8f089ecb18cc4d18e469ec71ccc02a81609ec31ccc02a4f5d84f247627adc0ab1c6e2e1a5f1cd87194638dc5f14f5980a20b527a8cba710b6339a7a7c13b1e413ce605884049e4f17b429090f89e1717d48c94eff9af6326c71b8bdc9df343848064e87900a20449364e63867e397634993709caf1a4c3004e3785b64d0a4d7d32305a9268e2b692209343318c53e89a31342328407a9611135e4ac271ac6a7288938be93e885a9c571ccc0b04e2781fa511270ec46f0cf1371631f8dc49baf035c1b94dc588be195a6d4c63d272a10ec9c443b987720b526cdc17d2c1d1a3616d955727021a3268bc46128e905de33f803902ee05244604d138eca48e2688c4cf0a2a13b2683d3e5051a0a6c01c4cb7a16a17b4a274cb59c8654dc32d4c878842189a638c5f90c4d078614781e10cb9005e00b86d2989f16bc6624b018c022c042ce4c338ec24bb2609d291116e20bc456881d22ce54842044bb58b5e557a0ebc1d70c412ece2de85af15592cbe3b086010a7e480c2ce4b018d264df22a4c55b2c0114de29b854901d52a6e01393be815b13c42f280ad11e12a6627695e909e128962d78cfc943f14fcb059516942f1d84a5b840a941f16f42dc8a60941345f420546018ec245122fec06327ed004e2fe8601002528061b28eb88357143c0d549e18ffe0d424efd4bb284127562fa917a93a718a431285f90a591fbe3f78e6a9183076c46049d18a7a133a4e7c46f11e5272e4b28ce6938717b4aa049b382760e5a4d6c2bf27fd256e7d992990811245e29f8f09299e4f3403195b0920b228497848e58aba2262468c12902a9227e94080aa8f6f0a44784435b84f24a120e3c2791e1502960b08b3b02c2345c0b380a502c2347c1ad83d3184e091c1f8876318f61edc5df895b2252074c402952903f62044682853f0d3a18a40e38aa48f6f1d0c123916305b21bc4aee8405067623a21adc1611a19059e0b08d1702c22cec0b0835b1a3e029429f8c270ec231ec1f0824102ce4de42f681c7286e461448b435b82c22cec38780a502c20fd44538d0c82c302940b0806706b616ac59885bd0f6e176a1adc35b02c2019c0529291115a4ac434988e9103a2b8491182db166d1ede12593788a9717d43db435b80ce2c220b0c067014a058459885ab16364c4c113937882c3019c58481611635019e2a5806706b6019c2a5890507b6227a457c55b21c5227e46885ed113e2194683489f9536573467d486593ca156c4d68e268a97019c05288e5120a0f6c1238763113e16ac54b8e790c5217ec2fe854b10ca0d7c2c086d4913f091c4d9444385ae313a033c905014a019c6878cb702c216ac9f593d707ae307444f88c321fa110a44fc807103a44a47359223176a09e416b83f720b1110e1be8719102622b446189e3076244d43aa82a502be227c688416186fa489c46892b12c224d0422188ad0a160824ae68161103a219c1f34067814a241438c876100ce22bc60380e3150a09044d985ab26ed22be3b089c3031e090422185ab0fca1892221c37d244e23449589611268222b445b850b103a20bc91183e708120c7422140678ec20df445789c3150a16f4ae6922711a24ac49a08067115a142c0b0881d10ce397a457c3f5115d270e4d485ab0b7a2a5c9388a98935323444d49610936725ec46848af8482053c0fd81d31cbe207c41188af11964a4495285ab281126be104850b0d5208aca2249ad8bba542c2d0c5a70b42123c8d949a9844e25ea492c3f720a5038e2de80e2920b02943898c71120a2fd449282410e2624943b08c6f1352548c63649a98b5e03d44bdc5ed229d24964d680e314e924161fa870f18de229e3a191148acf0b6c71e444381fa150a1fdc2db2bcd0f563b28247234d0ed613c897a814b02946958c7b0e3e347c2218d0c814b029459c80a5161224141ea83fa814b02941da88a7120a0df449287130ae615c42b38dcd0c5e3c0c05549258e264a4407a88ad115617b440e88111cbe488c0e985e70a9e5684316862f0156456c44793e8920b0294453837d0e2626a42b98f031835229e0528c7917ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f46a1442f931610bc3f45039958e1a7469f5029929a02aa813c189031600cc07282e4a04b2c5c585801b1625406ea8b8b83273540663c188810d2a006ca058ae2a01b28ec34e8b40a007328c64f8ca1003631fa002c3f7000926263b0898884870fbc12147a982021ea245dc6f3203500be01788ba9ff71274ac146379b8a18da7fcc53f09e92ad63a3814082c701ac0b1457f8e3a15fa092c12526d1219e0348ab4841b1c94a6c40a9841a219a023c047015122ee01088ba9fe70c7cae440ff841203fa5d9cbb32a113e8e08890e88f9f1f3c5ef401b8e42006a7c4c8ad110a21d4317936d1eff4d3477fc44f04f236826decca126b62e626d0c1a9292a2272495c0110a111b1e7248b028d67410c055455d9c92312a283c5bd0b722a1215bc6f9056d00461eb8010816702cc6d0444da8b2494a0f2c44d0df219f20b0d1db1f82128c8e741418632050418b414783523c240a0c35705d500461e9814107860a441f9870f0cbe058499f892b00223124283872d091a0e94a01867d004e1bf42ae8fa2802305040b0829107e64cfc4958507074a07941e18011028d0796148836503ca3c24af841478e260ff439b88ab245636f48f6401182820a441f98161267e24ac28383a50e66175c500853900221acc17081468d670bacaf893cd299e12ec7b3867a802305041e187130b561cd445987830e66175c500853905220fcc97b865f03523aac18b8011067e0b4c05c86c71b9205543498331006a04b4094867b0c2245ac245847109d9141e806850683cb0fccae081e50d660baa6dec7131f8a2594a594d3ba9de19ea2d9c5c703f505860a092f71a760f0c399816107fa16cc2dc91ec90cb38644e388b28b670fcc14885b312564bdc6248dbd267e141c1d28eff121217740a38317017221920a3d4ef05d619ec06a8357028e38ca77fd33f05223c2444e889706ae3d9ca8a486585220fcc1d2933f0e1e06a4755890902aa0b4c45081291b922194a948d991fe619ea283c3f30e1e406c28386b69b7b0fcc38784690172018418b901b074934ee1e1873314172a5c2ec846292570a4447cd32311830b247554865a426023c6e48d990ce6161a2d9c3651c66014418c414182120f0c0a0427b8a7e4d3c47c414187ae0f4c0a0827b0ec214fc3008f7f0b561f94310427b8282197c3998fa304f62aa42eb846387fa47b213dc0250e660ff413d84630bba47b22d4c70f2bd65124700446387fa1cb4012848d0a7616a438387051f4e116c23188688b5314ec396848d280616a4013889708b63e9a2d4c72d07ea0e94495829721ca0b1c33e87b90e062304a7d89e70b5109ee396870f0e6616ac9f58a7b1f22123438c847728063e2413c8297246a18ac31788f31aad009606780d904aa00920a0c3d7028108ae69d8efe82830f0c0a0865f0b660f4c13d40118e263f1439a88ab10ba20445b28b29168e29045b78b1710ca05a495892b70bc20eb435386a92c0608ac008427b8e263f1439a88ad110a282c45b882f115648ac5f18dbd195a269c6348b9b190a408491989c9254a09ec204961108b2114c1c185ef04120d141a087769b7b36f40078cf29b7b1cd450ec8ab13970df44e4c62f24d215ac3be45b3828216ca432d54716dd16ce3898737115a2074396873310ca3fe44e48be30b66156c50e848d014a551c8718cac939316f42b88ad524d22b2a432c7130e6e22b440e8bdd1af6216c64d45b39ad2324471b8bd282830f0c1eb88650282197c2d949a1a006489457545b38e6602941e987130b661cd445b882f1c923fec2d98e490e261cd44568855103a21d44e584551b7a193413c90190dc615e409d89a107ea0e9438390e293431c4c4e445b38b6616fc53b8a4d15562abc1be82db0d2e18bc9a3486587ae21940a08733014a197c2dc83d30af64a4445688b710ea20bc81289a126de3fee7fd8b98a04b4a44456881d1396405c80c9023886e54a280cc00f19ad272e94888ab24561c4c00789caa02f21d49b7486587ae050439993eb202e1f944325017a02e4d0c64447ab891e11da0a0c3c3028117fe890909f22ba1eac7f3414187a60f5c39981410bfe1eb47c58e4917313e2e38987330f5a1cd445b882f1f163fee4cf8c669f171c4c39987ad0e6a22b44428a9b07f6318a54dc347257917fe2ff94a71c922f1cae68a568bff1c4c2ff94b30e6a22dc417899f1522573466545ff8e2639243999473296105060a085ff0b820ff48f6848d0e5a28746cf85bd157117fe396848d28060ba41fe85ff202e46aa2ffc3f5263e1cb424694030a923e2c2ff93c71ff61c1444b8a9b074a076c3335017ab962f320a0c3d30281400e20486c32561050680b83d702812d8e34b940a8283197c29c90030e261cdc45b882f16c60504583899f15b905063898737116e20bc455922b07fa272480c8b27089e1cdc45688850282135c27650199f66102436191e693931cdc45b882f115620449348b271392267ca5350038a7215ec24685c1258a113c80c9003162a40863899268a0331c6439b88ab102222b443a872d20321934315867d054a278a80cc3fd147616f48f649c98e3240544e493429f4f3e9c2675003a006268280bc65f1f472c3c38c837d0e6e22b4455881d1022488c72f8fa313c5405671b8ae30d3a28aa2aec5c1091a1cb42ae500fa9962592806c4890f35) (ReplayFast.packedGroup 6 0x3440998d4702c62d1402a82ac8267142406880111ed6006439a88ab24561ccc0998acf02c628fc02a817282c714247fe80d082671ccc0b48ffd0bb2084a068c50900223dac00c8735116e20bc456816301a204cc40e8d47178e350431689b50aa904ce00c850900223dac39a88ad0aa204cc56795a31591034639a80d11159058e28480110032058c1d48d471a020a146a043a980321424008816302662a845678ac9050b11540634163803214240088f6b0e6a22ac9158163050a351c156c61f1a990a1600c850900223dac39a8163115648ac0998acf02e7187c56a41338a1200447b581330e69058e7b58735115a1cccae08a011d82175c8d08285220a0ea469c855102d2148c567862d159103466768ccb2b4a339a00dc1430d65006600d801901a214240088f6b0e6a22cc3c186a30be60ab41418f6b0e6a22cc3c1816302e632a454d8b9682e718cc0b942ad9ed61cd4456873300aa0ab22f9c6a30a1200447b5873511662204456888501a200647b786a5053217cc81246a598ea31e43f493cf067e0b5cac946a38a1200447b58735115621744598881115a21d40688733003217643518e2b26de31fc64f8551252e17b44248c948d473dac715954720050a0e63a8b8d027a31e2068c019244e22b440e82830a12004406886a30d4a39245e446a5a44e22ac42e8811116622042928e490d3a2b42292c5510e321492351c993244d17ce46b8f728bc3235c7bb42838e66006406885e100aa0a0a2f0d2271156204438c80190bc238acaa3900c8bc303442848011244e22ac42e881111662204456881d0e3200647b19547207217845f042858312062c01992d48507489c45588112029099e8bc85f282e71a8460040d18a12006c91388b7105e22b440e83f30522555200cc01b04ce14240088f6b0e6a22cc3c18283003203445898add027a2c5a068c019050614240088f6b0e6a22cc13383f31ffa2c4c58b817316210066141801b0a12004413382851ffa3dac39a88b30f06058c00c80d082c73214640813d171d03466518b95027a327a00ccf6b0e6a22cc3c18881115a2214455849d246618bc97d902b08a611644e4825f0aee034400c8a9b19510066351813d134e0b6c1c180190d1d034639a88b7105e22cc4408a4717362e5c93986a301a20e0c4338162850b142414180111ed61cd4456888504ce0a441c281a9081a0b5c65193cf193d058e45b882f116a1ef49398163034d0a0e28480111ed61cd4456826705060a14156c885162618cc5808b0e850b099c28480111ffa0fd47b5870f050a32544538c8a850b14ec39a88ad110a4bec22784ed09ae1454a4584cf0d26234a141cf6b071e1ccc176829114020d94ae085d71d82461c8d091c904b60c7c15687df0fae0a14141845925f51036919862f1dfe4bea133c2670036142420686a51ffa004491388b30f061e045a18b47027a2b8a3c0c3f3168e2d0c5a081738d2a05ca352c01b04ce1424008840d1ffa1a921c2c29911ae0e12352d22711661e0c2628d431a7e10bc81d44c5a44e22ac38c89ca881b14247fe850904ce103491388ad1682221431784c5167d10367fe801104ce489c456881d081a394c5f0440da44e22b444287190e664bec227853b09da135c28a948b09961a4c30085d684cf142400882670aa23ff491388ad0e321a942068ac68d4b489c45687190c6656821c2c385054113165008b00869f216c5294267a44e04ce45588110d39006e9e087330e6a22b443a813304ce316c9b78b0718c6131462d8c5d27821cd445988810e66319400d805518d1099e39984c527821cd4456813310ea099c659936f198e0d3c14c89b10cb21c141508b1c84cf4f0439a813311562174459888104ce2a3c54285e18aa21496319804d08ea19b41d485e084cf04cc39985d902d2084e882818b26ae20e4109909f1fce06748ae41338e6613140998c5d0aa212749e0873511661e0c4408c650c661a8c02686a518d2262c34a87e92ba20c74133866b02020ab43f388510a491a960998b0712561a92150c2a10f0124ae6308c5f0e863cfa352c13314e64f040718bf2826724ac09944c580220f82099c49d27821cd44598783110222b44428133098a332466686330d2a4d843f495d10cd213e480f81012499131628493c11ffa1cd445684c519ca17fe2a8840c869f2a1c7a18c08826714247fe834f140214243b093c10e6a22b444281330c6617fc66392fb089e4bd4a8b8b010c020d74164932f0a2a146470945ffa78204cc262c6330e6a22b42a895a082671cd4456888519ca4bec227901a826306240c59357026204cca7d446594be2a349ad8a48869f1ccc2eb83e1069e0a649228465098a44142ff89b10f022c722ffc1691515131614c86590e0a49141c7849d031647949ab82130bfe0e9426282d303690d3e9e08735115a21d466e834f089e4db466d434f8e66175c662873307c247ec9e0873511662204352834f0c66415423585150cda19a490a8687236e409c88283a90aa2013282ac53b09950d3e1c786c105da0a441b295c1230e4724760804f069e46843ff82a921353e267c48734a0a318bc8244be190b62f0a4fec9b517c11a8e31986a308fa19a2352c6330d4a27f2826cc7f26b62e3a824ceff26d9411634c940a932722ac40888ad103a38dc4c98a4a9793216c5e4503b9786)) (q (ReplayFast.packedGroup 6 0x345c218828527c910c638c8737115621744598881086116762ff84e3927237142ce86010f62146447084e3047617e48a745ff8ec207b22f0c3850bc1133628a84cc8bc3019c38c8737115a2c8c934857727422bca284c62f1b9910c658d8b1d0a4a2c920f7c53b1ee211846884067801e0f5c007834f00ce1c6468b952b0e6a22b440e85091ec207bc21845098e321cd44568855100e04ec0a68149250230244bb85510f7e15e4227865680cf003c1a782410a121ccc2ba87192a561cd44568875230a2074033936f1ea1154e10e85528a1304ec0a787190e6e22b440385e1250214242ff8c0e8bc31c6440388852502303c60485af081915d612085cf1b4e47940fd874b28b90d3e6278719001e1cd44568807069e33142a895a10c6633742b483d7181915a6870911c870b0f5c007434f8e32313c39a88ad198a17fc66d400f801e0d3c1c285bd14fd0e161a7883f0e322a4439b88b7105e22ac915890712163ecc945850b0812558407e832104124b621a7c00f069e20fc1c28a7d145e16e453a8a7b0e661eb42d58a792a5217d429c909903ce188a1c2d4af001d0d3e41f83850e32003c39b88ad115620749158569069e216ca558fb30d261a84a008a54869f003c1c2883f0e321cdc456881d10ea15c49b6834e8ad3003c38c8737115a20741c2873310b649d2284cc09174250c46634385801e1ccc1c2883f0a1212cc2ed4509907e0e1400787190e6e22b451d862f24d215a4ad045078e321cdc45688070aea4a021c2c719001e1ccc2848737115648ac28385e100320e142dc89651545178600785e110cf16e471545e18bc2141c38c8737115648ac50088af13e62b2a2f0c7190e6e22b4442800f0a124fc41c288668a0f141c2f0800e915f1c643db486780923e42283c00f0a1220fc28387191c3222b44428049070a2a3241fc5bd001d15d62ba92688f6f1cdc45688850091178638c8737115620441be83b103325582024c62f24d23bfc91a401b8e8626e200cc0550a763f4a008d3cd0ea6533a007c00f00322c540078019009232b4633873b11661e0c00d8011194e20fc2f087b6907f32b439d88b30f0622b443a8ca114324eec13c844f08061ede8228b98880720fc784401b801e006453f801b015504f6227813b22ad01260078019162a01240078019134a3ddc007801900921ccc09e8c671732304c055413da5ee1a8c1f04049801e00640248dbd01562c5438783f5191e229c64c4049801e00640248b14804b0a343b0853f269e373c2ce87b10c0237148cf836f0a3200e407581dd09c500660078509002204f4012801916262c3429384d71b8504f60078b0f004b003c2848011004a4a44455922b1c9240c465440258a121edc2848011001e00942018c610e7622cc3c18b93193604f464b4403801e14241fa8019052204ce64480bb1d9e02cc2a48ed6804b142409982990cb21c140124133801e012428480110e7622b464a88851726325c16d86a12865003e00781330806219c45787190e6a22dc41788b30f0626845b748af880600644578291005a1c6439a88b7105e22b440e9554915f219c00787190e6a22b440380ab25ba4a02433c403001e04cc38c8735116e20bc455922b0032219c2848011115e267c30f8be6915f1c6439a88ab102248ac456881d0af636341be8e5f25164ac41d886ab01530484054486790ce0a4420187190e6a22dc417929b1e11219e201800f0e321cd445b882f115a201c81444038266003c6798a910e321cd4455922b0806004430f8cec88073d0c0554133880626a409946a5916e20bc455922b055904ce0078b5b0032003c09986a50f6f0fd438791150f030ff477046a58e321cd4456881d115e355a201c00f164e04cc008800f19da26dc7bb87190e6a22b443a8ce70c5a100c9dd413382661c640078735116e20bc456881d100e02ac1ba83930d4a26d4a208a568d4b02aca208a9082671c640078735116e20bc455922b026601241568b5a8267003c593804986ca1edc284400f80921424008800f0265012602485090532004400786590c561a8c91388ad110a2c047ff8b588d4712cc7b7428584f24474579400f801e0a122f9d265221d117622e8fb2850b1c641428735115a207402485090bc210c672483a990b62eb2142c0490a120a6432c86fd0e0a3cfc012c0250541012602484c50752004414243a98e321cd445688070aba51047248aca842739247ad404980921c641098735115a20740078f50855b1d8429f895a8427012428480110e321cd4456887526de38ac38c8735115a221443a936d089e084c45b882f0a7613b426b948b0d264a6c36b42138a7613b426b948b1fb21a845c14049809214240088213050b39246c342138a120a44008804906ca3c247ff8b608093489c38c954724664bec284801101a238ac024813282e7489c455871906ea2722024c49d115a2214459829107e60d94ae082d71d8223dc7ec82d50d2610c446984c909824684024920882c74c3c47b400f9ffe003a099ce491ffe2daa068c7191f11006639980190a1200440688c6714fe320c653922911662c543c181330bc22e647fe904500aa32b2099c50901a2006458a83f50022329c7b5870f02662e646478c990e8644547c58cac82670a44784833f06ca32b434c89f881a314240088f6b00321ccc39a88ab2456) (q (ReplayFast.packedGroup 6 0x2ac38c80250e6e22b4403911d04f2019c007873300be345c9f2805519da24046794067870a006405580250c92337c024c7190e6e22b4403911d116e20bc40e89b5009100961c2800f031e0064012806701564be438c8737116e20bc456881d13fa1c6439b88ad103a22ac40883751e064be402583b326b609f44b38e5f2446278c94e83b10aca0c7416f888f0fda18b409288d480cf006467380d1164e0064007871900ce09040a783f5040207ec0e98cd70aea332c2d795710e69034600c8cde80cf00640128bab26b602aa012c0250e321cdc45b882f1156204491588ad103a003c0c7837d1cbe488c2058819251610241d8831d01fa142c2a14025804a017e00c8b2680931c6439b88b7105e22b440e92f906ea3c0c02592231d1a1022012c0190e32003c1fb8737115a201c40e8025017610dc0ff40258276053c44f401980ce017c02480190e32009439b88ad103a15ec81187190e6e22ac915940f0e321cdc45b882f115648ac5e989ed13d610249898fb325161aa41a283a880bf1c6439b88ab24560064024940f0e321cdc456881d10b62f72024c00f07ae0124033802d00321c640128737115648aca078b030e321cdc45b882f115a207406840498492019c016800f00be053c024405f804a1c6439b88b7105e22b4403894d0176003c03382490e1a00b400c829d0e861524767855b267a581c1a785c5048227642fa918508ba43e4396854100be3b5a1a7c02d0e86425c3998766853b1c6439b88b7105e22b4403894d115648aca078c3a8493006412487190e6e22ac91589cb281e2d92124c019004a003c1eb87190e6e22dc41788ad100e25343db88ab2456503c625401980ce003c00c829d04922b9c18bc7191c5e1cda14fc81d10b50a760078507053d0066033829f0e32009439b88b7105e22b440e802d00320a74aaa4019801e009414f80670e6600640169561044e0c5c38c8737116e20bc456881d01a22bea18bc5c526f1034606892f8855b027c04d8316853f019c007829f055a092438c87371156272c5ab42ad801e019c14f82130e321cdc456881d069e216c5eb429f8e32009439b88b7105e22ac91582ad001e019c012829f005a1c6439b88b7105e22b440e887516ae03449a643a9841238d214fc7190e6e22dc41788ad100e084c4a687b707ae30fa024c29d074a012438293f280930a7446b83a511ba1c1414f4025801e0f5c01280490752131438c8737115a22ac403922b15e6447413c93e52b29131638c8737115a201c56f8b2322522bca1d4c067098a003c2e2802500921c6439b88ad103a14941d444c5804a01241be84c50e321cdc4568807110a30345d28ce10ad2578c66e44c58e32131439b4049804a012438c8737115648ac4b28b288093003c0338049017600b412081fd03a6080409d87190e6e22b440e837d1e064aca024c733004a019c0248cd1005a1d0c206c767212d012601280490e322c8c93494ad0aee391c363404980ce009400780490b8a02ec38c8737081a1494674440daa8e49a4715844f2ba9012638c8737115a22140248cda86ab18bc7bf9268804b019c20683550aba0094590455d801e141c1aac40d00ce003c2ae8b21049317149bc853f24e2212412483550ee515760338719001e084c39b837d098b22ac4e48cda881b10342ff8733081a003c2628b20881b019c016800f0aba10342e293790ec214fc424823b0bda17ec30386d90d264f42206c00f00ce2c8438c82130e6e22b466d888510ea1ccc206936d24365332109c5c5042515d62e285270bea139c87c455d813e026cad983148a4b22ac91588b30f061a5ca03822b9e4e1b12068c2792aa9019e00783d70e321cdc455922b001e0344033822b1852157429285b90b5e3062292cf710a4915762d582410b5e4de4a078c3084571c6439b88ad100e4a042b980668193046c064421384824de2033c0d1001e019c109822b0b3a1b1a292c7190e6e22ac42e88b31102345c57b8af50a4a2bfa109c06701a2003c399822b0862084c068806704561ccc007843125ee117638c8737115648ac800845c8863520402a422b81a2192438c8737115a201c1ba92f9250209e409f856d2442013431c863b27ca1c6439b88ad100e4a0497c804b115620441ba83b312821de43ed8e37050d019e2188afb08621574068871900ce1cdc45992f904f215d4115848727ca2cc480c8b588aeb1c6439b88ad100e4a0445592f70aea2d62218c55d01a217842188c45085e4bdc62045e181a21c640338737116e20bc456880725f2253413c85e127ca38dc5ec45e18e321cdc4568807250222ac2bac6330ada47da2aec0d10aba2bec38c8737115a201c97c928104f2196431589a28abb034400785078e6613160f78054886338dc5bf40d1801e034421884c50b5e30aa262c719295910c638c8737115a201c28392811a6a04ec0b985751fb505ce2dc8a2481a3019c21880d102e6131457e417382e615747248b648abb1c642f040d18d4a0344218871900ce1cdc45b882f115648ac156855c81a31a94218800f107e52040688212907f1c64aa38e2a8d4b1c640338737115a201c0b988b7105e1a944a68e4917c51a96218871900ce17863528736886327bc1a7c719143a1cda0b5c16b0761019e1c28066850b033c06d837280cf17841a78067001e1c6439b88ad100e) (ReplayFast.packedGroup 6 0x2cec1fe816f23da008414b805d08760ba4469466f84920f4c1fe83d907ae259c59d88e502c21ee42ed84c523da1664337861b085d19be0b083d907ae1ee48f685990bb61acc320c40503263f022edc5db239d09261e983fd07b20f5c4b38b3b1b66239438783a10492131419bcd9923d909264d082ed0e1e0f4c1ec83d712ce0e8c1ce8b3b07fa09243dc872d02c21244af883371b66197c21885970b1e19c433782d50ef219041ab83631162268c0ee895a934735b434b8a3893431c3c1e983d907ae23944b383a107fa0cdc6d989a11b320ff43dc8f0b16a926861ec896707a61c3c1eb88e507460e7459d83fd04921ee40b08db30b2e19c416a856f02ba54a45aa49938bb62b6454a8a5b068e46f24bbc2d518ae19ea4b3c3d30031165e21885870b2e17624adce1109ea02e401c45698ad2362a495c52716a9242e65781691a9d241e56b869715b10abe56b8ad9159a176c7a4425b84b6550c15745db88aa2b32271cefd0bb510be271842f1ea523961ec83d307ae4fac2ee846291b74baca7486d291af3b1ca8b48d3a6a246aa45ac0571caa47c404748af8116131c72a889f940e093c314489584a200641fe8eb68ea71d4c27846c78032036c06e86c686070c0c56b45db8bb628e2447ca9723d921f65b8952f15dd219616d8be48a1b1434279483f8bba4fac8f647f1840e4b62212cc6b152a2ebc2128cce8fdb2b5c566856714b51f6e90986a48f732a5c3dbc5d923d91eae06e80db001e1aec3bc46c78d761b1a292c031091e14923bcc0a1013e0ff477e8a228d8f027c1fe8a2312de46b4514455d91b63cec2ae41478522051a359d0831e8a12b483f45ada3b616b48f3448580a2177424241e58c860792352c32f06e51a3638f87550fe2231233fcd0f0b7235ca320cfc323a212b48f4463b85b625ba30ec61d066117ee5b9946f12ca2dc22f0c01916bd176e8d591bb05e240ba2d6c49f239d167637d87aa8aeb03a46eb456f81ca034c1b945698d2e36222aec6991ae9155629a84d28a8703ac296848b09a515069ee85e68a4b22843dc872d0a0f401c6df430386062b6219dc45b13a105be19d8430824304840b7430987aa36bc1848f0e86770cec23444e3a73e4c32202c4051ed913162dd85da89633ccc472803889571c7c16f4431886212c425784ab1fc512c67e684b123f1117e2fa862688bb52ac21dc5bb14b510c68fd9219095a3f9a217cdc11ed910960b48ff4880b440425690ea8753085420243859a4615ba1a7d4a51a9e16b4694433b8876121219bc03500460552184c33b1e710c0ea3782df8d2e225214ec25b2a8655fa141c71d238109260308ff7006a05520bec7310b8a05f42a5422b8e86425a0f7c87d0e6d05e643a888526da5064a4541499dd219fa099cf0903520ca445840d189c2076c01c40499e124d7c9e694cf04d2214ca5d8fee804b0d9415f8f590631006600c8025162a003e00783d700320094399800f009203442188cad0e26319c09981ef173104ce012800f0092034400c82410266461463b813b0b721aca068c00f07ae009400c8049001e09040558e191b7a22b4026d185100e3d3a024c0191932009600c800f009a01242e282df004a10945864025809a003c02482df0032034401281490b8a09046e28e19116622ac3c1922b04564f9416382cd05a253f40bc93251a0d05260a4804d001e01242e282df0032034438982510e6e22cc3c18283243e1a5c3508ca884570a740a6c69704564e720a4c04d001e0904024802d230a05340a4932d0492009216fc025009a345c00742838b720a0c62d429d8b7231e2124c7bf0606117c1478038826714e47e940d1809a003c02485c5004a0064399843124e22c32024c38500320344583804902662c5c5858add0e2e07be1a3929c8267003c0688025009a138c024c01901a20094026800f00923ef439d88b31a2e4bdc44090251611012600c80d1161a1d0c012870d009a14fc88a83090e261cdc4558b0b15e22c4c2a8804881a300940268019001e034409987130e6e22cc3c181ef18ba2e3c5b18c8483df1cdc455922b115a221440e80190b5e07bc7248c0318262e6a0f7cbf318d22e2c62f939d029f1a5c2f6868c8267003c02680250e6610c2068c241230a0fdc09d8149029a4cb43df87130e6e22b440380d11e422fda068c5af0aa20cdc3c24025870a013400c802517fa034470c88ad103a322c7c1952881a3009400c8bfd18c601340078c7f0e2e1cdc45688071f762c4412080d118262e52068cf4f230900960078019009a00942e280d1161a49c40998af126b62b72099c02d10ca2c5a068c06701a22fe49ad8b9081a317142fa90f90a7238ac22a9020804b013400c800f01a20094456887526da113c22a94751c55034600c806701a21c5c58540d18032019c39b9269115a201c2bb8f2115e1019e38987b680bf1514852404d801e0f5c02f8019001e1ccc0268b0f0c8231847b881ef192e326c21787e9068e2e4a026c0190e7622b440380670032017c39d88ad100e09e45fd83771e4215b49f2804d192d019e7358bfa80bf003c1eb801900be32545fd95ab26a9017e00c805f161e32545fd8c7d07ee4d5413c813280bf1cec456888510ea2c3c64a862f20921552024c63311a9009639b8717209a4f2200cc00f07ae009400c80ab00be1924024405f8032)))) (q (q (ReplayFast.packedGroup 6 0x4b0c3728caf24fe353a0d0c39b073e1c3c24486730cce3f44918419b803233d4635885b175d05be1cf82c7059a0b441d183d70cf60cf424585b30b8e542c217416782ce05ba043c15107a60f6403982d107fa36cc363839b058e0a5c1458279055e003c387848d0d9612c433d855f0c561a4c04385c10ece4cba0a8c3d307b21b1c039839b058e0b4414b828b074609e4157800f07ae05440cd8019069a1b1c2eb85fb118620745aa88f10342179c0e9887c8343184cadd842e83370f4c1ec800f055e01cc13c828b052e0b44163839b0d8e054416683a307ae00641a683fd23da059e93a94b102c20d1c0d0907882a30f4c00c83d907fa36cc387848d0d9612c433d855f0c561a4c1818087891a3e8426885ed089e1d64775865080e70f4c1ec800f07ae0ff436382e70336021c15c82cb057a05440e885d707ea0e941c381890e0e14e40b38f31099e02c4909833909b61794039805d06761ada0b3c48b0b8e059a0e8c6c7004e175c24485391bdd05461fa83d70e5a12340a583a50e0e0e1c8028f3082970f5c0a8814b0a4a009a043c3d307b2066c2d582e707ea006436382af001e0f5c04383a5074204ec0a8814b112e0b543658079098e130c1a6946f0cf61a4c72c875504ee074401384d703c9074646188c5110a1eeca45890b034d066e17383f507a60f6400c86c707fa003c1eb842505720b24165826f03360e941c3818503120d3418d9275296205840e88347034306847d7419b9b660fd4387814b004e0cdc0c48489069a0c6c2698aa92492066a212c3d307ae0f6417383f50d8e0ff40078087074a05440a586cb074247b493a94b102c20d1c8dd43a187ea0e9444b95110fb609dc7be867a85cf0f4c1ec800f05ce006415785e10b822dcc2fd88c30a722dc434b8178869b241ca3787ec860717045af42e787a60f6400c86c707fa003c1eb82e7073a22ec0c2808705921092043c3d308221e6c90984890d4a1adc04382d485cf0f4c1ec80190d8e0ff4157800f07ae0b9c1d0830305920b2c15e826f069a10962129275296205841a3857320f10d36396848d034a5014268950b09ca3e6c99d834d044214442968608884b539457743038e96118c1818dd3084a2aa445795d4884b0064396848d0cfa3dec2f68b7115de0b6c12443038e960b5419f856f06062aa43d694b12576172a181c48d12ee5012173c3d307b2006436383fd001e0f5c1d282e705720b24165826f066e4cc4181831a866f1cb424695fb09a201844504303a4ea0c0ca5842e7874a0f4c1ec800f07ae0b9c1698dd300320ff4af884a105d20694212831b24ea0c0e0b0834706050c6ea7293f521b50b9e1d283d307b20ff4007865f093a0f5c16a833f0ade4c2ca889309034a0b9c181c01916be1eb4a58840916aa209c29c922b2ad24a2c4e1815485cf462c7df902d235203bc9678f12855f00642b48d8b17ca3294675825ba7523eca124cb7116322dcc31788308337066c0d181991ebd066e7bc819b2159069624689370b4e4f8c819851f1f55061637d848d08ed05be8c5908523723efc8d4803f034a3c4a0b3cfc1228245c48bb90de82c33f146a8415d832e437a007c3d907a622541eb83d30cbe003c02882d305a20b2c0ae83f502c20e941fe84110f36147435d831b231a46ec8b8825b205d05860288053130a023c0679213112e19eca8a8e6d09dd057600782d105a60f5c028815d02c20fcc262935882c30f4c1ec83d7001e0b44165801902ba0ff40b383a5070e10440589213049e06140b08a4282cf0f5c472800f05961d2c0b380571caa023c08592130c4e266c3144167801e05741e983d907ae239416982cb00320ff459d805102ce006402884f50a420c0c2dd87b682cf00641fe8b3b1326312427a900b2a523c2c6dd861b02c3421c86f8191228105761e983d711ca003c16982d10596014402983a1011e035406980d72922484c059867b0cbe057417381611d8e138a0b0d4a12a523ea421d400f855e003c12483f511ca0f5c1ec83d30e1e0ff40b38db302c20cdc1d2816f0b510cde38788e504920fd400782af07a60f641fe8db313f60f5c38386fb070e0cdc2ec84310d6e539c2838c4888633a54a214337911e0e1c37d83f50b3a11a44bf805d2a16152c039416f8e5a0a5c2ec816e855f003c12483d707b20f4c1d1815102963fdc01785251415058627592490401003e12488e507ae0f641e9800f052205840b383f5074a1c0438782af24924612157c3f5074a1c044fd84310b0e176430e848f040202d446e4161801e0a4412483d707b20f4c387839d02a20ff40b387ab1b66225c0b087b90b2e143c48282b904ee23eca50400f84920fd447283d707b20f4c387800f0b1e14841fe81671b660abc2dd83368b1f163c12483d3001e0f5c1ec83fd02ce16b421885db0f721acc2cc86408b1f09241e9800f07ae0f64387839d02a2052c337852107fa059c3638db3055e05842dd87b923da163c44c466f8e1e0ff40b386c71b66225c2cb44c591760e9221dcefd16a1064e7fa81931e5509264b388e507ae0f641e9866f04922cec26284e507fa47b449585d8849319bc1248e1108760a441f9802f074a38cc0a082c900ba539c3cd443b8cde09241e983fd07b20f5c4b3843b0bb219c48438fc116aa064c2ca90de8ce328bc483871f0fd910ee1e983d907ae) (q (ReplayFast.packedGroup 6 0x3d5a28ccff10f4a0bd48384269a7f2309a068d35f01763c2444e826903fe0a4c06844198bee137c20c447b84fe11ea283d45f16a9138e12080bb299e43e42f181fc89ab21642bc446d9d8e11b427944d3813e026c18a400584f204ec002412d8e021bcc91e40898d2e04b2018c01d00620222268c0e501ce1afa266c2411c75131600783e0897711a47fb9442884b02ec1fb9185084a07f2258c0190943003c17342df859219e2084c69712ca0b7c08488c28887124c426851b0edd1096094953685cf0cdc17383f101760d84741935f04f20b5c70c88ad10ea4d340558845027607fc0e98875103a4d3481a80aa86cf02c44278f67299d0cce010814085cf110c17383db06650b9e22182e706ce109439d848f8d2e22b443a936d089e22cc3c1888529164ab4362436786ce311210dc2230436277a244c6f51ded0b9e19b84430ec60fc439992a907b60b9c2ee8f1b1e321d3a1b3d35b17b90cce3998a5126b608762de8a6683a3091c05d9499043a251c1b385e326be0f5419981d088ef02ec12383f107b654e47414443866e192422185ab00ee14e44334443866e091c1f884430e76118e456844d900e20742184443866e192438980ab2a8e38ac21dc5390fca1dba207c247229e14fc1b6840f1b2a0f52218cf21096e27c2212c0ab26b62f6a1ebcee90bea3e9478543c3867e1ec219bc33700310e8613c8442866f003c70c83d707860fbc45989c707420cdc5ae43a187de0da41c388f6866f0f5c1e183ef1c3222cc4e388ad100e0cdc1ed83a0866f0fbc1b4853f066d0f661bb89c887af003c0558e19115a201c58a928107b64b721e1c3c3001e3864455922b0e260f5c575896515d90f0e00783c323490f5e70c88ad103a4d6c055885b15e10f0e29f83c30d26103a1e1c53f1c3222b40bc80ab26b62baa1d0cb03162e1ed4940439f8d26180a1cdca19263621ca1c5d22b102215fa1c4c2d71f310e1e34988e8852f149c8d98296869b2dd40b48b7a80bf173c02f40c58c8a0312092c765190d033e0358124815b033c056433d801e449219dc49d1a790ce61c4838a866f386c34988f686371a4c40c40a98a1602a2181ce6127710b9e39993e726b61f3a157c3f12a9108ae1fb822a854302d48d142998a32171a14bc7310d9216544ea40c587120312148c41f0e9d0a2e10e80ea84ef1d94aa442618f7e23ca124cde71c2a09820f2d25d0d390226234808883a314c427841a5916a0b520d0c85f0b19066ea5a869e830b21946c44075844e01d20b7c0391142049c2d141678f4a418a0a8c5af0b72340a0a3d5d1255a1e8a096c6c5021314840bc401b899a13b2007c3c3025a006c00781090d4504b61e983d9001e006c14c80190cb21c14146810907fa0ba40a38b2f0259051e14c82a10136234c4b7412d87a60f6400d83fd07ae3ff441f401b825a0f4c1fe800f07b2059c0a3801b02a22d520a3c12d07a60ff4007814702a31d8479f8db30a7e567a0a3c3d902ce2c640b7815107b2059c5b8894b129e2bbc0a38b6682df05440b383d707b2296c48c8a83122a0df438f8ad70fda216c16d86a90d4e207c40e94e1102a20a41a283b10fe2102a0b3c00f025a05440aad313044e25ec45f4151825a003c1ec83d312ce054400d8cd882a30f4c1ec896719d62ebc635837d025a003c67a862f05b6395c9a3412d825a0f4c1ec8019001e0f5c6be8c9d13fe35cc5628a030e3e0df40a38bdf2b820b5c91194e11c7a207c411881d0d521a9c40a88cb105249fc1d8928b08160594713414786fa1c7c42d82db103e208ca708e3d102a232c1a283410d4e49fc1d8928b02ca5112096c3d307b2006467140878332102a039d38b1311003e1e983fd07b200640398109001d01ceb048072801f003c1e9801907b258241fe807384a247ba007c00f07a60f64039812d0f56021c1f98291028e02cc78481a9017614e4a67802100660ae416983571886575433d8e1d097649ac37c95dd0a85021e1ec83d3025a01cc1eb83fd010e1c3c3b385d715523b6c91e414ba64634ea096c073052204b445d814b11821e6a0a5c14b07a60f6409687050df61c1c00780730bc20ff424484bb2baa4cfc05c886882970f4c1ec812d0e0a1bec00785e102961e6c9e382cb0aa9052e1e983d9025a0e7400780730bc2122414885392ad24cfc46e412d87ae01cc14883f3074a0f4c1ec800f0bc224240a5812d02a20f641eb83f3052224241e980190a723aac0a082d305920d5c02c84cf0cf6234427486bb0f222d520a8c3f3074a17841fe8ee1097e12ec19884ed2baa184493580592a820552096c3d307b20f5c00c800f00e60a441f989090296178429c8eab2ad20504169815511a2135409684e90bd62d520a5c5e100322d9c16b932305d653bc1ab91790cf60b5426189870c4617b4124408780e60fcc148800f07b20f4c396848d280605441d280870f56052a0a8c48d0e5a0f5c38383870f36401c7984087801e01cc14883f3010e170424688f907b20f4c3b3872d07ae19f433d870301624c2422695d313cd021e246872d28060f5c0d2818526660e94250833680e70f4c00c800f07b20f5c157807307fa1b1c0a88087069a0f4c1ec83d7093a197c1d182d1059a0b1ca86816728de36cc13c80190bae14e40b786930eaa230c46288cb10ea207440a882f03360684267844f0ca2) (ReplayFast.packedGroup 6 0x36d437b814103da003c0f0848587be0f3400c82fe83c30a3c0ab94170baa49ec84f87b52b5a1b4497287e90d2a0cfc90f8b31238a078424246cb8f6a1b44ad6898b25c91b260c7807c8d8f1c343a786b38dfa36d2351c4df06c5050605d83f7052a0a3c0a044499f264aaa15ac2b502763c8440288071c4620a422488bc856b02ec1fb918503fe089c15a43d79c9a27c413c881d062220a494d4387a976157a0e3c6b3070e33c41eb833f038e530c16b8d7916da4d7c5f583470f6236420e3c3d7067e0e3c1c38cf11af22db40e38beb291e0d1c6c28d911d7201520e3c1c707af0e1c67884090fde20a440e88bd05ae09e45b681a917d60b6c6c743a181760e844148807103a3c847d689f08743102c2048227067e414c78481d320b50e1e35183870e1a0fbc6b382771af10e1e6c28d8f0c5e0e1c26b83a11b22363c1e38cab06fa1a8c38f89651186148c5b68d671af2153c0e885e487431acc6c786c7110e0f1c655837d07421a8c1b491be874336143518d2508aa23a4349917f074250ca1c3cd851b1e1a8c1eb8d910d8e221c1c3948a8d8f1acc1b883c7195651041ed8ad287af36146bc86c11b1e0f1c6b386c910861b1c9b785511a4a352c2fa85c11cf20f5a364cd8f110e5824a4546c78c5e32ac1be944a8d472db435186b28d6f0df442d881f102a49fa351cd7917d61a8c4028e2317d614646c746a38d4636141e3912919551ace0078c528d470fc438682771acd14661bb950e89334dec25886d0880b003c05541398e061c1409c4189874e05a40c7849d0a321264a46849729d200d40c484048a33063c87a897126ae20e48a99093033a3f5a0c9d29f0b9a30e429c819a82cf064c28c816684c732c41738ca2843b08747c8935b14a107de0fb8cbf07a6309459c83f104c634ac70c88ad103a201c38980e3154608fc21841f783ee098c69588191a4e098c6958693080e348c9cc801883ef098c6958b39001e07da34fc2db077f3e7479042639a2a2ce43ae83bf1a3a0f3c63c871f06fa1a7c00a83dd197e1a8c3598aa30e2217b42a8826304e91ace0b4927f220e20542f6882b14111a8e1df8d1d079e31e434f801506fa1c7c2e88aa324fe154440982630a451a7e385875d0b86342c337c743170a1d3a328d29f0029104638f83af29964a2a1dfc3cf08220efc00a4411882231e40078c2507be2a8c0b4910f0f0e232c1c28fb288234f941df800f184a31e413c911d100a20441ba801507be49fc55143bfa53e34520fbcd1d184a4d6c5de81f7045709e4a5f41f78e6606a416b891c802b0efc2088cb303ee33f400a822b23b209e4328422b882232cc00a87630cdd005600a8cff1a061a641158bb11a0218cc1bb82db268d19ce1288f248457104465986730ebe07dc67e8b2d045633e2339cd031a0a00544808cfe8cdf07dc0f68cfc8ccf0b6c9bf8f2088230054a06837708223dd43aa82791186232c40e882f07ca102459682d7067e0bbc46c8bb08823005467f86a11a0107de00a8cff138a2704a0681f7082234143378d030eb6199c13f86719eea47fc3f74667802a33fca06866f1a06199c5d8466f86ee18b430f88c310ea148c2b5864c8ccf27044e2801519fe50340fb84111a0a0f3c7c38c6d0d264a147d982791186232c40e882f2aaa0fdc5964411a6263e649ad8819117e4a7407e8209064a1a6483741f78c9232cc0d5c3dd078e0292053d589014d0056333801507ba32ca00ac6670ce2104468181f719fa06ac349865f138a270400a83bf801e306200acfb3119620bc46288151186201c94283752502443c204840b04fa0a049369265040e0efc08c83430f5e00543b6466783561a4c40c8d04882310441b287b119f510460fb8cfd03561a4c5d8800f183209fc208928518d910465d8800f183207dc67e935b079e34120fbc5550c7a36d463681ab0e3e34043498bb11b2e216a0d5c00f183207dc68281ab082233f49cc92f918d91046680862f1b7106ae0fb8d051a0209e49f28cfd0e2649a468293e519fa113c25882bf0e5e4abc33c867b08221bbc76381ab09d907de680800f1832197c3338cfd0c5e19bc68186970ce60a041e78c6d06ea1c7ca0786411c7a230c7898807110a148c3ef9281291610e408f81f68ce7003c60c92850ce30f3c636466f8cce33f40078c191f0e2ec413f86508ccf1c9c0078c190c7a4bdc9cc8679176231b4152837524da204c403911d04f209fc9f28cfc8ca32ec4a788d008c831c7c80783ae8c772d2426e8b2a826b1c24135813510a5187607d80f72279184618f8dea86d74bbc1b54609840207f4094938c802f005c267447787a611da2fdc46100a9067e13f819e8bc709fc7e745db8eca425a2e5c91f092506e613f837722fd067e0078c04832b541482081b9032a067c7aa41b9a08206e47a044998932125c06b95c684d309a4aad8475156516ce1b08f688b5b559452d45a98a3e39422d3c033003e0a8a2cec7b50d3256b22cbc63b14451656272951a872f4a0c1cb458f81761094a9c93cd016614322c3c425279915fe2f6926e8ad31454a74948d09d915867b8853910c611847ca455f851a373c6e2803882ef0a346e78dc502ed053e94888ad110a20740a7452d89c214b20a7c14f2785155631e8dc52a7d152e6688347179914c6464948d0cad14b62b094f72a321792292cf492b9e))) (q (ReplayFast.packedGroup 6 0x182c0ff87290255038601680bb07ee07642a4905303fe3ec411a94bb2a6d034601680bb1252003c1fb852f01a203940ec854920a607fc7d882351fbe52ec03f81590352008417540d18a5e14f41b1935f1e120b84068859508b6076c03f40d19e120a4c478814107ee1d0c385889d01a21384225807f03b604ac3948540802300b405d892907ee1c2c00880e110ae5464a5d81330a1a14b403f80b2826702ec0a083f70e8613942f286f90e0e4b041998e0081c305041fb93cd299e1f4c21e84df00fe11a425d81a91e1202cc4bf82111bc50046016814112521d0c38585490ab63b3c394836326be3c2413988b1052603542a693cd0fa6004205ac727001e00b41fb870b125202d499180e10e06191432195ff02960354074813301ca182c24683df04aa163a099c743297601fc09940e18cf219f428e88fa816b24a41e7800f005a02d4a5d80e12b322542070c02d079e02d4a5d89290e4e1c2c13680e10526273a070c1a9005902d607080b504db0a2496f40b592521c9c385826d0c8609c40ed81d9007201fc05a831306ae0d8c26d851b059219ea138c70307ee414c2f5935f042e1a8a136c3f70e861c244798529016a0a4c4bf8be92bca0c4c15082172bf903864948727001e0fdc3a1870b0e0a09b41c681db02560382136c7050e4e00841448271280619e42d480b124260d8c30582d5091a0f7c04741ed979a33440f68261856a00b20f0c62f1c7a1b849a3412f818e0cbc1b340c79e121e249af40b98e161d6c05c80c7005a04bc3a181e103db003c61a41e1805a04bc3a182b519a1031eaa48bcc817302e4349802d07ee0fd45bf80c717ae0f3c5c98163979a3ecc46188c517b62074442862f2916397c437944c82932f342f5958f17b502de05b846709e5031e05c8693005a0fdc1fa8b7f179a2e943ad870b079e0a345c980c7067e1b6c1ad81179b9e197432c84e50e061c1437b85eb04da076c13040c7879e465c5c940b9805a0fdc1fa8b7f179a2e9405c8bd721fe4dc419f83cf172620dc20482791052197432c881d09ca1c0c22b8e5e817300b41fb80b9079e2e4a05cc02d07ee2e9438f80b9272e0cfc9b840b9805a0fdc1fa8b7f14da19240188bcd21524dc4299833f08124eac3f794e1105220ac2f6827d064a201c40e88e11e42397c10194f30236153c1c8862f289900b605c80c716ae0cdc5af802d0d26045c5ae81491f0e2b9a0a4c0b9018e2d5c19b8b5f022e2d745a58743130600b43498b0f234a2c845ad9371067e102414f8828822f499c016cb4b0e8602e40638b57066e2d7c0168b21161e2d6c8048ae7018b1c7c2b3402d818e2d5c5ad862f01722c3c7d988c3118a045c40e8ae702920fcc0168afb167e0dd4a2683e703a603120a4c0b9161e3ecc08b8ae70e3e031c5ab8b5b1c7a0b5c0078afb250a4e5c13c903e822f230c40380c716ae02e45879129022d031e05c8b0f0e3e2d2c3a180c702922d7c8048ae702c61d54461881d10b62d6a0b1c0c70d262d6c34b911916b905260a48b5d06364464063414981722c3c38f8f8d12ca2d6a063c0b90bc22c84063874b001e07841fc40c781722c3c0078afb0e3e2d2c494874313062d742af80c716b2187c34c88c3118a4a149cb8807102a09e419f83472502443c32c8ae70276057c12881390622399c8f740c781722c3c97b93e515ce09e41a38836818b02e458787251696153c37185570ab217ac5ad84d70d12221c4458371102a20bc41180b9161e0dd41f78b21223a397c94088cd0766102c140827d27f63bc205ccb5b16961d0c06381ed13062d7c05c8ae705b63e6408b40b9851e2d5c5ad862f16961d0c06381ed13062d7c6dc8279018a052405c8fb4818b0a3c5ab8b4b0e86031c0f6898316be1c4c934844f1c3222ac91588b3110222b4442862f018a2d647f086a107120a9476e868a818b00cc31787430582031416b8fd90d16135c34984ed285614ec29986f10ab60ada0a4cb4b03da24e40a48743018e260c5af8e19115648ac4568885103a22cc38988f107122d640b1846f2a4e2d2c2f3954103a60e941f3837715f50e2665b929482c72d2c0f6893902920a3c5ab80c70e5e23cc3a4836502c50a3e5a5874303da24e43868b5b07122d649b3863d1b8a0a3c23388f110590e265a58743018e07b44c18b5f04d31a8440c41ed878e0f3c0638b4b0e8607b42068b5683db0f3c5af80c7001e2bec9ad935515ce09e40f6833f07120c420f6c3cf16be2d74a0d8b5a818f031c08bc00f15f5031e08b8b5903da2b9c0168b3f0e420ddc3a580c316ae0f3c5af8f030aee031a0f6c38f03da101c17683f883db0f1c590411783da2c841f7811704d22d5c1e58b5f06634384a5f426995ce4d6c1ee8b5e83db1d2c5a5874303da2b9c19883cf25ee2d5c016826916b60f3c5af8e1903da2b9c97b8b570e96561c2478b5c84d32bec5af8b3127ae1cec82183cd115a405c97241ed880e0bb400783f8822f0fb41f88afa81871acc0a0870d001e4bdc0f682950966498c363848501860f3c128800f07fa055c08b859d23dd045e1fe9086818705040ab865d005a523417686490bb22a5c9049187213e01bc13489230d961ed4ad692e5009618dc04b825d0f460a1c08b843501851216363870d0d66498c24245d5879a00620f0c2950cba4bdc25986c7005a523438686b324c6) (q (ReplayFast.packedGroup 6 0x52e5618d7e8257003c0ab4117801e056203fc069041213f4340888d1bbd00b67048e070e9d009e31780bb26c614842924011846a045c095817702960044016885b022e0b6ca7080271046232c19f875b00fe1b520a5c117029504ae0078c44804f05dc1d38027003204aa016c117046a05dc1d38027003200b46ab8d7b015635f43a1875b265d045e08b8177004e004411f821b2862336a11fc23f022e05dc1d38027003200441218d571afa35bc944827f106e398c9424243847e045c0bb83a7004e0064008885b05b6207c41194e106e2232c19f91291aa635cc9448e5d1f6508fe08b8235002235eca8e8d70822f08d400881171ab235eca7880e104f24f946bb4117805a00440bb8027022e334410d892910b6208c465928b0bda0e1a08bc027005a00441768177074e0ff43868019051a0ba411f8d571afa4a24494855f297617b4a1b93ab04f20cfc08b81b4847f216c16d881f29c20dc419f8e6b04f20bd4243865d203a0154275875b0db508d6121817706fa00440f6821a8297003c0a54177846a05dc0078bfb002253c464c423582ee003c5fd823f046a004413c827f27ca325211fc177001e2fec64480e1193108d664b817782ee003c11a823f188a09546bb80e11af509560078c45002235eca78827904fe4f946b8423f802208d400780270486086c0a5823f04aa0f3c671935b029e336c7b894cc84ab009c66e423f802208d4121800f04360b6c32f898b079e08fa121c011068e003c20488272456187c12180ab05b62594370814884871024414881d00221fbc45e827904fe0b6c6b793e51ae908d66ac8235079e356a11ac02700220bb42a5800f186a4e4c9ad86930d32354c9cc8d548437009c66f4177846a0f3c007817704aa090a0bbc00f1252009c00882ed005a01546e2828d1b9e05dc09985fb0abe14ec24393ef067200e40ed94bb09ea1bdc26f81370e9653140938e0d077a086ca8093150dad09560088255188e0ddc9ae8d7c84ab00443898e1926b622ac45b814b245620bc85d84090d260cfc36b80ab0a76551c60e4243804e004466d8d73187e3e5c2b98c12847f071c0708c46846b0f3c008802d1ab6003c61a935b1aa601542438d5704f253c210ec27f08fe28620a5c027181903163918699272d009e1e3802710320312013c0c5004e1d8c250821d02963dc41e98235015632647c08ef8846b009c3b18011018a1a5c18b8c9a829735c434b8d6e804f0314250802d004e0044399874307e2425c64a814b0d2635bc34b885b1ae2388c8a188ab0cfe4a4210ec02d004e08d406287431f0a3e3c00882ed0e660f6c10e873b115a0f1c40e84a1192a216c6b74235818a157440c422986fa02ac0f6c2db0291052e00880c52176230c14f8d6e818b03141ee812a818b00b40138743018a3e3c0a58d7f1afa00440ecc2db06ee05220a5c02d004e1d0c38683f113ed031606283dd1ae5052634b83e5268e208c36e88cb12c903160138743005a0fc475d80c5002209fc4998d7d00220fec6bf40c5805a0fc401387431d7644640088d7d0d2603141e38c9c804f003c61a8011004e0f746ad81491aaa4f949ad8d528293003c61a83dd1ab6009c00891fd1aa647644808d58804f009c1ee8d5a804f09e400794bf186900460a58027002200b40ec85b30292356c2508d52804f07640a4801103da128464e871f1afa009c0e98e5f1046232c3aa89650d2623a46bf4027829232744948743005a076405d801107e2414c12181ff046e04ec11a822901d20d6474d935f05c23c2427082d704f2009c6238397244508a6467858b299d07b6008802d03b216cc0a48d73192a1c4c0f68f910e6a22b440e8228846b004401685e7084e48ea114c74307e203d42f692231cbe0b5c0e9935f20a6179c378842083db0524008802d03b216cc6b9800f047e461409d9159187d07660a48163802200b45e68bdf0e86052c2508bd71f1e2f746cf8bda82970f1c008414987ba004205ac1ff05ae3faa008c011016a052405a814b005a058c3898e19115a21d4442835519bd058e05a802d00cb0fdc70c9313115a22dc113881d105e414c0328408829700b40a08cdb04c2003c61f4065867e074c032935e8293338c007802d07ee0e84623412b801e311a01cc8f1297200e205ac01117be2e9409580b5262504ce7b880548257004445f8bde816b02d40078b7f17b62f34494802d0bda1d44a5d8bdf0abe08a45eb40b5979a003c5bf8bdb01c22f6411380b481c30ddc38d86a10c664bf4461881d0a4627c42a792b48173230c40385230ada3c8205ac0b521762f7a05ac00f16fe2f3449488c3118a201c40e888513e2074c05c855b016a034638e8713179502e60078b7f005a2f342f385eb02922f5c31e86590cae09e44d993d4816b2f340078b7f06ee153c2b188770c5e157c5eb40499186089c2264011802202e40f6804917b200b45ed80b517ae3cbc2af81db0ac652ec2f585ed09ae496205ac01117b602e41e78b93001e2dfc05a8bdc80930f3c008802d03da003c5bf837701722f745d28b9300922f5c5ed80b58d2e058a03fc6931f65012639387430e163cbc9f2855f0c7a4d9c13c81db0ac652ec09588090bd6089c9ea401183da02e449480b5001e00b41fb87430e16050405d801101a21dd49e694cf09be03841b18f09051201fc024864703b6) (ReplayFast.packedGroup 6 0x1d6c0d286930d421b5454f82cd27c9069638f8375250a3ecc9cb8279118a0cfc32e88152bf206921f0c0c50c5e003c006802507c207dc1f583eda81e0dd438f892f11850f861f6827907c2031401283cf06ca3e1c53a86930e3e38f416b88d914650fb61f0800f001a00941f681f7079e3e1c7828a7487db003c00680250d2e4a141f5c3cf14e90f86062800f001a5474525412587ba009609283e103ee04cc5198aa5018a386431784b11b724d6c459827914960fdc1b2802511ee1a8454f43e19b3e2a9215bd5270c49084637882b6833f08440cf43a58e8611220c9d46703250e5e21f8468870f3dc42aa4385816e3162136c22104d90d9e0a08916856f1bfc15b435f893a11720b5c72502d503d607a82db2a5e17b4a8781d3292617a21adc40b250e1a721acc719253906ae0d583318662031219cccc1068e2efa198c3cf06720cc4099838510310ce60998b3b03ee0ddc0a08bbf03da34a20d5c0c51b8a06ac63d8011253e31bcb098c7501c231da199c3f11d7506ae3868b09002231bc3a18d130031031619c81ab1972031468f8713297e3e6494e827905ae0cfc1778b3311b22eda062c1ab197203141e78c7307fa1c7c008875b066614fc85482890db50cce7708982818b031465c833318e60d641e58d1e86b31c4c1998c73018a32e41e98c1f01c60f2454e4333818a32e41d38e2b07ba347a062c333002202946398b3306fa07dc1ac87271a32187c06288c311960d1c0078807105e2edc4a68c1e86b34a7c00a875d18e649ec00785d1183e0dac54e4339801e307a199cd1b03ee1a5c40c83cf1a3d0cbe39183178d3251c2188c3fb01550be60e995c2827b100c09e893085d74eec45c88728547371c150cefb09463bb2133ca5b02862e220f9c5b50af1067e0f38266826f067c5ce4125801e0032022d2f90019006e94f8010801b00345378137001a29bc0f98a630022006c530812514d211544b98a6b0e4e1d74022927a824b07cc0088a63003629840928a6b08ea003453786990a620944907401ba8ce14e461c85cd14d617b41508a69090e1184168801a854300345378f47118621d488b93bb08d651ea10bc75d002107ce0f9870b145a00442e1875d0cde29920f9c00d14de04de0398a70801b04dc008800d054629c209bca690267005c00841259b8a584a022c00d14e21d7438585cd14c228b422a8a650e8648f452280ab0d2e011205ec227276900362588a6714ca0f1c0068a5e810b1a5c05540739b3e02aa02ac00f184d005e0399379229e14fc3b08017253e43fc8cf851f05421afa00bc53f00e61d8404280550bf604cc9938017090d021604293e50a7e1d8409282eb0bfe373c05e4125810a01cc3b0853f229e4f942788517026d0216039914f0bda14fc9a7870d0ec207cc3a3812509e23fe43b9843d010a145c32a806308be31c43d88137067e0d7c41680190c75049629f8761024907ce039914f0a7e1c343b088a70ee604963bf86da80e71d84092861b0db60b3403941258ec2212430b934f11dd034e1638da880e71c343b093e500e6460432c85d10c36184c37e86db024a034c4b5813681a701cc32c86fd0ec246044c1929f0c36085c2e8897121fe4f940f981e90272034c2af4217879e01ce10b853f00e607347dc42178a7e4f943b0860101a623ba039c53f0ec21b4c039865d042e043c9f284d10bf6093a10bc36d00e701cc3b08415083e3b8484b40d381b6037435f40738ec21b549f28eb900aa01cc268824e801b4c4c1138819117e17b48a780ab0d2e003204ec0e701a6039410b809d08e106c60d88e2c85d7041ca9a419f833e3292174c8e10f610b9e29f801084bf1d8400840278d2e009a0f5c00f180505f619784790d75054e0288608823b1c8423e89da816f30ec006c00d0b7231142de85af03ee29bc6188fc902fa0062006cb030e7622b4442881d0156054c0a08b8705b6003461880b709ae1a3c37283eb2c1a311205bc52700210036055815302822e1c16d873b115a221440e87f50e861c342a88c451a2630540f584d7016e113c3c292b10e2e154439d88b7105e22b440e88ab01561414341877d023a03d498984092a5e1aa42f880fd001907ae34786e507c902de0a08b87132202dc27980a305f209e432d93d30c7e00e20a9c98d131e312c0a98c310b5e154438b857d115a22ac43a8885160602ac094862f269a0d5422c84530efa2e1c12f82db13320e0c423868e82ff0f1c25841539896311425881530b7a29bc0be8c3a82a7312c622817f03ee054c6288c3b0a4e135c6e180aa82ff16e439d88ad10ea4dbc0554153988a312c0a983c705cd054e2e08153091a1ccc4c883e1135a05fc23785392ad1054e9a2844f0e2604a693480aa80b3016409481eb02a50a8e15183cf14b90b8629f817885830b6c0f042a3a53e298c39287b1067e1804349939706da297a150c63d0cae3d2c35840178db60b3c32b9425088e005a14fcb4908ea2cea05ac3f7017602d40d441ef8e2a07bc3354293806e008c151428f81f2484402091ca85130cfc349939682bb3f040ae914084e718cc350825484e31c749cb426d8b36515a130c5d715523c6212ac2db06fa4d1a121ce2101dd08fe06a832f0f8508d63cb84d88437164c2e941ad8a72004208bc12700a606b408b41c5838a0eaa0bbc3751d0e4a020acc2f500f9))))) (q (q (q (ReplayFast.packedGroup 6 0xe60078c2703ba2cec01a801f0066275c1fb80bb0742076ca5d803903fa33040e885171f6107764eb8ecf03ba181c23cc7b10021119e9f281c6861f531c73b428b8516154a0a8c30f1a7e05440a08b42861f119c0e38e19115a201c0078c2d02a211e41b28b43061e3c2223ccd491686003c61684791992119c0e3935504f2386445b882f11661e0c456880710ea04f40a8446782a234dc5a18d2f07ee1d0c7e544539f664a2c2858375105e203c3c384090816447493680fd0412114a0a8c1511a7e119c0078c2d178a0f3c6408479199211f4894446782a234fc5e281c7001e4d6c6164151978a05442338aad08f233240078c2d079e3204a20847d900a201c915882908d1119e5e283df02a3071c233815088f30f740e3847902fe34fa23cc1c7001e30b42338bc505ee34da234c9dd2516102c7d9850b081203f4104832108b1119ea5f8279090e00542dc8b430e1a004469787431a26304c66444618e361a64316887911022864308866a88bf1bdc9f7445d936a4472048c09125b1116e04892b881ff024407f445981225112067c091019d115e048877688a702449e5444b812236b2224c0910ef5111e0489386887f024498e42b181220ac221ec0910ed110de0488744819b0244066425981220962215c0912631109e048877088430244452441f81223bca170c0911145045608a818f05c210340078e19115a221440e80ab2a762de450780f51835103638980e285c3103400782e104fe107c5dd836506ce2cda20fc40d04fe09a46198bb885c3386445680ab18421a84170440d831e003ca5f8a0f0e2648cc055411584f2003c8b68875022a0c1a201c60f00210fee13f8ea322390fce2a884d487db30ec5e9935b1abd0fae113852127690f162c8941e85e30bc417982f51d490bc673982f11ce90ede3a4874d085639c21d2d42102ad0e8e0de84bf0b320e9401a83b70e16176210fce7f0746087a1d2c4bf0b324e121a7c1bd2a150b8e373928c851714441454291a21a0434ae3422582521dbc12383f10eca089409d820109ce48ec2f28d6c844b1dbc12383f1078e3c8465888051ada388c21b81fd09ce17a204bc71f1b39024e0088093012e2a5456b800f001a290c1718a5b044a54745664225812e2a5452183f10eca1c34aa48abc8127025c54a8225001e290c1f7824701250896007822514b62b3456b951d00190896148834f100a388c0078225001e00341bb8ad72a1e296a1a7c279001e39ac006429184f2003c0068f3d012e2a5414882f787de1acc2ed4291801e003452d881f0a322b5a112c1410da102d609d80b4812f003c006809714b6089456c81330b5a53c456b422594b6003c006837703da2b5a024c04928d5025e007800d056a290a04ac4c526ca0a42049c0bb2a71024689d88ad1c3202440498927079e0892049c091001e24841f6892d012a246c049809705ee0d3c75f911c869f0d1c4a4827f026624ea17bc091012a246c0078921044a024c04b82f70fee0dc4a2083df11c502666198010812b024404a8099012e251486c8821111240ac348893b12824f94aa682791d122482112c94f012302443f98e2321b10246048822512da00441f689bd0126025c81b8a27002e28443fd834e844b02441f5882111120504508902b14410246008870b0eba024491e80990126025c3a182250176376c1d28de881230fb4007875d07f60f144ba895301220fcc4c74091812223f21e2c3df07890fee2e88095012e0f144ba895307e6263c00b898107d2208444487e087e702540498097206e1fcc71183e8878b0fcc0a183c487e7024c04b88f511d6233441087f90ff640dc481801712250e967f783a487db0f744a78a21001e26541f68a112056222c41188cc87db05044b68a21001e26541f6880507b60f1c48c944113550fb604a8e232aad0fae466834e878b43b4466434f801e2652189c5c1002108de11b91a6861b25c4a11862486070c0c894424b9cc24eea0b9ca2f02862bc20a8c00f185905364d783128253003c1c240778b5600442dc85af002a14e403b8461061a218a03bc0770b5e16e400a80110b5605445da8d411c32520445988ab1f6e1e0c915814c80ef16ac00881510b5e16e400a853900ee00642b88173295e52cc26683c50e261d2c094932909c62f1a0b9c01102e62a9ca518d170b5e34b20b9d4af0b5e34c20a8c73307d60d3c1f5801102e6386445688b30f06092c0448150849716ac3f2884882e70fac00885ab0e662a5c0b98713002e05441f680190eca3fb412585210afe18921f6c733079a2a5a1f5c5af07d62d04a578b4487d716ac008846110c614e4186cf710a2a132a183d34d015508c61ba8ee52501067e0cf81e712d503c675c854528ce1734169819b1f71011e02383dd079e0ff2023c3eb253e1c2c3ae83cf1dc21d3c0238fc100fa40bc183830d046246ac8dd91712a9e1e2c70f92110c5e04241f6871d14ed011e3ae870b079e3b843a7802500a20b441698839059611b48b891db237640bc86f918d008e080c10380f122810fae1f5929f14990fae01284550aa20ddc38e850914ad0f86619929f149a1c743d88601067e1a4c1ee9397149100960128aa0834b3f2c00841258c561962012c00f001a0f8432481ab004a07dc34b928504f2196431583ec804b0f84324800f001a06ac0928a85004a) (q (ReplayFast.packedGroup 6 0xafc1e6824f28fe03ac248867c8063004c15f903d006200443a4862901ba189a018c70d00621bbc375889281bb004c15f86ef0dd6164c33e4013802603062098ede81431c2c12880dc80271c2c05080130182039c92580ddac123c8a060d3151dbd0286009870d0e1e094479180a105fa0ca474280c1018a12c41d386a1015609fc16483c705a63a846e383271bd61f7c3cc860d1bda0c0406f40c58d423a2a060c2511e461c3406080dd1b01030617e8e8506520b5c2588e19115a22cc45b8875110a1e0c41780c126da3f6422784d709e60c0408383c706e5030640388750e1e02ac6c6827f17ce2da41b0813d19d9028600982511e46028419f870d0e1e3ad406080c5015636046c6935b0e26534c5f3852116d206a41da93cc818b1c3406280dd8d2e360a062c70f018a1a1470c88ad10ea193c13c936d089e22146d087dd26b61ff2062c69716d503063508eb50e1a3a2c70c88ad10ea037407680c11d9e0312076c4b10e1e02ac9ad83a71d6a0cac1248ea0818303ac06081071bd9037606985490189034e34c8b6e81830c9407580ed01822862062c6991ad1028604f80a101b6037499e8eb51e0e1ae4791868713d1004e169801300730b347424013859200e41b6836f06ba1bcc3a687490e1e1bc473883a71d42371c0628f190ae600b40ab947f01a655bc74880132b79034e78c86cf1f463c8c734832701ee068c6d540c586da00e4164870b1ce23a840368dc7074e15ec06286cf1e460c9c6f587e717da20ec06985dd0c1e186c78f8e690a16082407b842a81a7127425f84831df50316748831300a900e61b680390d9e0312012c01900490316300801080730f341b78019004a3a4402a85c9007255ba02ac0152b16371c788869b095a3bb201cc17b04061d248cf857b0dd61bc424e85c920ae559c1fe828b1c7236c476c8e170c3a0482012c3650e1a1c2c387910b29a23a1200dc74d055a0a1200ac00f00aa006c01c872700221d740fe929f24f600542e88025079e034c062821703ee1c740d5837725de204c461927f12ca31da10bc01100721744012929f002a1c740d5875d0ce209fc23c8365171a2564105c14303a107f601c83df00720f3c01281ab06ee316c0088039253e0dac00a401b803632ec0d5803903fa31d41e8802502862cd41df801b056a2ee416d8d2083fb006c65d81ab0e3e006c4e6803900221d7411b8025028651040e88175100a0054113922b0b860ada0e8c375072a201c026c829009a102a069c0390e4e004494f93e501a64d9a0d5c011007219442a881d117ea1c7c11b80250d3a204c3c3881d2b42232c9118fb30d0a02aa026c8131052230c936927f02d610249458fb3064e03f42f780908093160c225401b8036012400783548037012410e801b026607dc30f88c31196003c40e882f16f207f414a955507ee2bd200dc37d0092087438d8039018a013400d8015001e0f7c5bc80251f0e05a434983b129964bf2026c62d0e3607dc30f88c32b4215ac175401b803600e2024c21d007201240268133018a0f7c01283390c5a0dd438d869d02d2204c3c39107100e2074ad088cb0be2447445e855925fa09f419286a1072101360248375043a1c6c0fb86990c3e025c46188c5100e20744428815223a3c8445e83b3075e0ec4025811b04ba0aac105908f07221f143199361084e10e4ad04049843a01240fb81ab00721c6c1e783dd1f0e316c349946b25fa089c461804d161106ae1bf80388093087410b8b8d03562e7c570803900920cca0d5c3310355012601c874700920f2c5cf42178d321b0432f80390e16085c1cd83f70ce61d3a1cdc1d11611085e10b803880931a6438d8048866318b434c92fd093645947e388c5118e03f423088710fce1e9c428957c843b0e6c198821d03550e6e007833106ab07445fa433186aa0cc4062862d001e1c6c01c83dd180e44a41ba880b100a1df443c856b0bc50d560078331018a18b41fd835506cf1a8405543558662031438d8fb3272e0e6c46182ef103a488a198c71b026607dc34c9471026607dc19887871196187a198c03903fa08dc01283310673006c00a433186ea49fa11bc3df007107f601c800f07ba301a024c0490c3d07761a387ee83a30f3c01c418784fe3c02053c699014d03d6a0794cb221d01561ee80398072003c0c380c51c3222b443a881d110a01540558713183652bc57a835501ea2de202ac0390022061c06281dd0e264d549ad8e19115601541ec8bba80ab09e40628e1911661e0c45681d1018a12c470c88b7105e22cc3c188ad100e21d405d80551d0607dc09e8cbc83bb4d6c70c88b30f0622b45708b3703a3022461981f6830f061c01c801103a2005c0fb870d0c920774198801883bb1d941578d9f1a11061e01c8011030e2cda0e8c00f0156061e00b8d9f03ed04b67ae92f8822b4c4c1138430814b01441d5820080ab031408a802504823864455922b0426453c00a85ed0e2e1d5a01cc055167600e40528cc103ee0ad45df833908121fbc413827904fe48ac062861f08cd029659d8011078e34a41e98c27048e00e40fb83f118f61c7c22689ba8073343402a8039177e04cc062827f29e234a201cc1d10266029401c8b3b001e309c1fb80bb074233043b1836907924b8c096848926be08dc0c39323078107464eb8ecf1676152430383670021) (ReplayFast.packedGroup 6 0x369474793030e161c3c1c28e71074e0eec7078207032e1dac0b8809302da16bc38b81232541016620383db008202043c98795100621441a980cb0a550106386870f007e00f40208df51baa39bc0ab8059124a087a041c0130012371c7618055006200dc03e840707b61054747831f06a61ffc44680ef010200fc6fd870f02ae07c46f0407d802600dc16a80371d42004c0048dc71d860154018831f01060d443ff888d17da1ecc7f9818f00f9020e0188dc700aa1c3438782ed0b4e1c2c1c282790e9a1d2404192f926b6328c1e68e7f1596050c01640838e161c3c1c2870d1b16020c0508fe5004a1e2c1fd92e90c6255fa050c03f0086404a041c70d0e16362c38783850c5a28641fd887b1962203c1e6955d073101f61d38e7080ab371c0048f111ff6006e00d8037801200dc788404580263b2474282ef1d6900de1638013006e011476083b91dbd011616380130012371c76180371d923a1475a8045093a562c02a91b31e46020c7834045806e0b1c6e380131d923a1405082511e4500de6e38013001201f4018865f0e9a3c440588f230cea3becac58045058e00da058c6ef0dd61a4c058867680fb00c40048dc700fa19d47888f23016302c41638e8481631b0c19080a1093a12b4776956b01e637b2050c0411fca1e5442887a880fb004c0048dc71d860ae4018865f0e1a1c3c7888efb240a562c02284fb0d26113c9638ed31d0a01047f2878b0f1a20cc3eb84811e0e13a41378eb520220a3c8cd8286808b562c2678014806f0c6474284e900823f94783889b0f1d00c60098ec8805f004c1788ddd1ba20bbc6ec4009802214e4004802f1b8e3a1478c8031008900be6e380151dbe0024009807d07720b541618037005e4434150407d816202846e3809f0012004c7648e851cd24814791807d0642142c1708e2881633b7c6e3809f0b56002400983b90a2600540098ec91d0a0b5405882a109d603040ac8dec816319d43f18037092902862018f1e813f1c2c30d809f036e177204fc70b02223b4430d854d0ba6143c153409b8e1617742ec860f054d01f638581bd1d3d01860e08070808b0054009874d0e1612bc2548ee71d7a13ac18c8de505ea01f40c7835e80631d343a480152b0200c403080398ae600b200dc01305a9002600d82c70dd61bbc03180310cfa1394009870d0e1e094477d8f071b8e3b247508f231d9a140421a80f90cca002424e926109d60a4c6f682ed046a183200dc1ad003500d62c086250021006e00a82a3002a3bb46e395811e32004c76480f900d2143c00a82790e1a1bbc375870f058e3a8418f80351e4619e48d990bf221a4784783859905263c7c2828e2905da083c20f8455003500d675080131d921bb4385870f074638a401a85dd0c3639a40cb8891008a024a01ac3cd07b60ff476f40318e1a12e47364025863e0acc7f2401b818a1a5c6c0401385a6371c01280130dde1bac00d856905be009400d80131d8e11b4ab584ed109a00d43788031113a0c040f1830b0136008c387815b085a15a432f874d0e9219d4750802d1c8a032475a4031803600940098ec708da55ac276884d01461c3438782930071006e03c801b004a0054009870b05423becac584a909d63c646f686c90bb1006e012801500261c3437786eb0e1e0bb400d8293059e49841629389092e0a8a00dc2ed003600c41698dc700730094009803929d2521c00a870b0136027c0c795811e32174c307861b1e3e39a429f8209179e02c204fc02500261c2c54b85d91e31026e02180411cf500e61698025002a37b427582a28063006c6f68025002a0b4cac5802500263b1cab584ec803700c4176801b01460094009846d1df5006e01280150036128c01c8eec80af00543868f111b8e127c77687d3005e015c3a94039804a00bc9de40319d0a0bcc75a4025804a027c3a6809b093a1c3438582c905a60b347508dc71d6a37b474282ad0b2e0bcc1218961074e12c2012c03101420b4c01c80130e9a1d243878e691b8e00940ce8e29005a086406b403985a6004c01c8e691b8e01048a883ff1c52081410c8e4481af049c1d240a180621c2c1648423098a028408786eb0de657f4757830f042a0f02050c0310592037437786eb0472028406c867d0916171a050c0d700620b2406e823905a6127401c8dc70142010436088e106ba14dc27b8f1101f61e8206bc0310592037421182d3093a004c01c8dc701b608e406b87eb0c263c4478f84fd1e5903763858423098a043c37586f307c610a41e040db8e160982060c74d0e921c3c6e38e691e3206740cb802d036238a2018c013011a00c4060801081af01dc78c40c181ce035c07485350b9e150c0cd8e7c80630f6c2ea80110b9e1e742a383db0e921c2c018835706c608ec4e9850680631bbc375870b0ade0dcc71f86a5047e58247714025832e006e1698dc68027030400986ef0062006c1ae836f2a2600940758e7118aa004200dc01b00260a142b780d9249e02c40188e712b22004206cc6ef0dd60372058c56f050a1bbc3758113109e53ac1b9401b80261bbc37582c9059a528433e801b092202c41b140318062060c07380e501b2004c37786eb0de61d2438586f1057e40f41e69559065a088ca5085a30bba189c3678f9a8063004c37786eb0062036c06ec0e9047d00c600986ef0dd61d343878031021e))) (q (ReplayFast.packedGroup 6 0xf740108d6d002e356a010cb530042005c0968b0e8043003c1ee8c3b187a0cdc61b800f002e2bea00dcd2d026634ca004c3a7066e2c8c1d383370e3200240078737115622dc915845315f9004e412886d086e111c03683ac801300444808719117e08f42f68227229e0e9c19b8b64800f03f4104841e80071bc43a4874d0dd6001c00485ab0036004c260802d0036001c00980030982481404680248027000c791801b000e000c00987490db20234004870b004200bc0a54021801216ac00d8007004200a4387808d02ae1d240198628805f3b243618f108053001c00d84bd001216ac375874d0e921bc4014802d8b4a15cc02a4029800e006c0468003097a4814012c0090e162ecc16595b68037001c00d8985004300243a687490071006e00180070dde1bac012801500123bec2528f108013000c00987490daa002478c800705a2001c26184c7093a000c79180071df63bb474282cb00523a82004c0090006001c03c874d0e921c2c3878f19037601442ec8599240a3c8c77d82d100ae30bc04f802d04021672004cf190036000c00380130e92002436a8021005e127400886130006004c7918e291d923c4477d8e6900d6081c19087a9020213ec4288436805f000c0098007002a3c8c7148ec91e223bec19084ff00d61b0c080849f1dda095c734820708910086086860f21a1002600d80070986002443f85df0c1e13b200dc003000e1bbc385801b00423c64264809b0bb20b2ca5082908043000c00987490daa006c003818f039e07240e1802f1e3a3b147128f171cca189408c83210a163b5422585851bfd006e01080310006001c37786eb006a006c1538025804a0b2c33c4025804a46cc2764035800e130c77d40318042000c00987490db21bac3788f1d1d8a38942d186211e2e3c3477a83210a1601ac10786c3020235642f28ec7093a0ac2010c46b000648141538007059656dc0a88e290b0a3c7a00dc0070e921c2c2ec85d30396189a001c00705a20084003801b00261d2426486db098e130c0e78003006e1bbc375870b0e1e3e9c0188267008a1ad427640318042001c00d84c900061c2c0e784c7006e1c3c9e686d08037006c001c0031e320044001802f000e008426484c700861c3c08b8157006200ce0f884f480631d240208626805f001c0e7803e800716ac010800700261d34385870f006200d418c804302ae18240458033155249d411c802f0576000c73e40338042001c3a6870f01160b2c9c681270066055ca3f86091fbe014c00983190b561bac379870b02de559c2c08003078200bc73883d514a100d638580370062024c003874d0e921c3c0168061022e39a40cc8e28806300c4010c0070e9a1d2401e81c3005a00f4003806900261d3402c83190206134c0e780210e9215cc01a8ed880d30b440034059800e00f40e181cf0042005401b870d0e1601640348be508aa006c3a48dfd12220042034c021000e00f40e1874d00b2374c0fd83db079a004c0348df31bf20bbc6fb91d31bf501a60108007007a070c3a680591ba607ec1ed83cd039e3a142b980131d8a3b6417791d31d610166003803d0386073c01080370e9a080402c806900e215cc74040718e9a001c01e81c30042080401b957700b21c2c387827f160901a60098df31bf20bd47f840598e162bba01ec021006e001c3a6870b0e1e054c368803c804300dc00380130e9a1c2c387810b03920b440df808f00a2008418c804304ce00bc19a82e4806f1a4c958839f000e00dc0e486930e9a1d242d58e1911661e0c0088e7d00b2261401c40598b56001c375870b0de239f429085450982167c3628160806f1a4c3018036807b00f40214055822e00b2021c7490e9a00b2020c00700261bac3798d9523ea0eda01fc1c31c0900f6003870f0386055a01bc011000e004c3a687490e1e189c312810d0992073c0e282d100a202949ef8319229e13cc621802f2b7200b2018c08d000d0096003870d2ad90026385821a800f001c173800700265632003c007001207041ed83cd004a0ff46fd4025800e00240e6801b8ae63c62004c00900aa005400380110e9238ea003c007002600246e38ec300aa00c401b8025003600fc040878b00d21c2c78886c31cd23a840ce831f012603fc9e8401b804a001c00980091b8e3b0c02a80310e1a1c3c00d803d1c06055c2c3821e807b1c343a687490e1e1b0c734802d1e46055c721821f28fe54e40938305015e38a475a819700fe3b7c2c08f1e804b00247888dc700aa0054018803700261bbc375874d0e921c3c020865f27fa19e433e848b01b60b547508025005a055ca3f8239048a210401e40258e1a1c2c387803f004a0e9c26282470931010601880070d86004c0048dc71d86015401b874d0e921c3c7508f2300821e2c07780811bda00fc038802c80830c7c03480411e3e13f443582591dbe391410783491c51010620d8ede807b004c38686eb0de61d343a4870b0e1e055c721821f03e251fc0938315077a0cd441a84c4800f020c385870f070a004c0048dc71d86015401880370e1a00f418f807d080e0f1c1ed835304c61ffc1ba888d17da412c0408007007e010cabf8fdd0e46201440883b11c62392c6f88e5b02ae109410f403d80263b0c74e8e4f00b20284021803d00823a4c6ea818f09d21ecc74c879509f21b32050c0810f16) (q (ReplayFast.packedGroup 6 0x2c7466780b5198e003c604935b1c32014c5d040b5999e02bc54380b19a2e0042057c00f081a3022054d46702a1000e001817c814f000c09a40a18006172a04fc003055d026e0018276812b000c54c408f80060cf2046c00305b1020e00187cc8103000caf5407f8006110203ec003247901e60018f4c80e3000c30c406980064452033c00323050196001826a80c3000c923405980061d3a01dc6331c3222cc3c183a713161a54ae887e903de040416e4039828600ec79b402180720044001801907e2008201cc01b27ca1c4c00a85b90e6a22ac915803900b22c545b480d31f650166007803900364f9400a85b900b21c4c39a88b30f06006434b80050d8a1484001874300221d940078733278617b41ed80950c4d0166399838516de2c5c7b28b6a80830e1456d82db2a8900e6099801b80360062017c50b0121006e00a83d3003600bc1ed84a10b724a44456880700820fc42068a530022091c01c8ac880834dec9408b10807f000c689402f802200b600183ef004309dc002401b87a6006c25080731895006e1b6876300220c6c7774005800a0f7c016801b0042317c0078c0b06ea2a24017836b198500be010801b000a4a7c668402187ba001200dc00f003600840168bf880430084017801b001e30ec1148b7c807b0df40f64021805e001400d8021001e30ec4be83f7015604bc34b8f25034900be008871f0c020a243d8401b80360f7c002401b800a0044030802d00ca519c00a801b00b200bc94f804080370014008875d007e018401e8143288205dc403803300da20a42e181d108120d1c00d406580220184016803d00ca00bc646871b062d010601e8041191d0196002875d007e050c030944102ee2014403803300da48ac41485c303a23ecc23486990035018601e803f000a09fc008875d00ce01a490080150b9a01941e7806080d3001401e827f007e519c0344067800a00f413f803f00ce1734034d2010029019e01f803d04fe00143ae80652402005489c854528ee267430081d725e90196019912880c300f464880a7191901660168c8a80af0dd4404403d802200f40168b9112ba00fc002929f04162f02020c49d000a3714b098883191900fe01e8a4f1572547455c803d149e00b455b8a79026651e455d403d856a008201bc0fd08b100b61e78005806e00b400c802d000a0104008803f1c3222b443a936d089e221401e832312f1010601e8133000a00fc16d802d001e3e6461b4005804201040168e19115a201c01e800500ae003c01e8133186d015e0108041007e019c0164041806e2e8c01693131c3222dc417840901fa2574455922b254a082401e86c110320c8401f86a7083d00fe01f802d1c3222dc41788ab245622cc44088ad103a201c1d38713007a1b0401b8cd717a24c4c2048819254a08241a083450a16003c02b80ab05de39aa01fc041007d015e1f283e90dca0e0c1c081d50f921f1c4368421019a1abc037866c808300840168e19115a201c01e80059cd60014790403d804200f40a08057007a00b470c88ad110a21d4010800f015601048288c3680af00b4010803d00ab3864029c8ad008b207440380439cd63c8413c80b4807b00b401e8043008a014c6cf8bd080a700b401b935b19a64e3c6ae4045808a00b470c88ad100e39ac0214045805a00f401b8e19115648ac456888504f21c4c02293e500a625945e84053868e0bbc66b93ed19a9011601682792bea506c9f28d62808700f40168037001e302c055938f16f901061838c36807b00f40078c3a807b00b41c783ed1ad200f413c93e504d2359201fc00f006e302c0168065004100f6a5f802c806f00dc01e8d53006e00f40078c37005a00841f8824708c6386201ec17f005900de01b802d004216cc00783f10022005c1238c3b17a635a401cce19115a20747cb84b72aad00de016800f07b61c4c6cf8ab901c602aa01ac71f251649fc72f875501520ec2016c0351ada00b40998d60805b008401c8cd9006e00b45ea40398072324c01a8d6d00421d8c6b5862f007a2f5442d8255103e1a4c4219143002a0f4c61e827f1b6d00f61b480c711d100e61e38cd900720084016c2b5005900d601080351ac205046b58bd5001e076461e4035804200d401ccbd5006f003c61e837726ba35aa01ac0271ad500b60078c3c804300840168b5480672014403922b10524a2c20b840a805b0f7c0168a36804b115400a4021805a28dc1e68021163e00440128017161a2d4c1ac834712022b9497b8b4e805b003c57c840d005900be6458133192100b60178b55005a0054008800f15f22b940198b53002e44e4a1c8b4d161a061c59e4033805a00540089467169e1c6c0108317163d00c63959464805f00b400a801116aa519c2e6802114022d4c58f8b4f0e361a64a3583eb1f8d00b6016800f15f22d5438985bf0e7222b442a802f02863cdc95082790dce15e422a93e5169900be5a7802d16aa0044389800f0b7e1ce4459878315f2050c78186e70f0a113c22a8b4d002e2d4c0a38b50805b004494f8b3d005a2d3c23a818903bd00b601680110eba419a016c0110b862cf40168143005e24d41e781d1161900be0108b1e805b003c57c402981fa107a010c3c700420f745aa40218042009417b8010804300840078ae515f22c341ba81ed16a100861ee8b550042009619b8b4c8043) (ReplayFast.packedGroup 6 0x31e0658099000a00443a1804101ae031c064801700d214fc06283f5015609fc3f7833f0369031e02080d7068e1024413922b0c3e041c00780ab0fde031c13f81d3018a54a41c340cb880a010415a80d68013002406540c58012031208ac0090449024e00480928227002409b41118012099a086c00915dd042e004829e820f00240e341038012538a080c00928f903fe0048b5481f7002436840f980120bfa07bc0092be503ce004960881df00244cb40ed801225a2071c009137d03860048cf681bf00245b940dd8012305a06dc0091809035e0048cf4819300246c940b7801232ba059c00918d5027e0048bf0813700245d7409980122fba044c009173901de0048cb080e70024595407180122f2a02ac0091711013e0048b04808700245a4404180122dc4064800916e2002402082471af9010600483f1001e02ac5f78041018a09fc1bb844d1cd6204c46188051c460f6c1e38093006a32ba020c009001e02ac01c8011048e005c6c983c7195e1c7c1f88377089a204c46183af0c3e4a2c7d982a5038e17b4349863d0ede39e46d1867b2a2a5284221803b888a037a01cc00916e100be0048bf10d2e2fba011c085070900862f38004803f52ec002401987ee02ec78493cd01660d9428640098012007c2598015003216fc70c88b3110222b442a880702824bdc17680730082050c01c839506f21b9c1bd8579009e114414387d5087a10fc4a18fe112790066004801f02824bdc00c8073146e28f40708a3e803f00640208021147601cc00c801f0082008454682b5001100862068072803f004400483ef008211dc04d8b4c803703f4190802e80330f6c2ea400980220024039801b0456006200dc3c700350076038855e8037001470c88ad003622dc41788ab2456207440387130012005c0398e6b1e42038c02182790ada15cc9f288d5003e00745d5803b1751007e677863319e500760a783cd1521006e004801700e6036c0028021003a007c011829b1a0e121c14b801500ee006a010c009002e01cc06d8055002a16e404493e50037008400d814f164d0226115807280ab002424380550ac1008670c88ab245622cc44088ad110a2dac5b782830712156c5a3401b9c3222cc3c19045068e506c5b44019890e0082004c0890032002400880890876006a044c3c7079a01cc00480110112050c70c88b7105e22ac91588ad103a201c007804308c902267cb807280130224020800901320f1c5914099808201cc04c8c1315d10026020800916210266044809900820f3464a800987b6002204cc5b9002a02247e4800900820f34588408980e601042068a3a80e7003c020807315fa003c0558e19115648ac3898011002e259405b40738112003c03980b68113010400880170ec2003c002853f013e035c60740658bde047202ac7430ab61cc403285f50b824cf42ad818080870374735404180823864456887500aa4dbc00a4041813212c470c88ad071e2074403804100863c841e692e480ab01541e684b080ab01040448055013102260448e19115a201c7908098811303b404c838f1c3222cc3c188ad0f6a022497240ed802228040204099801e386445680ab11661e0c04c8089016d026604c804081d701a400840e5811a004206fc5e5000901060bf804081b308b47894041801e010406f8e19115a221406c8311016d037e9ad80418082003c5bb84b10e26038c1e68a488083003c06c8e19115648ac02080b70e2625940554041a6aa386445b882f115648ac456881d100e004402080dda6263e5c7cc89f1022a4a94204822701fa046c759874b0bda1f243128ea7100616ac9088e491c15036606c80111c3222ac007815516ee2eac38983d881b3003c008916d2b1202ac29f8e5702f10106008800f07f2010406c827f000a1d0c03480db95d6367c5764041801e3864456887500824db4055404181b2003c1fc8e19115a2214399864b01562be43a18069008103660078e19115a201c43a934d0c9e1b941c980aa81af4c4c84888be81972bbc16d8b70818b35845b3800f189a032c67582b517ca03147678549001e313450983771b1207b46c588e108f103166a2871d019633ac0078c4d06ee035c3ab88c31196207441783e70816089c06240d7801e31341bb871d141a17b42f880d7100e20741ca839307ca0f9c08d804b04ba074c0ea85e70f8a153c21385230c72362206bc5f10bde032c675871d001e313450688291186102c204875501fa0c8404880cd031e1f1c06b81432b85035e11385ed2976003c62681d31de20efca1083f70309034e3b18058819735cc1f8809a819311dc00840c7903627c2062c8071e4203140a18acc818b201c7908ef10276074caeb87c10f9607e40518205031e03146c580112a5208bc6a280fd229e17b426e40c597ca1fd40c29036811f17f416a8397011d028628e80a081830fdca9c406380c61f4c3a940af8ba200342e6937b008e1ed2045ca53008e2962029c01100a60f7c54380530eba022c00a800f181202bc663920104fe2c745d080b5800a1d0c03e408b801e30240578cc700a600443ae94670b9a14e41ef946503260f3c0a886f501163174a1f889f00fa2e82057c00f18122c740998ccd199605040ec8ba080a7014c0078c09199e02bc54380b5115a201c7358279079a008205ac053002a333c19d929080a7)))) (q (q (ReplayFast.packedGroup 6 0x170c00440f5a4f60022079c75d001103be39e800881db1cac00440e38e520022070c7270011037600e8b0681b7007467340d9803a319a029c01d00a5035600e8af281a7007467440d1803a093a065c01d04a5032600e8a8c818b007451840bd803a2a4a05cc01d152102de00e8c108167007460740ad803a33ca054c01d164d029e00e8a8e813f0074672409b803a3192049c01d1715024600e8a72811b00745f94089803a318a03bc01d16ed01ce00e8ba680e300745244069803a2eb2033c01d1755019639f800880c3002494f80a880bf00742ba405b801202f424d405587be0022027c0090eba016a022c0090eba56ec4b8862680874a7c004403f80120f3c1ef834f2b7600fa01dc01d07f900d6763803b092500be1e78008804f009c7e681091fad00b690380ff1fc5009e07380f923e5008e523827f14f900760168010801300440168008802f154438e877c801300240178035004e00d40078017008a01cc0278023057e005c01786970086038c02a862b0c5e03149cc83871846007202ac023005e1a5c3338143079a024a027c377006a0b6c08380f30c664d1a022c035001e00bc02a8377008a041c319871b0172187a022c02f001e01541bb8023009e0114008404f870e01c406285510e3a18bc0274045801e015401183cd015a032408882f9004100be00b8129002e038401a8377071e0ad404f94f12a1e0b6c13c81011042031444493ed00c1008e00b8023008a00bc03b809f006a53c4139943100cd00be00b802306ee0114017808903da02da017c37700be0234034834706860d2c20580ed00ca00d401780f50292190406c809680cb1c7c30f86991186231404b8807102a21842b294412502443c048857300ca45ca02fc0e1013607b401a4045802e008c05380e101661c7c02288c300bd029e15a8022811b511c01a4023801e008a034c71f104e48ac02fc9650069008e00b838501ba036c053802304b6015200bc01100be003c04680ef014e01540048069002e032c06a82e8802f14fc00b80c5229e089c0fa840b09e220a426b8035110a25e2046c05f011a2014403922b1052102c2048227067e453ca8f92e0811b017c0048017018a0ddc3608f211cd6050c13f809301a602c404688cb0482034436e9527229d034e1bb882f1046102c20489f107ca03f4102831d06a2200411740d18ada084c06886e880bf003c06e837700be004400b80c5001202c4046809b04fe45fc01a40c78bda007a02fc00900be031c051809a818f017c00780dd089e031c40588890022545c00b84d7018a25e401a40c781f639aa02fc05f018e003c05380550022180401a86930581017e004805f01470044058808c80bf034c0818133018a0044012844f00be1514049814321ba202c3fc8eb9067e0bec05184f48207058c00b87610fde031419f92f50049034e0078009089e09e432e80c5004a09fc0b187b10c02034c19f869304e201c207dc27904fe1974062405f889e005c02f811880d30044058806881a752042e0937902224a9a052c37708f500b61ed802c80b30dd438f8264807f0f14010402d81f6016401f876f0a420f1c1f88247005a0f743b28035081e04541268539014a0c2484b80c50956044c920403f8bda016400783dd007e1d9407d83f108ee0f5401a82231b96034c84b80c5020600bc34f8022820700d4a1d87591e6a040a02cc76505a610746e480588233009406240fb87ba002201fc00f007e0f741ed80fa822f0b8c883403f8276091c1f881fb267200fa086c20d1189042e0078c1080e7008c0394015896a0052084c49f002903fe251801481f3129c00a40e7895a005203dc07b002903962dd801481bf11d400a40058bd2001206bc4df000903562fb8004819717e400240c98bea0012056c55b0009029e0538385015a02c63a18004815b039400440a7801200d4013c0a7004e0312053c141001101ce01a8385007a036c02183c701b9019e062827900c34f940834043a8e21b840f64009806a010c03080df00124bdc058404f90ee23144b24043801203e403080df0d2e031400880ff0e86019c03981e105ae013c084871d008658341eb4061802230cc004c03500120314086951d009f003c0274009802203fc00b80df01624f9431e8657014e3dc46e2953f28de018426b803500123902030c0ff0022005c06f80b10c7a02b49f280cb278e1be432b80a71ee23714a9f800f0e8603242f2847301ae035420080610c2a185c30783f907b6024c9ef819481af1aec16393d88197039c20c40c98a4e47942f5826d0bd102b631e8f7125ee195c9f28dc5051a029c763846d290e18140568232814f17d405340b1802203fc3608107019202c4079803504a2032c06b8569241d035e319852709ae1c6c98393608197041c319801501fe004423580cb2a52149c2fa855b1b3617142d084d71eae148425284a70c4606cc7f440cb8216041a058c0b101931b0407982510256428c00780fa814f1d0c2ad89e50e5a029c2f240c78266031204cc27f235e4374227880b1ff21fe405183c305f5010639281e48073076c00240358072010406b80cb0132031c05b8011006a0cfc1a387b1019100d61be871f0082035c0028409272e4eac414882b104e1a4c2f6881d102a48ac72f89e3006a074c15280932a5217a42f382411582137c8a7821101e5) (q (ReplayFast.packedGroup 6 0xec1138805210e47b446a94291fbe4d5c077862b01060572031c0f3016a00bc0c7838f02ae00ec8434057800200bc02b8b1700b303cc05a405797360efc16d8cac809706bc4cf400180022014a20400180020dd401bc8110022010c93f805280034a044028807102220a40008087221d0006940880d10b220144088375000215e436f8551076600ce940880710522014408922b221e05dc9458fb302ca142c1938409006e102a000c01100864a04402922b101e0dd42b5803301de040c02581770e3e3ecc15286e90d260004315867902a1012e40687bd100a21740b487250b1a03fc0d34033802203cc0199280809317b400f855e805b00040178699005a1a84656402d801e1a840558693024604cc017805500021a8453f8ca110962e640a192da8003003c000836680530e9c006801101e630c40b485b1061a00ec86d40078ada15ac1258394800300040038049001718b41ba871b2af2373440285772501001e016806d0016000431683750d561a64356871b000e443c03c80291052148c2c1801500c500b600083750d5a012c936805910262054403882b223a00b4204404b800218b41ba871b075e204c29180498aa20082005d43f00031a84000800b01b50086029801580860042005c0010d321a84005400180020dd4010801524d900861ba86ab0d5a1c6c3308021103e20741b888151052443c20592650091008638d86ad0d56000403686610096488c01082ef275500862f683751cbe26d40e988290a46153c010404b86ea0e4c02b8ead286e20dc4028209068a1df42c1845880930dd440f8823103a0dc443b88cb10524a0408f928b08160124204401590262054403881d10561172000c6a10d321a4c000800b01a6048c039400b826602b2000c3750d321ab438d801500d6000400580bf07663ab440a828710561f644f08408802b1a4c34c86a100ce019407183750d561ab438d800724da443c33082a90cca057c03c85ed041e00a4414882b100e148c41e8395223a153c08f804b050e168c3ea85ab0626369412c843f2a0e01ec21980148053102c014840880cf0dd435086ab0d321ab438d869300ce01ba03ccf2900524eaa033c13300aa048c529895f00cd01be02a8ad51436019e003927e80cb353409981231785018e02983750d321a4c03284091052201c1ca80670286018a033c05502862ac2032c0530e361ab434c86ab287e01940368007221e0aa431683750d4200a42058f291052083c403881d0a460e5408f83908053081c01440078f0e2054465882b0eae102c003840880cb18b41ba871b00b20ebc2088209102e2054440882b0cda1024037802880c704cc12f805300aa003c091800d1556293413f86d5067e20da013c4cf004d017684e803580f23d4a001c02f01ea0734001812101960ea40a480e1023a04140328e110fa6095c09680fb0c2600d4045808f0f624f1c031805d08dd018e0318066811f038407a81cd0006032c082811d025a03ec309803502420b24087867b0cfa034435d87030c86027450f4067801e0534172806680f303e4849406782ae22a4adc908680cb038407a81cd0006032c08e8149025a03ec30980350cbe04f401382cb05a60b4474b805fa31a40bc8b8829d237500168e791e701ce3f02001c0f50022184c30d800300ca017c0024065802200bc01d800301ea186c07d80e1023a3b1c03291e70212476a032c03b239d017e0f384ee8007004407a861b01c2047408280650006567403e80bb00c62ad2001c02f01ea0194001814700f1000e0708011020a047407a81cd001e433430d861301f600bc001809503fe11b427880e9057a1d1c03f867d0e0611c2001c0e10022047408287d32b3a03d412b82392556000c13782e50652023a001c1e901c20044082811d0fa608e495580eb01ea186c12b81cd005e03ec022822700ce0b2402f80030181019e3e992ab001e567496390cd011e0a940e9802f001e033c0b38067081620a4413881d245627c40558b75281e2e1a04ac0e10022041408e959d005e03d430d8e110b8e003c3e9838d022a1d1c06b8094822b051c08a413d839a04f4028814f004d041631e93ef01ea004407d80699b8a0502033c09300d201dc03383750c81033e01d800d115227d40384079820a01e411940cd85560c84346402d8c5a033c13e828101fa00b413f83750e3e033403683b30462204c2b68522819b03f4067820906ea107c066861f0fa2230c462822f100e20542f9402d84120dd438f850b1f66230c46288070a462054940910f032200b2067c62d06ea1c7ca1b928b220e09d4794827d0502230c10380fd100e4a04932802d819e4cd200dc057286e3ab49428837041201ac00d4027804e00b20a7cec70009052e12f9587149903067a5867a803302ec21280c10031049e110812681eb038407a810b81e60042045c0e1280500b601691f8810343341ce80808013022c004401d803a042a018c031001102be0578008829300747544147803a1e020a0d613001103c60788008827b00740cf4047808e002209bc3e1001104d600e856e825f007478a412d803a25aa095d3c5001104a63a08008824f063400441239f0e0022090c01d22f10476a3280088237518c0044119a8ce002208acfcb0011044e765800882234a4c0044107803a0fe2081c5cd001104062e8800881f7) (ReplayFast.packedGroup 6 0x264008401f800a01c4a8e80b88033042c02a8c332b0e006200bc375288200dc402400d800e001402a802f06ee029c04d871f02865104ae18231077e201478988111f3d00260048055019100260008011000e027c0708009022600140a1800301f6453c02985ed0aa200ac01780888017014c00b8804801316ac0884007803e00240068005000e007c0048005001a0094181800100aa04dc0084007828603941ba80068013007c00680050012000401085510015008612f812900aa00b4942827f02950026000825f025200340048004803f0034000825f003a015400280210252007c014800980620024029403186ea0daa014c72306ea032447f8aab005a465c7d9868d019a154446188c511960aa4a268807102a218441786350cc64a040b5840b0b12051409f80fd0bde115a00fc375000216ac00f80c915560e2c55f8827142d007e004801e804300a40728020805300140068375003a0154064802d250a465c7d9868d04f20cfc46188cb054a201c41782d52502102c028813b26f6089c0fc81d3012d0086002800d0052002401040298e460dd42a8816901be4bbc0d0400d801a00a4000802f003a097c01e8c9480530014017801d001a015453e81430002097c32f8011008602c463f827b0a7e1ec42b480df01de00ec169802723aa020401a400d8002097c006812901e20042006c025000a24fc01280010022010c61980f70e3a00c2003d441269200940038578801300b435e40058022015400281570052010c006802f0002097c01f80090c0214fc13d87b10a061a4c02282d31d8e10bc02e822728d205ca002c04300aa003401780010266097c01f934f0c0214fc13d87b1233e03bc169803b1b66001403f80a12c160a6401c403f8022000412f803d820609ea01cc043004e372431387d301025714217400980aa0034017808d0022002403b80430082014a018c62d005a037c3268a150cd100a66198000803b04cc00040098002028c06a400180aa00a400e8001001e003401e802f001209e400d80308013003c0178001001200740088043005200f401f800d007228bc5159479147d00e60218377008e012447388ed03a2157c02b813b0cb200e409c4049868e51e426e890d0091011e52381ed14fd00fe526803f005e29da01fd479155d00f6004801101e6030a014c0010022010c55885510e3a243c007800d003a00240178a8106ea006c0268279024a148a00ec0090002007435980c5004704ac008401d800202f4038802f012200f405c4009802200a400e8001001e003400480c906ee008c0388fd5014e0464012893e804703cc17683f7008e122408e4009803a003c000800d056a0004007800d003a00a4004802f004600c60ee8a4680130ad400493370061002600481190a72040c02d8a548063294ca3c8ac880530074000800f001a00a40178a80805302f415a8acb017a296413f801a80274a040bb8805100e48ac40888291f664a2c8878409081600b42858321041e03f422d801322be1aba00ec001001e003446f80c5148228ec0088043146a00bc51781d1266e02bc01f80468003003c00e81430001007600085730039007e2d88052803b007c1d3803b003a0044081818f0052007c1d3801512e2089c86d8169006230c424d80608053004408d801d803e00740b480110086063c1d380570076437a00ec0110086039400e818f003e0e9c000813b18622bdc0148057031e10bc16982d10596014401d805e8053014c1d3818f065e2dec1fb8153026210ba00ec01f0022010c001804b044e00a4016801d06b60542014c003044e00a4a34801c8053063c1d38971044e00a424d8052805305a4014404b98a230c401680df02d2043497e401f8022010c00f802f16ea300c0469435068e02149cb401f8002063c07980b5005e05ca000c001003e00bc007801101e6012c05a8af0809700440218001003e003c01780f3031e02c402b804b00fa2bda025c0b1031e05a4079807d0076055c823401f8002007c0078b87005e07ac02080151861010635b80aa803f003c00f403f8a72013a00fc001003e0044021811d01da00fc2d8806100a601045fb403f823a03b40818043213e4d5c8828031007e05a40308041865e2dea01fc11916ea2ffc01680750235007e008802f007e04d48ba800f003e00040c78043031601045fe85b7185501060c78025239e4334843403f803e003c0178001007e02cc5fe8b8128f202aa01fc0e50002003c017801f031e012c866907d213e004401f80430082413a025c025000242348de8015001e00bc9ab90eb008300c41a3834c8063003c017808d02d2014a00fc00f003e004422f811c803f000400f802f0062004402180ab01ca50d434b804128f225545bd8adb0abe05a40638116808351c45ba403180220004017808d031e010c029816900ae00a403480b68053197c01680df22124bac87a401f8022010c000818f003e040c018800f005207aa00fc0430002063c0078c3101ca15440178c03007605a4a29837d0082015c2f68b030c56411c00f8cb4800300bc02580110002010c029871d0b62154402c80931e42201440688d510b218ac2bc844f0cae022405280250232026a02cc05901b9012e025801080af03cc01f830c8097015c02580b100c60054000802f12ae2e3c2a885b10e3a0e3c0c781751e42))) (q (ReplayFast.packedGroup 3 0x240038019140a2b1c00a8c9e803300240068005000e006400880b100462e5c13f87ef067e1ec40004019804a001400c865322390066002827f04f2002402a800d00760064011879f1e110066003800512c6295400ac1430029005e0858038801b0034000401583a200ca006c011001a042c29f800704f6010c3d8810111b60b4cad6815700b900360018113002214fc02187b10202453c16981570016009c6e487d301d6049c217813705da041a005c87f11ad0026004800d000a02a43178055025e00bc005837501b900360068003002d002e1ca80150015005e0008009000a01540178019003e050c00b809301b2) (q (ReplayFast.packedGroup 2 0x4400280070002044c00180e100120404021853f0f62453c19f82d30bda002c00b84dd15550016000800d014600240038001022616ac0028011005e015401286c10086005413f80130286006c0dc8a7e8027004c0f991af0aa2320a00ac055004a1b0409b81431e42004c40683f301ed001e0178055000a) (ReplayFast.packedGroup 0 0x1f800f003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38900 : (runProg 6 (evenMask 217) (s38900,get4 s38900 0) p38900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s38900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3548,Z6935,(R u1 Z3 1)⟩,⟨(R Z704 u110 110),(R Z4666 u48 48),Z7819,(R Z704 u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5323 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2440,Z6146,Z2440,Z2440⟩⟩,⟨⟨(R Z164 u20 20),Z3789,(R Z7139 u31 31),(R Z164 u20 20)⟩,⟨Z884,Z4810,Z884,Z884⟩,⟨Z1788,Z5476,Z1788,Z1788⟩,⟨Z2665,Z6386,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z4026,(R (R Z7285 u52 52) u116 116),(R u7 Z344 7)⟩,⟨Z1105,(R (R Z4948 u14 14) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z5676 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6654,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z535,Z4291,Z7554,Z535⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5202,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2198,(R Z5853 u117 117),Z2198,Z2198⟩,⟨Z3333,Z6790,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3594,Z6978,(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R Z4715 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,Z5358,Z1646,Z1646⟩,⟨(R Z2501 u110 110),Z6210,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R (R Z7170 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z910,(R Z4845 u117 117),Z910,Z910⟩,⟨Z1820,(R Z5495 u117 117),Z1820,Z1820⟩,⟨(R u63 Z2836 63),(R (R Z6442 u52 52) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4059 u14 14),(R (R Z7393 u52 52) u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R (R Z4984 u14 14) u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z5698 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R (R Z6704 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z561,Z4345,(R (R Z7628 u52 52) u116 116),Z561⟩,⟨(R u92 Z1326 92),Z5238,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨Z3384,Z6814,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,Z7038,(R u1 Z38 1)⟩,⟨Z797,(R Z4748 u14 14),Z797,Z797⟩,⟨(R u65 Z1695 65),(R Z5398 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6272,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z7211,(R u7 Z304 7)⟩,⟨Z958,(R (R Z4885 u48 48) u117 117),Z958,Z958⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨Z2878,Z6512,Z2878,Z2878⟩⟩,⟨⟨(R u42 Z455 42),(R Z4103 u14 14),(R (R (R Z7459 u31 31) u52 52) u116 116),(R u42 Z455 42)⟩,⟨Z1184,(R Z5023 u14 14),Z1184,Z1184⟩,⟨(R u102 Z2071 102),(R Z5803 u117 117),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z3118 u116 116),Z6733,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u92 Z584 92),Z4477,(R (R Z7716 u52 52) u116 116),(R u92 Z584 92)⟩,⟨Z1393,(R Z5277 u45 45),Z1393,Z1393⟩,⟨Z2273,Z6016,Z2273,Z2273⟩,⟨Z3441,(R (R (R Z6854 u31 31) u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R (R Z7080 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z4787,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1750 102),(R Z5436 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2626,Z6328,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z328 71),(R Z3974 u14 14),Z7265,(R u71 Z328 71)⟩,⟨Z1050,(R Z4925 u14 14),Z1050,Z1050⟩,⟨(R u102 Z1902 102),(R Z5635 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2941 57),(R (R (R Z6596 u31 31) u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z496,Z4232,(R Z7503 u31 31),Z496⟩,⟨(R u84 Z1219 84),(R Z5042 u14 14),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),(R Z5826 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3304 126),Z6756,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4614,(R Z7784 u31 31),(R Z649 u93 93)⟩,⟨(R u92 Z1443 92),(R Z5299 u117 117),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2334,(R Z6066 u31 31),Z2334,Z2334⟩,⟨Z3501,Z6873,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R Z6944 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4682,(R (R Z7828 u52 52) u116 116),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5343,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2451 u127 127),(R (R Z6164 u52 52) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3806,Z7145,(R u84 Z184 84)⟩,⟨(R u84 Z891 84),(R Z4830 u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1794,(R (R Z5481 u45 45) u48 48),Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),Z6400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4034 u117 117),(R (R Z7292 u52 52) u116 116),(R u71 Z364 71)⟩,⟨Z1113,(R Z4954 u14 14),Z1113,Z1113⟩,⟨(R u7 Z1996 7),(R (R Z5683 u45 45) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R (R Z6668 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z543,(R Z4299 u117 117),Z7574,Z543⟩,⟨(R u121 Z1276 121),Z5206,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z5858 u117 117),Z2210,Z2210⟩,⟨Z3341,(R Z6797 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,(R (R Z6990 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z764,Z4724,Z764,Z764⟩,⟨Z1652,(R Z5383 u48 48),Z1652,Z1652⟩,⟨(R Z2506 u110 110),(R (R Z6226 u52 52) u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R Z270 u38 38),Z3854,Z7182,(R Z270 u38 38)⟩,⟨Z932,(R Z4869 u48 48),Z932,Z932⟩,⟨Z1827,Z5500,Z1827,Z1827⟩,⟨(R u63 Z2840 63),(R Z6460 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4064 u14 14),(R (R Z7409 u52 52) u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z4988 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5703 u117 117),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z3047 121),Z6716,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4362,(R Z7656 u31 31),(R Z571 u28 28)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2241,Z5980,Z2241,Z2241⟩,⟨Z3390,Z6823,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7046,(R u1 Z42 1)⟩,⟨Z802,Z4771,Z802,Z802⟩,⟨(R u65 Z1703 65),(R Z5404 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6292,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3885,Z7223,(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4890 u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1862,Z5620,Z1862,Z1862⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6526 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z467,(R Z4111 u14 14),Z7465,Z467⟩,⟨Z1198,(R Z5027 u14 14),Z1198,Z1198⟩,⟨Z2075,Z5808,Z2075,Z2075⟩,⟨(R u126 Z3200 126),Z6741,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4486 u48 48),(R (R Z7728 u52 52) u116 116),(R u92 Z589 92)⟩,⟨(R u92 Z1426 92),Z5282,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2277,(R (R Z6024 u52 52) u116 116),Z2277,Z2277⟩,⟨Z3447,Z6859,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,Z7091,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z4793,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),Z5440,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2634 u52 52),(R (R Z6342 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3982,Z7269,(R u71 Z332 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4931 u14 14),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z1957 102),Z5640,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6614,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z503,Z4245,Z7518,Z503⟩,⟨Z1223,(R (R Z5047 u14 14) u117 117),Z1223,Z1223⟩,⟨(R u42 Z2138 42),(R (R Z5832 u45 45) u117 117),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3317,Z6760,Z3317,Z3317⟩⟩,⟨⟨Z681,(R (R Z4636 u45 45) u117 117),(R Z7790 u31 31),Z681⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z5304,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u110 110),Z6080,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3517,Z6880,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R (R Z6957 u52 52) u116 116),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z4687,Z7833,(R u71 Z733 71)⟩,⟨Z1634,Z5347,Z1634,Z1634⟩,⟨Z2486,Z6184,Z2486,Z2486⟩⟩,⟨⟨Z194,Z3824,Z7154,Z194⟩,⟨(R u84 Z901 84),(R Z4834 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1808,(R Z5485 u45 45),Z1808,Z1808⟩,⟨(R Z2745 u61 61),(R Z6416 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4038,(R Z7364 u31 31),(R u71 Z369 71)⟩,⟨(R Z1124 u118 118),(R Z4960 u14 14),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),(R Z5688 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R (R Z6682 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z547,Z4304,Z7613,Z547⟩,⟨Z1296,(R Z5214 u45 45),Z1296,Z1296⟩,⟨Z2219,Z5866,Z2219,Z2219⟩,⟨Z3355,Z6802,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7018,(R u65 Z30 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z4738 u14 14),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u1 Z1666 1),Z5387,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6240,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u102 Z288 102),Z3861,Z7196,(R u102 Z288 102)⟩,⟨(R Z941 u20 20),Z4873,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1836,Z5506,Z1836,Z1836⟩,⟨Z2857,Z6478,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),(R Z4086 u14 14),(R (R Z7421 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R (R Z4995 u14 14) u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2058 102),(R (R Z5792 u45 45) u117 117),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3060 121),Z6720,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z576,Z4436,Z7674,Z576⟩,⟨(R (R Z1364 u28 28) u31 31),Z5249,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u42 Z2246 42),(R Z5994 u31 31),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3425,Z6831,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R Z7059 u31 31),(R u65 Z62 65)⟩,⟨Z806,(R Z4777 u48 48),Z806,Z806⟩,⟨(R u42 Z1714 42),Z5409,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6300,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3907,Z7232,(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4895,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1868 u116 116),(R (R Z5625 u45 45) u48 48),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2924,(R Z6576 u31 31),Z2924,Z2924⟩⟩,⟨⟨Z483,(R Z4116 u14 14),Z7471,Z483⟩,⟨(R Z1205 u20 20),(R (R (R Z5032 u14 14) u45 45) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5814,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u63 Z3228 63),Z6745,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z594,(R Z4498 u117 117),(R Z7775 u31 31),Z594⟩,⟨(R u92 Z1430 92),(R (R Z5288 u45 45) u117 117),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2287,Z6046,Z2287,Z2287⟩,⟨Z3472,Z6864,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7107,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),Z4797,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z5447 u48 48),Z1770,Z1770⟩,⟨Z2655,Z6352,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z3990,Z7274,(R u7 Z336 7)⟩,⟨Z1079,(R Z4937 u14 14),Z1079,Z1079⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5645,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u121 Z2952 121),Z6632,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z518,Z4254,(R (R (R Z7537 u31 31) u52 52) u116 116),Z518⟩,⟨Z1228,(R (R Z5052 u14 14) u117 117),Z1228,Z1228⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5840 u48 48),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3321,Z6773,Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4650 u48 48),Z7800,Z689⟩,⟨(R u126 Z1542 126),Z5310,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 Z2420 63),Z6110,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3524,(R (R Z6899 u52 52) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z6968,(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z4703,(R (R Z7844 u52 52) u116 116),(R u71 Z742 71)⟩,⟨Z1640,Z5354,Z1640,Z1640⟩,⟨Z2497,(R Z6200 u31 31),Z2497,Z2497⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,Z7160,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z905 84),(R Z4841 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1816,(R (R Z5490 u48 48) u117 117),Z1816,Z1816⟩,⟨(R u63 Z2830 63),Z6426,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4043,Z7377,(R u1 Z389 1)⟩,⟨(R Z1128 u118 118),(R Z4964 u14 14),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),Z5693,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z6694 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z4322,Z7619,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5218 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2224,Z5960,Z2224,Z2224⟩,⟨Z3373,Z6810,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7024,(R u65 Z34 65)⟩,⟨Z788,(R (R Z4744 u14 14) u48 48),Z788,Z788⟩,⟨(R u1 Z1677 1),(R (R Z5393 u45 45) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2524 57),(R Z6258 u31 31),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u102 Z292 102),Z3866,Z7203,(R u102 Z292 102)⟩,⟨(R u84 Z947 84),(R (R Z4879 u45 45) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1845,Z5592,Z1845,Z1845⟩,⟨(R Z2874 u117 117),Z6492,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z436,(R (R Z4096 u14 14) u48 48),(R (R Z7442 u52 52) u116 116),Z436⟩,⟨(R u71 Z1174 71),(R Z4999 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2067 102),(R (R Z5798 u48 48) u117 117),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6727,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z580 92),Z4458,(R Z7701 u31 31),(R u92 Z580 92)⟩,⟨(R u92 Z1372 92),Z5253,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u42 Z2256 42),Z6004,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3433,(R (R Z6837 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7075,(R u65 Z66 65)⟩,⟨Z811,Z4781,Z811,Z811⟩,⟨(R u42 Z1732 42),Z5415,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6316 u31 31),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3959 u117 117),(R Z7259 u31 31),(R u71 Z324 71)⟩,⟨(R u29 Z1025 29),Z4901,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5630 u45 45),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2928 u118 118),(R Z6586 u31 31),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R Z490 u106 106),Z4205,Z7480,(R Z490 u106 106)⟩,⟨Z1210,(R (R Z5037 u14 14) u48 48),Z1210,Z1210⟩,⟨(R u57 Z2099 57),(R (R Z5820 u45 45) u48 48),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6751,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R Z4590 u45 45),(R Z7779 u31 31),Z629⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5293 u48 48),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2292 u106 106),Z6054,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3491,Z6869,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3780,(R Z7119 u31 31),Z141⟩,⟨Z864,(R Z4805 u45 45),Z864,Z864⟩,⟨Z1777,Z5451,Z1777,Z1777⟩,⟨(R Z2661 u116 116),(R Z6368 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4014,Z7278,(R u7 Z340 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4944 u14 14) u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5672 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6644,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z523,Z4266,Z7549,Z523⟩,⟨(R u57 Z1244 57),Z5196,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5845 u48 48),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3325,(R Z6784 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4658 u48 48) u117 117),(R (R Z7810 u52 52) u116 116),(R Z700 u110 110)⟩,⟨(R Z1547 u93 93),(R Z5319 u45 45),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2431,Z6126,Z2431,Z2431⟩,⟨Z3531,Z6911,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z6940,(R u1 Z4 1)⟩,⟨Z705,(R Z4667 u48 48),(R (R Z7821 u52 52) u116 116),Z705⟩,⟨(R Z1604 u127 127),Z5324,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2448 u127 127),Z6150,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R Z165 u20 20),Z3801,(R Z7140 u31 31),(R Z165 u20 20)⟩,⟨(R Z885 u20 20),Z4811,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1790,(R Z5477 u117 117),Z1790,Z1790⟩,⟨Z2731,Z6392,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z361 71),Z4027,Z7287,(R u71 Z361 71)⟩,⟨Z1107,(R Z4949 u14 14),Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z5677,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6656,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,Z4295,(R (R Z7555 u52 52) u116 116),Z538⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5203,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2202,Z5854,Z2202,Z2202⟩,⟨Z3335,(R (R Z6791 u52 52) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3596,(R (R Z6980 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R Z4716 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u92 Z1649 92),(R Z5359 u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2502 u110 110),Z6212,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z247,Z3837,(R (R Z7172 u52 52) u116 116),Z247⟩,⟨Z915,Z4846,Z915,Z915⟩,⟨Z1822,Z5496,Z1822,Z1822⟩,⟨Z2837,(R (R Z6444 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z401 1),(R Z4060 u14 14),Z7398,(R u1 Z401 1)⟩,⟨(R u7 Z1141 7),(R Z4985 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,Z5699,Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R (R Z6710 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,Z4347,(R Z7634 u31 31),Z564⟩,⟨(R u92 Z1328 92),(R Z5239 u45 45),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2238,Z5972,Z2238,Z2238⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7041,(R u1 Z39 1)⟩,⟨Z798,(R Z4749 u14 14),Z798,Z798⟩,⟨(R u65 Z1698 65),(R (R Z5399 u48 48) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6276,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R (R Z7213 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z969,(R Z4886 u48 48),Z969,Z969⟩,⟨Z1853,(R Z5617 u45 45),Z1853,Z1853⟩,⟨Z2888,Z6514,Z2888,Z2888⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4105 u14 14) u117 117),Z7461,(R u42 Z456 42)⟩,⟨Z1191,(R Z5024 u14 14),Z1191,Z1191⟩,⟨(R u102 Z2072 102),Z5804,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6736,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u92 Z586 92),Z4478,Z7719,(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5279,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2274,Z6018,Z2274,Z2274⟩,⟨Z3443,(R Z6855 u31 31),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7083,(R u65 Z71 65)⟩,⟨(R u1 Z825 1),Z4790,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1751 102),Z5437,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2629,Z6332,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z329 71),(R Z3975 u14 14),Z7266,(R u71 Z329 71)⟩,⟨(R Z1070 u93 93),(R Z4928 u14 14),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1923 u117 117),(R Z5636 u48 48),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6598 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z497,Z4233,Z7508,Z497⟩,⟨(R u84 Z1220 84),(R (R Z5043 u14 14) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),(R (R Z5828 u45 45) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3305 126),Z6757,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4624 u45 45) u48 48),(R (R (R Z7785 u31 31) u52 52) u116 116),(R Z650 u93 93)⟩,⟨(R u29 Z1464 29),Z5300,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2336,(R Z6068 u31 31),Z2336,Z2336⟩,⟨Z3503,(R (R Z6876 u52 52) u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3568,(R Z6950 u31 31),(R u1 Z10 1)⟩,⟨(R u7 Z716 7),Z4683,Z7829,(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5344 u45 45),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2452 u127 127),Z6176,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3809,Z7146,(R u84 Z186 84)⟩,⟨(R u84 Z892 84),(R Z4831 u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1797,(R Z5482 u45 45),Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4035 u117 117),Z7301,(R u71 Z365 71)⟩,⟨Z1114,(R Z4957 u14 14),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5684 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6672,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z544,(R Z4300 u117 117),(R Z7601 u31 31),Z544⟩,⟨(R u121 Z1277 121),Z5209,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5860,Z2212,Z2212⟩,⟨Z3351,Z6799,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7003 u31 31),(R u65 Z27 65)⟩,⟨Z775,(R Z4734 u14 14),Z775,Z775⟩,⟨Z1656,Z5384,Z1656,Z1656⟩,⟨Z2507,(R (R Z6228 u52 52) u116 116),Z2507,Z2507⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3858,Z7189,(R (R Z271 u14 14) u38 38)⟩,⟨Z935,Z4870,Z935,Z935⟩,⟨Z1829,Z5501,Z1829,Z1829⟩,⟨(R u63 Z2842 63),Z6468,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4070 u14 14),Z7416,(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z4989 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u48 48),Z5705,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3048 121),Z6717,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z573,Z4363,(R (R (R Z7658 u31 31) u52 52) u116 116),Z573⟩,⟨Z1361,(R Z5243 u117 117),Z1361,Z1361⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z3413,Z6825,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,Z7047,(R u1 Z43 1)⟩,⟨Z803,Z4772,Z803,Z803⟩,⟨(R u65 Z1704 65),Z5405,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6294,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z316 7),Z3886,(R (R Z7225 u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4891,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1865 u116 116),(R Z5621 u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2912,(R (R Z6528 u52 52) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z472,(R Z4113 u14 14),(R (R Z7466 u52 52) u116 116),Z472⟩,⟨Z1202,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1202,Z1202⟩,⟨Z2076,Z5809,Z2076,Z2076⟩,⟨(R u126 Z3203 126),Z6742,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z590,Z4490,(R Z7770 u31 31),Z590⟩,⟨(R u92 Z1427 92),Z5283,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2278,Z6036,Z2278,Z2278⟩,⟨Z3469,Z6860,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,Z7100,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),Z4794,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R Z2635 u52 52),(R (R Z6344 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3983,(R (R Z7270 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4933 u14 14) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u102 Z1963 102),Z5641,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2949 121),Z6620,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z512,Z4246,(R (R Z7520 u52 52) u116 116),Z512⟩,⟨Z1224,(R Z5048 u14 14),Z1224,Z1224⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5833 u45 45) u117 117),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3318,Z6761,Z3318,Z3318⟩⟩,⟨⟨Z683,(R Z4637 u45 45),(R Z7791 u31 31),Z683⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5305,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6092,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3519,(R (R Z6881 u52 52) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z6959,(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4688,(R (R Z7835 u52 52) u116 116),(R u71 Z736 71)⟩,⟨(R u92 Z1637 92),(R Z5348 u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2487,Z6188,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R (R Z7156 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),Z4835,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1813,(R Z5486 u45 45),Z1813,Z1813⟩,⟨Z2825,Z6418,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4039,(R Z7366 u31 31),(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),(R Z4961 u14 14),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),(R (R Z5689 u48 48) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6684 u52 52) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z548,Z4306,Z7614,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5215 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2220,(R Z5869 u117 117),Z2220,Z2220⟩,⟨Z3357,(R (R Z6804 u52 52) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z7020 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R Z783 u48 48),(R Z4739 u14 14),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u1 Z1668 1),Z5388,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3862,Z7198,(R u102 Z289 102)⟩,⟨(R Z942 u20 20),Z4874,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1839 u52 52),Z5589,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2858,Z6484,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),(R Z4088 u14 14),Z7430,(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z4996 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2059 102),(R Z5793 u45 45),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨Z577,(R Z4442 u48 48),(R (R Z7676 u52 52) u116 116),Z577⟩,⟨(R Z1365 u28 28),(R Z5250 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R Z5996 u31 31),Z2250,Z2250⟩,⟨Z3427,Z6833,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,Z7062,(R u65 Z63 65)⟩,⟨Z807,Z4778,Z807,Z807⟩,⟨(R u42 Z1720 42),Z5410,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6304,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3939,Z7234,(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4896,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1869 u116 116),(R Z5626 u45 45),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z6578 u31 31),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z487,Z4191,(R (R Z7472 u52 52) u116 116),Z487⟩,⟨(R Z1207 u20 20),(R (R Z5033 u14 14) u45 45),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5817 u45 45) u48 48),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6746 u52 52) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4502,(R Z7776 u31 31),Z599⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5289 u45 45),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2289 u106 106),Z6048,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3475,Z6865,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z7112,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),Z4800,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5448,Z1771,Z1771⟩,⟨Z2656,Z6354,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z3998,Z7275,(R u7 Z337 7)⟩,⟨Z1082,(R Z4939 u14 14),Z1082,Z1082⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5647 u117 117),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2953 121),Z6636,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,Z4262,Z7540,Z519⟩,⟨Z1232,(R Z5054 u14 14),Z1232,Z1232⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5841 u48 48),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3322,(R (R Z6777 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z690,(R Z4651 u48 48),(R (R Z7801 u52 52) u116 116),Z690⟩,⟨(R u126 Z1544 126),Z5314,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6114,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3527,Z6903,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z6969 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z4709 u117 117),(R (R Z7846 u52 52) u116 116),(R u71 Z745 71)⟩,⟨Z1642,(R Z5355 u45 45),Z1642,Z1642⟩,⟨Z2498,Z6202,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,(R (R Z7161 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z906 84),(R Z4842 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1817,(R Z5491 u48 48),Z1817,Z1817⟩,⟨Z2831,Z6428,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z392 1),(R Z4055 u14 14),Z7383,(R u1 Z392 1)⟩,⟨Z1129,(R Z4979 u14 14),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z5694 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6696 u52 52) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z555,Z4334,(R (R Z7621 u52 52) u116 116),Z555⟩,⟨(R u92 Z1316 92),Z5219,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2228,Z5962,Z2228,Z2228⟩,⟨Z3375,Z6811,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R (R Z7025 u52 52) u116 116),Z35⟩,⟨Z791,(R Z4745 u14 14),Z791,Z791⟩,⟨(R u65 Z1689 65),(R Z5394 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2525 57),(R Z6260 u31 31),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u102 Z293 102),Z3868,Z7204,(R u102 Z293 102)⟩,⟨(R u84 Z948 84),(R Z4880 u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1846,Z5593,Z1846,Z1846⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6500 u31 31),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4099 u14 14),(R Z7455 u31 31),Z440⟩,⟨(R u71 Z1175 71),(R Z5000 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2068 102),(R Z5799 u48 48),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6728,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z581,Z4462,(R (R (R Z7703 u31 31) u52 52) u116 116),Z581⟩,⟨(R u92 Z1373 92),(R Z5254 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u42 Z2257 42),Z6006,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3434,(R Z6849 u31 31),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7076,(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z4782,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1739 102),Z5431,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2611 u118 118),Z6318,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z3963,(R Z7261 u31 31),(R u71 Z325 71)⟩,⟨(R u29 Z1032 29),(R Z4921 u14 14),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1894 u38 38),(R Z5632 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z6588 u31 31),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R Z491 u106 106),Z4206,(R (R Z7481 u52 52) u116 116),(R Z491 u106 106)⟩,⟨Z1212,(R (R (R Z5038 u14 14) u48 48) u117 117),Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R (R Z5821 u45 45) u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3301 126),Z6752,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z632,(R Z4594 u48 48),(R (R (R Z7780 u31 31) u52 52) u116 116),Z632⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5294 u48 48) u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2293,Z6056,Z2293,Z2293⟩,⟨Z3495,Z6870,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3783,Z7124,Z159⟩,⟨Z871,(R Z4806 u48 48),Z871,Z871⟩,⟨Z1779,Z5452,Z1779,Z1779⟩,⟨(R Z2662 u116 116),Z6370,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4018 u45 45),Z7279,(R u7 Z341 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4945 u14 14) u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5673 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R (R Z6646 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z526,Z4278,(R (R Z7550 u52 52) u116 116),Z526⟩,⟨(R u57 Z1245 57),Z5199,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R (R Z5847 u48 48) u117 117),Z2189,Z2189⟩,⟨Z3326,Z6787,Z3326,Z3326⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4660 u48 48) u117 117),(R (R Z7813 u52 52) u116 116),(R Z701 u110 110)⟩,⟨(R Z1600 u93 93),(R Z5320 u48 48),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2432,(R Z6134 u31 31),Z2432,Z2432⟩,⟨Z3545,Z6913,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z6942,(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z4673,Z7824,(R u7 Z707 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5325,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2449,Z6154,Z2449,Z2449⟩⟩,⟨⟨(R Z166 u20 20),Z3803,(R Z7141 u31 31),(R Z166 u20 20)⟩,⟨(R Z886 u20 20),Z4826,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1791,Z5478,Z1791,Z1791⟩,⟨Z2732,(R (R Z6394 u52 52) u116 116),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z362 71),Z4030,(R (R Z7288 u52 52) u116 116),(R u71 Z362 71)⟩,⟨Z1108,(R Z4950 u14 14),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5678,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6664,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,(R Z4297 u117 117),Z7556,Z540⟩,⟨(R u121 Z1270 121),(R Z5204 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨Z3337,Z6794,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,(R Z6983 u31 31),(R u65 Z24 65)⟩,⟨Z754,Z4722,Z754,Z754⟩,⟨(R u92 Z1650 92),Z5360,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R Z2503 u110 110),Z6218,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R Z268 u14 14),Z3839,(R Z7179 u31 31),(R Z268 u14 14)⟩,⟨Z917,Z4847,Z917,Z917⟩,⟨Z1823,Z5497,Z1823,Z1823⟩,⟨Z2838,Z6450,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),(R Z4062 u14 14),Z7405,(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R Z4986 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5700,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3034 57),(R (R Z6712 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4356 u117 117),Z7639,(R Z569 u28 28)⟩,⟨Z1339,(R Z5240 u48 48),Z1339,Z1339⟩,⟨Z2239,Z5976,Z2239,Z2239⟩,⟨Z3386,(R (R Z6816 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7042,(R u1 Z40 1)⟩,⟨Z799,Z4768,Z799,Z799⟩,⟨(R u65 Z1700 65),(R Z5400 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R (R Z6286 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,Z7220,(R u7 Z306 7)⟩,⟨(R u84 Z997 84),(R Z4887 u48 48),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R Z5618 u48 48),Z1857,Z1857⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6518,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z4107 u14 14) u117 117),Z7463,(R u42 Z460 42)⟩,⟨Z1196,(R (R Z5025 u14 14) u117 117),Z1196,Z1196⟩,⟨Z2073,Z5805,Z2073,Z2073⟩,⟨(R u126 Z3195 126),(R Z6739 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z587,Z4479,(R (R Z7721 u52 52) u116 116),Z587⟩,⟨(R u92 Z1423 92),Z5280,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2275,Z6020,Z2275,Z2275⟩,⟨Z3445,Z6857,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z87,Z3724,Z7084,Z87⟩,⟨(R u1 Z827 1),(R Z4791 u45 45),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,Z5438,Z1754,Z1754⟩,⟨Z2632,Z6334,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),(R Z3976 u14 14),Z7267,(R u71 Z330 71)⟩,⟨(R Z1072 u117 117),(R (R Z4929 u14 14) u45 45),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z1951 102),Z5638,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2946 57),(R Z6600 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z499,Z4235,(R (R Z7510 u52 52) u116 116),Z499⟩,⟨(R u84 Z1221 84),(R Z5044 u14 14),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2131 u106 106),(R Z5829 u45 45),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3306 126),Z6758,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4631 u45 45),(R Z7786 u31 31),(R Z651 u93 93)⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z5301,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2342 u110 110),Z6074,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3505,Z6878,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3569,Z6953,(R u1 Z11 1)⟩,⟨(R u7 Z720 7),Z4685,(R (R Z7830 u52 52) u116 116),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5345 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u127 127),Z6180,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3821,(R (R Z7150 u52 52) u116 116),(R u84 Z187 84)⟩,⟨(R u84 Z894 84),Z4832,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1799,(R Z5483 u45 45),Z1799,Z1799⟩,⟨(R (R Z2743 u54 54) u61 61),Z6408,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4036 u117 117),Z7314,(R u71 Z367 71)⟩,⟨Z1116,(R (R Z4958 u14 14) u45 45),Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R Z5685 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6674,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z545,Z4301,(R (R (R Z7603 u31 31) u52 52) u116 116),Z545⟩,⟨(R Z1282 u93 93),Z5210,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2213,(R Z5863 u117 117),Z2213,Z2213⟩,⟨Z3352,Z6800,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7005 u31 31),(R u65 Z28 65)⟩,⟨(R Z779 u14 14),(R Z4735 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1659,Z5385,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z286 102),Z3859,(R Z7193 u31 31),(R u102 Z286 102)⟩,⟨(R Z938 u20 20),Z4871,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,(R Z5503 u117 117),Z1831,Z1831⟩,⟨(R u63 Z2843 63),Z6472,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4071 u14 14),Z7418,(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R Z4993 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z5790 u45 45),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u121 Z3058 121),Z6718,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z574,Z4422,(R Z7659 u31 31),Z574⟩,⟨(R (R Z1362 u28 28) u31 31),Z5244,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u42 Z2244 42),Z5986,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3422,(R (R Z6827 u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,Z7049,(R u1 Z44 1)⟩,⟨Z804,Z4775,Z804,Z804⟩,⟨Z1706,Z5406,Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6296,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3895,Z7227,(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4892,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1866,Z5622,Z1866,Z1866⟩,⟨Z2913,Z6530,Z2913,Z2913⟩⟩,⟨⟨Z477,(R Z4114 u14 14),Z7469,Z477⟩,⟨(R Z1203 u20 20),(R (R Z5030 u14 14) u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2081,(R Z5811 u117 117),Z2081,Z2081⟩,⟨(R u126 Z3206 126),Z6743,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u92 Z591 92),Z4493,(R Z7772 u31 31),(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5285 u45 45) u48 48),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2285,Z6040,Z2285,Z2285⟩,⟨Z3470,(R (R Z6861 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,Z7104,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z847 65),(R Z4795 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z5445,Z1767,Z1767⟩,⟨(R Z2637 u52 52),Z6348,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z334,Z3984,Z7272,Z334⟩,⟨Z1076,(R Z4934 u14 14),Z1076,Z1076⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z5643 u117 117),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u121 Z2950 121),(R (R Z6622 u52 52) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z514,Z4247,(R Z7533 u31 31),Z514⟩,⟨(R u84 Z1226 84),(R Z5049 u14 14),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5835 u45 45),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3319,(R (R Z6762 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z684,(R Z4639 u45 45),(R (R (R Z7792 u31 31) u52 52) u116 116),Z684⟩,⟨(R u126 Z1539 126),(R Z5307 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,(R (R Z6094 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3521,(R (R Z6883 u52 52) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,Z6964,(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R Z4695 u117 117),(R (R Z7838 u52 52) u116 116),(R u71 Z739 71)⟩,⟨(R u92 Z1638 92),Z5349,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2488,Z6192,Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,Z7158,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z903 84),Z4836,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1814,(R Z5488 u48 48),Z1814,Z1814⟩,⟨Z2826,Z6420,Z2826,Z2826⟩⟩,⟨⟨Z386,Z4041,(R Z7367 u31 31),Z386⟩,⟨(R Z1126 u118 118),(R (R Z4962 u14 14) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),(R Z5690 u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6688,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,Z4307,Z7615,Z550⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5216,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2222,Z5956,Z2222,Z2222⟩,⟨Z3359,Z6806,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7022,(R u65 Z32 65)⟩,⟨Z785,(R Z4742 u14 14),Z785,Z785⟩,⟨(R u1 Z1672 1),(R (R Z5390 u45 45) u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6248,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z290,Z3863,Z7199,Z290⟩,⟨Z943,(R (R Z4876 u45 45) u48 48),Z943,Z943⟩,⟨(R Z1842 u52 52),(R Z5590 u45 45),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6486 u52 52) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4089 u14 14) u45 45),(R (R Z7432 u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z4997 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,(R Z5796 u48 48),Z2061,Z2061⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6724,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z578 92),Z4450,Z7682,(R u92 Z578 92)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5251 u48 48),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2251,Z5998,Z2251,Z2251⟩,⟨Z3428,Z6834,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7069,(R u65 Z64 65)⟩,⟨Z809,Z4779,Z809,Z809⟩,⟨(R u42 Z1726 42),(R Z5412 u117 117),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2596,Z6308,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),(R Z3947 u48 48),Z7241,(R u71 Z321 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4898 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1870 u116 116),(R Z5627 u45 45),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z6580 u31 31),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R Z488 u106 106),Z4192,Z7475,(R Z488 u106 106)⟩,⟨(R Z1208 u20 20),(R (R Z5034 u14 14) u45 45),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z5818 u45 45) u48 48),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6749,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4506,(R Z7777 u31 31),(R (R Z621 u14 14) u45 45)⟩,⟨(R u92 Z1432 92),(R Z5290 u45 45),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2290 u106 106),Z6050,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3488,Z6866,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7114,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),Z4801,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z5449,Z1773,Z1773⟩,⟨Z2658,Z6358,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),Z3999,(R (R Z7276 u52 52) u116 116),(R u7 Z338 7)⟩,⟨Z1088,(R Z4940 u14 14),Z1088,Z1088⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5648 u117 117),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),Z6638,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z520,Z4263,Z7546,Z520⟩,⟨(R u57 Z1239 57),Z5193,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R (R Z5843 u48 48) u117 117),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3323,Z6779,Z3323,Z3323⟩⟩,⟨⟨Z692,(R Z4654 u48 48),(R (R Z7806 u52 52) u116 116),Z692⟩,⟨(R u126 Z1545 126),Z5315,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2428,Z6118,Z2428,Z2428⟩,⟨Z3528,Z6905,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z6973 u31 31),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R Z4711 u117 117),(R (R Z7849 u52 52) u116 116),(R u71 Z746 71)⟩,⟨(R u92 Z1643 92),(R Z5356 u48 48),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2499,Z6206,Z2499,Z2499⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R (R Z7165 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z908,Z4843,Z908,Z908⟩,⟨Z1818,(R Z5492 u48 48),Z1818,Z1818⟩,⟨(R u63 Z2833 63),Z6430,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4057 u14 14),Z7384,(R u1 Z395 1)⟩,⟨(R u7 Z1132 7),(R Z4982 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5695,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6698,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z557,(R Z4340 u45 45),Z7624,Z557⟩,⟨(R u92 Z1317 92),Z5220,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2233,Z5964,Z2233,Z2233⟩,⟨Z3378,Z6812,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R (R Z7032 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z795,(R Z4746 u14 14),Z795,Z795⟩,⟨(R u65 Z1692 65),(R Z5395 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6268,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z3875,Z7208,Z294⟩,⟨(R u84 Z950 84),(R Z4881 u45 45),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1848,(R Z5594 u117 117),Z1848,Z1848⟩,⟨(R Z2876 u127 127),Z6506,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u42 Z444 42),(R Z4101 u14 14),(R Z7456 u31 31),(R u42 Z444 42)⟩,⟨Z1177,(R (R Z5021 u14 14) u45 45),Z1177,Z1177⟩,⟨(R u102 Z2069 102),(R Z5800 u48 48),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u92 Z3107 92),(R (R Z6729 u52 52) u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 Z582 92),Z4463,(R (R Z7710 u52 52) u116 116),(R u92 Z582 92)⟩,⟨(R u92 Z1374 92),Z5255,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u42 Z2258 42),Z6008,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3437,(R Z6850 u31 31),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7078,(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z4784,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z5434,Z1741,Z1741⟩,⟨(R (R Z2612 u116 116) u118 118),Z6322,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z326 71),Z3967,(R Z7262 u31 31),(R u71 Z326 71)⟩,⟨(R u29 Z1038 29),(R Z4922 u14 14),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1897 u45 45),(R Z5633 u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2939 57),(R Z6592 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4221 u45 45),(R (R Z7484 u52 52) u116 116),(R Z492 u106 106)⟩,⟨(R u84 Z1215 84),(R (R Z5039 u14 14) u48 48),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2123 121),(R (R Z5824 u45 45) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3302 126),Z6753,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z638,Z4601,(R Z7782 u31 31),Z638⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5295 u48 48),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2294 u106 106),Z6058,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3498,Z6871,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3784,(R (R Z7126 u52 52) u116 116),(R Z162 u20 20)⟩,⟨Z873,Z4807,Z873,Z873⟩,⟨Z1782,(R Z5474 u48 48),Z1782,Z1782⟩,⟨(R Z2663 u116 116),Z6378,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4022 u48 48),(R (R Z7281 u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1103,(R Z4946 u14 14),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5674,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R (R Z6648 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z529,(R Z4284 u45 45),Z7552,Z529⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5200 u45 45),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2194,(R (R Z5848 u48 48) u117 117),Z2194,Z2194⟩,⟨Z3327,Z6788,Z3327,Z3327⟩⟩,⟨⟨(R Z702 u110 110),(R Z4662 u48 48),(R (R Z7815 u52 52) u116 116),(R Z702 u110 110)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5321,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2434,Z6138,Z2434,Z2434⟩,⟨Z3546,(R (R Z6915 u52 52) u116 116),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z6943,(R u1 Z6 1)⟩,⟨(R u7 Z710 7),Z4675,(R (R Z7825 u52 52) u116 116),(R u7 Z710 7)⟩,⟨Z1606,Z5340,Z1606,Z1606⟩,⟨(R Z2450 u127 127),(R (R Z6162 u52 52) u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3805,(R (R (R Z7143 u31 31) u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R Z887 u20 20),Z4829,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1793,Z5479,Z1793,Z1793⟩,⟨Z2735,(R (R Z6396 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R Z4033 u117 117),(R (R Z7290 u52 52) u116 116),(R u71 Z363 71)⟩,⟨Z1110,(R Z4953 u14 14),Z1110,Z1110⟩,⟨(R u7 Z1995 7),(R (R Z5680 u45 45) u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z541,(R Z4298 u117 117),(R (R Z7562 u52 52) u116 116),Z541⟩,⟨(R u121 Z1271 121),Z5205,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,(R Z5857 u117 117),Z2209,Z2209⟩,⟨Z3339,Z6795,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,Z6988,(R u65 Z25 65)⟩,⟨Z758,Z4723,Z758,Z758⟩,⟨(R u92 Z1651 92),Z5361,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2504 u110 110),Z6224,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3841,Z7181,(R (R Z269 u14 14) u38 38)⟩,⟨Z928,(R Z4868 u45 45),Z928,Z928⟩,⟨Z1825,(R Z5499 u117 117),Z1825,Z1825⟩,⟨(R u63 Z2839 63),Z6452,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4063 u14 14),Z7407,(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R (R Z4987 u14 14) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u38 38),(R Z5702 u117 117),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3046 121),Z6714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4357,(R (R Z7641 u52 52) u116 116),(R Z570 u28 28)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨Z3388,Z6818,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7044 u31 31),(R u1 Z41 1)⟩,⟨Z800,Z4769,Z800,Z800⟩,⟨(R u65 Z1701 65),(R Z5401 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),(R (R Z6288 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z313 7),Z3884,Z7222,(R u7 Z313 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4889,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1859,Z5619,Z1859,Z1859⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6524,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4108 u14 14) u117 117),Z7464,(R Z461 u14 14)⟩,⟨Z1197,(R Z5026 u14 14),Z1197,Z1197⟩,⟨Z2074,(R Z5807 u117 117),Z2074,Z2074⟩,⟨(R u126 Z3199 126),Z6740,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u92 Z588 92),(R Z4482 u45 45),Z7727,(R u92 Z588 92)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5281 u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2276,(R (R Z6022 u52 52) u116 116),Z2276,Z2276⟩,⟨Z3446,Z6858,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3752,Z7089,Z88⟩,⟨(R u1 Z828 1),(R Z4792 u48 48),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1757 102),(R Z5439 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2633,Z6340,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z331 71),Z3981,Z7268,(R u71 Z331 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4930 u14 14) u48 48),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u102 Z1954 102),(R Z5639 u117 117),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2947 57),Z6602,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,(R Z4239 u117 117),(R Z7513 u31 31),Z500⟩,⟨Z1222,(R Z5045 u14 14),Z1222,Z1222⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5830 u45 45),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R Z3315 u127 127),Z6759,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z680,(R (R Z4633 u45 45) u117 117),(R (R (R Z7789 u31 31) u52 52) u116 116),Z680⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R Z5303 u117 117),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2344 u110 110),Z6076,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3506,(R (R Z6879 u52 52) u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,Z6955,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4686,(R (R Z7832 u52 52) u116 116),(R u7 Z723 7)⟩,⟨(R u92 Z1633 92),Z5346,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2485,Z6182,Z2485,Z2485⟩⟩,⟨⟨Z189,Z3823,Z7152,Z189⟩,⟨Z897,Z4833,Z897,Z897⟩,⟨Z1805,(R (R Z5484 u45 45) u117 117),Z1805,Z1805⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6414 u31 31),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4037,Z7337,(R u71 Z368 71)⟩,⟨Z1119,(R (R Z4959 u14 14) u48 48),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R Z5687 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6680,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z546,Z4303,(R (R Z7610 u52 52) u116 116),Z546⟩,⟨Z1288,Z5213,Z1288,Z1288⟩,⟨Z2217,(R Z5864 u117 117),Z2217,Z2217⟩,⟨Z3353,Z6801,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R (R (R Z7007 u31 31) u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z4736 u14 14),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u1 Z1663 1),(R Z5386 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6236,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z3860,Z7195,Z287⟩,⟨(R Z940 u20 20),(R Z4872 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,(R Z5504 u117 117),Z1833,Z1833⟩,⟨Z2848,Z6476,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),(R Z4074 u14 14),Z7420,(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R (R Z4994 u14 14) u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2057 102),(R Z5791 u45 45),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z3059 121),Z6719,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u92 Z575 92),Z4434,(R (R Z7671 u52 52) u116 116),(R u92 Z575 92)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5245,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u42 Z2245 42),Z5988,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3424,(R Z6830 u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7051 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z805,(R Z4776 u45 45),Z805,Z805⟩,⟨Z1712,(R Z5408 u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6298,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3899 u14 14),Z7231,(R u71 Z318 71)⟩,⟨(R u84 Z1008 84),(R Z4894 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1867 u116 116),Z5623,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2914,(R Z6572 u31 31),Z2914,Z2914⟩⟩,⟨⟨Z478,(R Z4115 u14 14),Z7470,Z478⟩,⟨(R Z1204 u20 20),(R (R Z5031 u14 14) u45 45),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2083,(R Z5812 u117 117),Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z6744,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u92 Z592 92),Z4494,(R (R (R Z7774 u31 31) u52 52) u116 116),(R u92 Z592 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5287 u45 45),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2286,Z6044,Z2286,Z2286⟩,⟨Z3471,Z6863,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R (R Z7105 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),Z4796,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5446 u45 45),Z1768,Z1768⟩,⟨Z2651,Z6350,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),Z3986,Z7273,(R u7 Z335 7)⟩,⟨Z1077,(R Z4935 u14 14),Z1077,Z1077⟩,⟨(R (R u102 Z1972 102) u110 110),Z5644,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2951 121),Z6628,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z515,Z4248,(R Z7535 u31 31),Z515⟩,⟨(R u84 Z1227 84),(R (R Z5051 u14 14) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u42 Z2145 42),(R (R Z5839 u48 48) u117 117),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3320,Z6763,Z3320,Z3320⟩⟩,⟨⟨Z686,(R Z4649 u48 48),(R (R (R Z7796 u31 31) u52 52) u116 116),Z686⟩,⟨(R u126 Z1541 126),(R Z5308 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2418 63),(R (R Z6096 u52 52) u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,Z6967,(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z4702,Z7839,(R u71 Z740 71)⟩,⟨(R u92 Z1639 92),Z5350,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2489,(R Z6198 u31 31),Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,Z7159,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z904 84),Z4840,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1815,(R Z5489 u48 48),Z1815,Z1815⟩,⟨(R u63 Z2827 63),Z6424,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z387,Z4042,Z7371,Z387⟩,⟨(R Z1127 u118 118),(R Z4963 u14 14),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5691 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6690,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,Z4308,(R (R Z7616 u52 52) u116 116),Z551⟩,⟨(R (R Z1312 u28 28) u58 58),Z5217,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2223,Z5958,Z2223,Z2223⟩,⟨Z3372,Z6807,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7023,(R u65 Z33 65)⟩,⟨Z787,(R (R Z4743 u14 14) u45 45),Z787,Z787⟩,⟨(R u1 Z1675 1),(R Z5391 u45 45),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),Z6252,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u102 Z291 102),Z3864,(R (R Z7200 u52 52) u116 116),(R u102 Z291 102)⟩,⟨(R u84 Z945 84),(R Z4877 u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1844 u52 52),(R Z5591 u48 48),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6488 u52 52) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4092 u14 14) u45 45),Z7440,(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R (R Z4998 u14 14) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2062,(R Z5797 u48 48),Z2062,Z2062⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6725,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z579,(R Z4456 u117 117),(R (R Z7683 u52 52) u116 116),Z579⟩,⟨(R u92 Z1370 92),Z5252,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2252,Z6002,Z2252,Z2252⟩,⟨Z3430,Z6835,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,Z7070,(R u65 Z65 65)⟩,⟨Z810,(R Z4780 u117 117),Z810,Z810⟩,⟨Z1728,(R Z5413 u117 117),Z1728,Z1728⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6314 u31 31),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z3955,Z7244,(R u71 Z322 71)⟩,⟨Z1023,(R Z4899 u117 117),Z1023,Z1023⟩,⟨Z1871,(R (R Z5628 u45 45) u117 117),Z1871,Z1871⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6584 u31 31),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R Z489 u106 106),Z4196,(R (R Z7477 u52 52) u116 116),(R Z489 u106 106)⟩,⟨(R u84 Z1209 84),(R (R Z5036 u14 14) u48 48),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6750,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,Z4508,(R Z7778 u31 31),Z626⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5292 u48 48),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2291 u106 106),Z6052,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3489,(R (R Z6867 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R (R Z7116 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,Z4804,Z859,Z859⟩,⟨Z1776,(R Z5450 u117 117),Z1776,Z1776⟩,⟨(R Z2660 u116 116),Z6360,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4002,Z7277,(R u7 Z339 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4943 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,Z5650,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6642,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z522,Z4264,Z7547,Z522⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5195,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5844 u48 48),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3324,Z6780,Z3324,Z3324⟩⟩,⟨⟨Z695,(R Z4655 u48 48),Z7809,Z695⟩,⟨(R u126 Z1546 126),Z5318,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,Z6122,Z2429,Z2429⟩,⟨Z3530,Z6906,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z6976,(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R Z4714 u117 117),(R (R Z7851 u52 52) u116 116),(R u71 Z748 71)⟩,⟨(R u92 Z1644 92),Z5357,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2500,Z6208,Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R (R Z7168 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z909,Z4844,Z909,Z909⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u63 Z2834 63),Z6440,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4058 u14 14),(R (R Z7386 u52 52) u116 116),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),(R (R Z4983 u14 14) u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5696,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6702 u52 52) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z559,(R Z4342 u48 48),(R (R Z7625 u52 52) u116 116),Z559⟩,⟨(R u92 Z1325 92),Z5235,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨Z3382,Z6813,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R (R Z7034 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z796,(R (R Z4747 u14 14) u117 117),Z796,Z796⟩,⟨(R u65 Z1694 65),(R Z5397 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6270,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3880,Z7209,(R u7 Z303 7)⟩,⟨(R u84 Z952 84),(R Z4883 u48 48),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1849,Z5595,Z1849,Z1849⟩,⟨(R (R Z2877 u117 117) u127 127),Z6508,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4102 u14 14),(R Z7457 u31 31),(R u42 Z450 42)⟩,⟨Z1182,(R (R Z5022 u14 14) u48 48),Z1182,Z1182⟩,⟨(R u102 Z2070 102),Z5802,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u92 Z3116 92),Z6731,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z583,Z4464,Z7714,Z583⟩,⟨(R u92 Z1377 92),Z5256,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2262,Z6014,Z2262,Z2262⟩,⟨Z3439,(R Z6852 u31 31),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7079,(R u65 Z69 65)⟩,⟨(R u1 Z819 1),Z4786,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1744 102),(R Z5435 u45 45),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2613,Z6324,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),(R Z3973 u14 14),(R (R (R Z7263 u31 31) u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1046,(R Z4924 u14 14),Z1046,Z1046⟩,⟨(R u102 Z1899 102),(R (R Z5634 u48 48) u117 117),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2940 57),(R (R (R Z6594 u31 31) u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4229,(R (R Z7486 u52 52) u116 116),Z493⟩,⟨Z1217,(R (R Z5040 u14 14) u48 48),Z1217,Z1217⟩,⟨(R u121 Z2125 121),(R Z5825 u45 45),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3303 126),(R Z6755 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4602,(R Z7783 u31 31),(R Z646 u93 93)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5296 u48 48),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2332,Z6060,Z2332,Z2332⟩,⟨Z3500,(R (R Z6872 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3787,(R Z7137 u31 31),Z163⟩,⟨Z882,(R Z4809 u117 117),Z882,Z882⟩,⟨Z1787,Z5475,Z1787,Z1787⟩,⟨(R Z2664 u116 116),Z6380,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4025,Z7284,(R u7 Z343 7)⟩,⟨Z1104,(R Z4947 u14 14),Z1104,Z1104⟩,⟨(R u7 Z1987 7),Z5675,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6652,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z531,(R Z4286 u48 48),Z7553,Z531⟩,⟨(R u57 Z1250 57),(R Z5201 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,(R Z5850 u48 48),Z2196,Z2196⟩,⟨Z3328,Z6789,Z3328,Z3328⟩⟩,⟨⟨(R Z703 u110 110),(R Z4665 u48 48),(R (R Z7817 u52 52) u116 116),(R Z703 u110 110)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5322,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2438,Z6142,Z2438,Z2438⟩,⟨Z3547,Z6926,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38900 ok38900)
