import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s35483 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 7379472334386467536924) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211803272) (lf 8634112179761805312100) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 843849) (lf 999900283084193824) (lf 843849) (lf 843849))) (node (node (lf 614411) (lf 85770967367708) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 94563771875372) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 6493992579054663139336) (lf 14966972619) (lf 14966972619)) (node (lf 140753461969072) (lf 8191291214212866113584) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14027071633) (lf 954875276826345483) (lf 14027071633) (lf 14027071633)) (node (lf 855785096552431766) (lf 9150539923744552026166) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401625) (lf 7305577262904345001996) (lf 5973401625) (lf 5973401625)) (lf 3449251)) (node (node (lf 14698127515) (lf 94562295316504) (lf 14698127515) (lf 14698127515)) (node (lf 117111478853765) (lf 1035937872303800392) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967062734) (lf 7969786154746709934100) (lf 14967062734) (lf 14967062734)) (lf 3424567))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 85767678853148) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478226456714) (lf 999917872384557144) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 828753601907441700) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 918828891312324652) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 8412634126500250615852) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 8781397851398063046664) (lf 14027432081) (lf 14027432081)) (node (lf 991349) (lf 8191291221909447508030) (lf 991349) (lf 991349))) (node (node (lf 15944596496403) (lf 1053958870097805396) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 954873077803057216) (lf 1564735) (lf 1564735)) (node (lf 16644776148) (lf 7231844329804901122060) (lf 16644776148) (lf 16644776148)) (lf 3260687)) (node (node (lf 85837127663780156267462668) (lf 1026920777309929496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 8486457149184428113996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 8191075027137100775446) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8486421093999130017820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 6493920521460625080328) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 8781623046772594769956) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302673) (lf 100064886964278) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8486484153190006341676) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 936849886690279432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136356019617974)) (node (node (lf 47832446984211) (lf 1053962166686400523) (lf 47832446984211) (lf 47832446984211)) (node (lf 1597507) (lf 1026937269984591936) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 7453277316283856453644) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 1302559) (lf 981894675969933336) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 9150621000632472748108) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 999900282413105174) (lf 6778560549) (lf 6778560549)) (lf 3342673))) (node (node (node (lf 1237127) (lf 125351036649479) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 9150611967044938924060) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 7969669054559328321544) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 8191210143922015158310) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 125351036977163) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1053942375476887606) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 7674755336560062316552) (lf 972894631594852500) (lf 972894631594852500)) (lf 1711431637323710524)) (node (node (lf 48929945346057) (lf 1117021359509012586) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042054213) (lf 1117019159478976576) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820701) (lf 7674521155976508391444) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 12819095703) (lf 1117009263874179096) (lf 12819095703) (lf 12819095703)) (node (lf 99135164195684672269221896) (lf 1026940568519524438) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 127008828350631) (lf 6493992592248802672672) (lf 127008828350631) (lf 127008828350631)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3162479) (lf 286731) (lf 286731)) (node (lf 10805805200) (lf 8486276978811053899804) (lf 10805805200) (lf 10805805200)) (node (lf 99739700883462732043010058) (lf 720650715021967368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991305) (lf 7305793446681575456800) (lf 991305) (lf 991305))) (node (node (lf 1663115) (lf 1026906486007955484) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 1116987273641459756) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 7674584199774221926408) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 999903583229689918) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 1026932874555457612) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 1053942375477067830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 8191020978444014092300) (lf 5973385289) (lf 5973385289)) (lf 3211529)) (node (node (lf 14698111123) (lf 94563771711512) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311429) (lf 8486484168583169130568) (lf 125907840311429) (lf 125907840311429)) (node (lf 14966964382) (lf 7674737328758622568468) (lf 14966964382) (lf 14966964382)) (lf 3375425))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 1053928081825726492) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 6124949611188743929864) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 8781397866791225835556) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6346382602072256233604) (lf 1026915282369413164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 954857684774584364) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 7010555456314998652936) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 7969903274725300846660) (lf 991351) (lf 991351))) (node (node (lf 83418980732527781374738436) (lf 119855827861590) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893667069982) (lf 1035937872303685696) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1794139) (lf 8781370831999322030092) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 121506840682651) (lf 109955995140120) (lf 121506840682651) (lf 121506840682651)) (node (lf 113812943986883) (lf 1026932871938097228) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181459491) (lf 828753600967917590) (lf 7181459491) (lf 7181459491)) (lf 3424585))) (node (node (node (lf 10000375941) (lf 85763786211339) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 8412670146501176623132) (lf 2617548809) (lf 2617548809)) (node (lf 121510062301381) (lf 7453151213295266594824) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 7305703377987562766374) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 8634103141776224976940) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400518164) (lf 7969849198544423469064) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775325369)) (node (node (lf 84023517546408279781031942) (lf 1117012563684425818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 119852807929920) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253801626) (lf 7969876222341210996748) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293467)) (node (node (lf 2080595991) (lf 1117002666804314136) (lf 2080595991) (lf 2080595991)) (node (lf 5973286983) (lf 1035944469373567060) (lf 5973286983) (lf 5973286983)) (node (lf 129757741859012) (lf 7674737329858134196246) (lf 129757741859012) (lf 129757741859012)) (lf 3473749))) (node (node (node (lf 4899151881) (lf 136347495104523) (lf 4899151881) (lf 4899151881)) (node (lf 11745452195) (lf 7379517379178834346028) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 6051252706886319079432) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 8191246172719034187814) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957257) (lf 136347495432199) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 900819986804178998) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 8191327221019652587528) (lf 52232775720983) (lf 52232775720983)) (lf 17181802716)) (node (node (lf 48930482233353) (lf 819740897712504856) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926681079912863791333380) (lf 8412634141893413404744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853149) (lf 6125039689778361270292) (lf 14832853149) (lf 14832853149)) (lf 3375405)) (node (node (lf 2214846493) (lf 128649974693912) (lf 2214846493) (lf 2214846493)) (node (lf 119311039013063) (lf 1035953265466703958) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805189808295) (lf 828753601639006240) (lf 135805189808295) (lf 135805189808295)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 7822239228152575868956) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 720660610626617370) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164705535475754) (lf 7969885240535582031904) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 80999653353768227677749252) (lf 1053928081825431563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 8043681230626878980140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436448841) (lf 6494001586253917896712) (lf 5436448841) (lf 5436448841)) (node (lf 974899) (lf 936857586492899398) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1117004866834595916) (lf 10134659219) (lf 10134659219)) (node (lf 1556650) (lf 8634058111277509328950) (lf 1556650) (lf 1556650)) (node (lf 48933972287513) (lf 5903651734897633214476) (lf 48933972287513) (lf 48933972287513)) (lf 3326217)) (node (node (lf 18143888236557) (lf 1053936877918584856) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412634141899923931268) (lf 8634103157169387765832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376071201) (lf 8191327227616722354196) (lf 6376071201) (lf 6376071201)) (lf 3506497))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 900805693153017884) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 7305541231908302716936) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 7969786163542802956324) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 1116987273641295883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 8634031084182186917932) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 7674638242969750470664) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 8191291226307494019142) (lf 974951) (lf 974951))) (node (node (lf 10537312389) (lf 126453166162006) (lf 10537312389) (lf 10537312389)) (node (lf 35738356260913) (lf 112155958018112) (lf 35738356260913) (lf 35738356260913)) (node (lf 12765570287955625000986) (lf 7010510422517748121612) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227927)) (node (node (lf 88521223348365) (lf 119852807749656) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 8412697194487219961932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789603) (lf 7969741119849947774998) (lf 15369789603) (lf 15369789603)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 9060220952) (lf 13221666949) (lf 13221666949)) (node (lf 319497) (lf 1026906483659030556) (lf 319497) (lf 319497)) (node (lf 130306155323533) (lf 5903633718300100444168) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 855785095410728998) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 112155286831115) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 9150638997438796218412) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330785941) (lf 7674728314962298044424) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315055288)) (node (node (lf 100065692762246) (lf 1117018060974129252) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624729795) (lf 136347495612480) (lf 13624729795) (lf 13624729795)) (node (lf 761947) (lf 8191264172823892541452) (lf 761947) (lf 761947)) (lf 3440925)) (node (node (lf 6375596055) (lf 1026932871938015256) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 8486484175180238897236) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757741613220) (lf 6125039693076896153626) (lf 129757741613220) (lf 129757741613220)) (lf 3408215))) (node (node (node (lf 900799099506311300) (lf 819740897712504843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7010483398720960593928) (lf 6375989319) (lf 6375989319)) (node (lf 17248936113) (lf 8781650069469870669862) (lf 17248936113) (lf 17248936113))) (node (node (lf 9731940489) (lf 109960223178824) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 918834385313693750) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 5903624713299868942348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640521278)) (node (node (lf 1269787) (lf 954848888546885656) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 954873077937373256) (lf 125907571876035) (lf 125907571876035)) (node (lf 995415378645057692) (lf 7674566191972782178324) (lf 995415378645057692) (lf 995415378645057692)) (lf 3506477)) (node (node (lf 2214830105) (lf 1053962166686400536) (lf 2214830105) (lf 2214830105)) (node (lf 114912455598217) (lf 1117019159478976598) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108012517094375590) (lf 8191102054232423186464) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 8486322014807327686684) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 936836691275677728) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245291) (lf 8191291205416773091360) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112709673787525) (lf 900814492534374444) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 7305658325498614562824) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 972891881070067792) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 981901273039798283) (lf 14161207443) (lf 14161207443)) (node (lf 12752076954) (lf 9150611981338590085174) (lf 12752076954) (lf 12752076954)) (node (lf 8120901657) (lf 7969687071156861091852) (lf 8120901657) (lf 8120901657)) (lf 3326221)) (node (node (lf 18143888187405) (lf 918834384642424856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 9150639012831959007304) (lf 1630279) (lf 1630279)) (node (lf 1585318752055656480) (lf 828750302432985110) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 7822338307344378200092) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 5534689829625983565832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 7969849213937586257956) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 900819990092513334) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1035922479141011500) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 855785093397463048) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8191291228506517274698) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 136347495612427) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187619047702560) (lf 1053954470104891456) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122610379350171) (lf 7010528436916257636364) (lf 122610379350171) (lf 122610379350171)) (lf 3408153)) (node (node (lf 990879889489084564) (lf 136347495432216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 8486529206778466173004) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 8191147084731138834454) (lf 15772442819) (lf 15772442819)) (lf 3490125))) (node (node (node (lf 188423) (lf 112159246352408) (lf 188423) (lf 188423)) (node (lf 401417) (lf 8486484144393913319452) (lf 401417) (lf 401417)) (node (lf 8707800064226900869260) (lf 828744803935240200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 936849888703545382) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 5771886603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1507476) (lf 100061330014262) (lf 1507476) (lf 1507476)) (node (lf 119311307415701) (lf 7674737322161552801800) (lf 119311307415701) (lf 119311307415701)) (lf 958525)) (node (node (lf 13745439023113) (lf 1117019159478976519) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 1117012562409111616) (lf 15235375299) (lf 15235375299)) (node (lf 761941) (lf 5903633724897170210836) (lf 761941) (lf 761941)) (lf 3178785)) (node (node (lf 14966595743) (lf 981901273039798296) (lf 14966595743) (lf 14966595743)) (node (lf 5973352521) (lf 8634103163766457532500) (lf 5973352521) (lf 5973352521)) (node (lf 6912794663) (lf 7674593216869081333786) (lf 6912794663) (lf 6912794663)) (lf 3391835))) (node (node (node (lf 1138699) (lf 900805692213133323) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 9150404810258172526636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 7969714090555602108424) (lf 14027448519) (lf 14027448519)) (node (lf 140753462198480) (lf 999900284157935664) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10805715081) (lf 1035937872303685643) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 9150503894947532996662) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 6493920523659648335884) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 87421711769747) (lf 1035913683047514136) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747322053) (lf 8634031099575349706824) (lf 117111747322053) (lf 117111747322053)) (node (lf 778327) (lf 828753600833699860) (lf 778327) (lf 778327)) (lf 3309873)) (node (node (lf 4362346521) (lf 1117018059967332376) (lf 4362346521) (lf 4362346521)) (node (lf 7969930299079227113608) (lf 9150612001129799385178) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6913040457) (lf 882806692772347936) (lf 6913040457) (lf 6913040457)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 10805821596) (lf 7527046286976412385308) (lf 10805821596) (lf 10805821596)) (node (lf 1663051) (lf 9150621013826612281444) (lf 1663051) (lf 1663051)) (node (lf 8121000009) (lf 7674701306558673305632) (lf 8121000009) (lf 8121000009))) (node (node (lf 1155211) (lf 85767678558219) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 981879282807078956) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 828752500516749320) (lf 16040714443) (lf 16040714443)) (node (lf 140753327751344) (lf 8191327243009885143088) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 14027202705) (lf 112155958018059) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287311014) (lf 981884780365398070) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526426882121) (lf 7453151215494289850380) (lf 66526426882121) (lf 66526426882121)) (lf 3514795)) (node (node (lf 10671579283) (lf 900814488306286616) (lf 10671579283) (lf 10671579283)) (node (lf 125907571875973) (lf 1053952271081717832) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610177917086) (lf 891813891221798932) (lf 122610177917086) (lf 122610177917086)) (lf 3244351))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 981870486714056732) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058123378647646346) (lf 5460866824533992112136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 7674593222366639472676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479093893) (lf 94563771711499) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 8486421102795223040044) (lf 3154468903) (lf 3154468903)) (node (lf 14027399313) (lf 828755799051681800) (lf 14027399313) (lf 14027399313)) (node (lf 958565) (lf 8191327250706466537534) (lf 958565) (lf 958565))) (node (node (lf 46731190542357) (lf 1053958868151468043) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592311) (lf 109956934729792) (lf 4362592311) (lf 4362592311)) (node (lf 136354006204616) (lf 7453205258689818394636) (lf 136354006204616) (lf 136354006204616)) (lf 3293455)) (node (node (lf 85837127663781805736230924) (lf 1035927976698888216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 8634031101774372962380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040483) (lf 7674584207470803320854) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 9150503880653881835548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 828743704423596040) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 828755801064947750) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 981884780365135883) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 972878683709308936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 1117012562409111559) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1035944469373550656) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 972878683977744396) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 2214846491) (lf 1026930672914726936) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 9150639015030982262860) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076771388835266596) (lf 7969849206241004863510) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375445))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 9150620974244193681436) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 8191029983444245594120) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 7305793449980110340134) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 126452897726528) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680279) (lf 1116992771199598646) (lf 34638307680279) (lf 34638307680279)) (node (lf 990909030104334484) (lf 7969903241739952013320) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105581)) (node (node (lf 18143619751945) (lf 1117021358502264843) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 1117021358502264896) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 7969669061156398088212) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 14966579351) (lf 119852807929880) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614661) (lf 1035947767908483158) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805726941383) (lf 7969732118148251156512) (lf 135805726941383) (lf 135805726941383)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 720652914045222924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 7674728328156437577760) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 1026906483658555403) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 7527172396562072010796) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 7969732104954111623176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 891820490707484740) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 1035940071326973963) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 1116992771199778870) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 8781316788803793485836) (lf 8120901717) (lf 8120901717)) (lf 3227913)) (node (node (lf 8043492070650799079562) (lf 981879282806915096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 8634058121173113978952) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610177917086) (lf 7969885233938512265236) (lf 122610177917086) (lf 122610177917086)) (lf 3408193))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1116978477548437532) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 6493884492663606050824) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 828759099465662500) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7526974222789667537028) (lf 1035922479140667403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 8043735273822407524396) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 7231916385199915925512) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7969930296323065118788) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 125353386082390) (lf 10537312403) (lf 10537312403)) (node (lf 12819292335) (lf 1053952271081603136) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 7969732107153134878732) (lf 52232909905995) (lf 52232909905995)) (lf 3227925)) (node (node (lf 86322065875085) (lf 112155286831128) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007083520195) (lf 1035940071327055948) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504023779) (lf 7305658333195195957270) (lf 15504023779) (lf 15504023779)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 94560952975371) (lf 11074117765) (lf 11074117765)) (node (lf 319525) (lf 8486457122796149047324) (lf 319525) (lf 319525)) (node (lf 130306155323589) (lf 7674512142180183867400) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 7674638259462424887334) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 109960223064128) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510599237843) (lf 8191210127429340741640) (lf 121510599237843) (lf 121510599237843)) (lf 141303956054201)) (node (node (lf 100615985488019) (lf 1035953267681312868) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 125351037157440) (lf 13624713411) (lf 13624713411)) (node (lf 990912328639266970) (lf 8191246158425383026700) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326235)) (node (node (lf 4228112411) (lf 954875276826345496) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 1053958868151484500) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757741858980) (lf 8191246163922941165590) (lf 129757741858980) (lf 129757741858980)) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 136348770959384) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 7527091331768779194412) (lf 15772016811) (lf 15772016811)) (node (lf 5302214727) (lf 6125039683181291503624) (lf 5302214727) (lf 5302214727)) (node (lf 16040960209) (lf 7969930279830390702118) (lf 16040960209) (lf 16040960209))) (node (node (lf 3288604689) (lf 136348502523968) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 8412616117599299239990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 8781623031379431981064) (lf 48934106488855) (lf 48934106488855)) (lf 7449862207)) (node (node (lf 10330573015638421454868) (lf 85766202163224) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 97926681115943860034904068) (lf 8486421118188385828936) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832804045) (lf 6493974571253223391252) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 2214846489) (lf 136347495612440) (lf 2214846489) (lf 2214846489)) (node (lf 114912455614601) (lf 1053967664244621398) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720846534) (lf 7305658338692754096160) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 819740899860201500) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 792721503199559712) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164705535279146) (lf 8191246169420499304480) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 8412616112101741101100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436448785) (lf 828753600028393480) (lf 5436448785) (lf 5436448785)) (node (lf 811091) (lf 972886383511928902) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1117004865827602443) (lf 10403094675) (lf 10403094675)) (node (lf 1556634) (lf 9150566945342316298294) (lf 1556634) (lf 1556634)) (node (lf 66526426865689) (lf 6272586616372495335436) (lf 66526426865689) (lf 66526426865689)) (lf 3178765)) (node (node (lf 33537319477275) (lf 1116987273641295896) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412670170696942895236) (lf 9150611991234194735176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376005665) (lf 6125012669280108625942) (lf 6376005665) (lf 6376005665)) (lf 3522881))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 6912663591) (lf 8412616103305648078876) (lf 6912663591) (lf 6912663591)) (node (lf 100344237589254090412032012) (lf 7453115184498247565320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742797) (lf 8781442902787499622436) (lf 7315742797) (lf 7315742797))) (node (node (lf 647185) (lf 1116987274916986924) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 7969786148149640167432) (lf 14295916739) (lf 14295916739)) (node (lf 974935) (lf 8781587036667273412678) (lf 974935) (lf 974935))) (node (node (lf 117108525670533) (lf 128651921014870) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356260897) (lf 981896874993221696) (lf 35738356260897) (lf 35738356260897)) (node (lf 12765570287955624935450) (lf 7305658327697637818380) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277079)) (node (node (lf 121506840682645) (lf 125351036977176) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035937878814244998) (lf 8486484170782192386124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15772475619) (lf 8191102048734865047574) (lf 15772475619) (lf 15772475619)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 4295163915) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 1035913683047989276) (lf 3288637449) (lf 3288637449)) (node (lf 130305886822541) (lf 6051207670890045292552) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960551) (lf 882806693175001126) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 116557292929088) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 900819985864589366) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 7969876220142187741192) (lf 117112149942421) (lf 117112149942421)) (lf 136905708208312)) (node (node (lf 100066162565254) (lf 1117018059967332363) (lf 100066162565254) (lf 100066162565254)) (node (lf 14161600707) (lf 1026940568519524416) (lf 14161600707) (lf 14161600707)) (node (lf 6241869909) (lf 8781559983183671934988) (lf 6241869909) (lf 6241869909)) (lf 3473693)) (node (node (lf 10805829787) (lf 1035940071326973976) (lf 10805829787) (lf 10805829787)) (node (lf 5973286981) (lf 8634058127770183745620) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 7453205266386399789082) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 900799099506311300) (lf 85770967187484) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 7231844327605877866504) (lf 7449731143) (lf 7449731143)) (node (lf 16040730801) (lf 7969876238833885413418) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805715085) (lf 981894678989979720) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 8043699250522946633782) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 6051198665889813790732) (lf 1777753) (lf 1777753)) (lf 210014103650366)) (node (node (lf 10404098780955983101962) (lf 85767678558232) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 117111747289283) (lf 8043735289215570313288) (lf 117111747289283) (lf 117111747289283)) (node (lf 1826911) (lf 7969714097152671875092) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 2214830097) (lf 1117012562409111576) (lf 2214830097) (lf 2214830097)) (node (lf 119310502109321) (lf 1117021358502264918) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720617126) (lf 7674638256163890004000) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 1017906985415508131) (lf 9150404801462079504412) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 129207314768067) (lf 972865488294707232) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 8191327234213792120864) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95118293082253) (lf 900814488306286603) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 7822338316140471222316) (lf 3288719403) (lf 3288719403)) (node (lf 14027448521) (lf 7674593206973476683784) (lf 14027448521) (lf 14027448521)) (node (lf 2023635) (lf 999913478834339920) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1026937269984591883) (lf 14161240211) (lf 14161240211)) (node (lf 4362575917) (lf 9150620988537844842550) (lf 4362575917) (lf 4362575917)) (node (lf 136903762026697) (lf 6272613637970259607564) (lf 136903762026697) (lf 136903762026697)) (lf 3162383)) (node (node (lf 33537319477269) (lf 954863182198259736) (lf 33537319477269) (lf 33537319477269)) (node (lf 47834058006599) (lf 954875276960628812) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585318752055590944) (lf 7010483406417541988374) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 918820091662532636) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 5682263782215928414216) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 7969903257133114802212) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 954863185621057590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1053936877918928940) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 882806691161735176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 8191327257303536304202) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1026940568519524363) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779502624) (lf 1117004865827602496) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 121510733439131) (lf 7453250294686092181516) (lf 121510733439131) (lf 121510733439131)) (lf 3424537)) (node (node (lf 990879889489084556) (lf 918844280247222296) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453701) (lf 8634103159368411021388) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 855785094336987158) (lf 15772442787) (lf 15772442787)) (lf 3539277))) (node (node (node (lf 319495) (lf 116557292929048) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8634058096983858167836) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 7231799291609604079624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943847) (lf 972878685722574886) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187857) (lf 9328836672) (lf 1187857) (lf 1187857)) (node (lf 12349374612) (lf 981884780365217846) (lf 12349374612) (lf 12349374612)) (node (lf 121510330671253) (lf 7969885227341442498568) (lf 121510330671253) (lf 121510330671253)) (lf 893021)) (node (node (lf 48929945346069) (lf 1117019160485757030) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 1035953265466703936) (lf 1613893) (lf 1613893)) (node (lf 761933) (lf 6493929535256949604372) (lf 761933) (lf 761933)) (lf 3244321)) (node (node (lf 10671579287) (lf 1026937269984591896) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 909828290133966874) (lf 61029808136231) (lf 61029808136231)) (lf 3440987))) (node (node (node (lf 106507) (lf 918820090991050763) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651596) (lf 900814488306450476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989007) (lf 8191075019440519381000) (lf 14966989007) (lf 14966989007)) (node (lf 140753462198448) (lf 7674701315354766327856) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 11879456905) (lf 1053952273028038728) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 954863182332723254) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 828743704692031500) (lf 48934106603545) (lf 48934106603545)) (lf 3227907)) (node (node (lf 10671595675) (lf 1053928081825431576) (lf 10671595675) (lf 10671595675)) (node (lf 125907840344261) (lf 9150539933640156676168) (lf 125907840344261) (lf 125907840344261)) (node (lf 778319) (lf 7453232284685629177876) (lf 778319) (lf 778319)) (lf 3326257)) (node (node (lf 4362346513) (lf 1117019159478976536) (lf 4362346513) (lf 4362346513)) (node (lf 936859236700815496) (lf 8634112174264247173210) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 843877) (lf 891813892027105312) (lf 843877) (lf 843877)) (lf 3539301))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 88521290514576) (lf 8043555121041219354652) (lf 88521290514576) (lf 88521290514576)) (node (lf 58829979623499) (lf 9150639028225121796196) (lf 58829979623499) (lf 58829979623499)) (node (lf 991333) (lf 7969849211738563002400) (lf 991333) (lf 991333))) (node (node (lf 1269899) (lf 981870489734168604) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 1026915279751872556) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 7010501413119470108680) (lf 14966972615) (lf 14966972615)) (node (lf 974965) (lf 8781623053369664536624) (lf 974965) (lf 974965))) (node (node (lf 7674638256168252833928) (lf 981896874993221643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287310998) (lf 1026920777310191670) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106505241) (lf 7674512144379207122956) (lf 48934106505241) (lf 48934106505241)) (lf 3383707)) (node (node (lf 120407194820755) (lf 918828887084204056) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377247941) (lf 1117002666804428872) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967062686) (lf 999900282278887444) (lf 14967062686) (lf 14967062686)) (lf 3309887))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 1026906483658850332) (lf 15369281699) (lf 15369281699)) (node (lf 8634058124478159274122) (lf 5534653800828964536328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 7969741127546529169444) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112711552835717) (lf 981879285827190828) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 8633995055385167888428) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 7305676339897124077576) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 7674737355146901635140) (lf 958549) (lf 958549))) (node (node (lf 46730922074117) (lf 1117009263874179079) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362592303) (lf 981894675969933376) (lf 4362592303) (lf 4362592303)) (node (lf 16644776136) (lf 7969714092754625363980) (lf 16644776136) (lf 16644776136)) (lf 3326223)) (node (node (lf 88521223397525) (lf 1053942375476805656) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 9150539935839179931724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 7969732112650693017622) (lf 7181475939) (lf 7181475939)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 9060220939) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 954848888681562140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 7010429355525432049672) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941733) (lf 828759099599880230) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 1026920777309929483) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 9150566939844758159404) (lf 4362477615) (lf 4362477615)) (node (lf 102762974708232082422267924) (lf 999900281473581064) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693419988264583256)) (node (node (lf 84023517438318590189256710) (lf 1117012563415990362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 1053958868151468096) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 999900281742016524) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244315)) (node (node (lf 2214846487) (lf 1035937872303685656) (lf 2214846487) (lf 2214846487)) (node (lf 5436416071) (lf 981901273039814740) (lf 5436416071) (lf 5436416071)) (node (lf 125909316706469) (lf 7969876227838769135638) (lf 125909316706469) (lf 125909316706469)) (lf 3391829))) (node (node (node (lf 1630343) (lf 126450682494987) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 9150638988642703196188) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 7010456377123196321800) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 7674737338654227218470) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731785) (lf 126450682822667) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 7527172402059630149686) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573102740) (lf 7969930263337716285448) (lf 990910679573102740) (lf 990910679573102740)) (lf 2105565)) (node (node (lf 48930482233365) (lf 1117021359777448042) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042021381) (lf 7822338331533634011208) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832853205) (lf 8191029990041315360788) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 14966841503) (lf 125351037157400) (lf 14966841503) (lf 14966841503)) (node (lf 119310502125765) (lf 1053962166686400598) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805726941351) (lf 8191093047033168429088) (lf 135805726941351) (lf 135805726941351)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 819740898383806492) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 792710508083281932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 7969876233336327274528) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42333143932933) (lf 1035913685262712860) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 7822320301741961707564) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8191093033839028895752) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 936856486981271620) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 1053954470104891403) (lf 3422740499) (lf 3422740499)) (node (lf 16644513974) (lf 8412697182392592056374) (lf 16644513974) (lf 16644513974)) (node (lf 5973385241) (lf 5903633720499123699724) (lf 5973385241) (lf 5973385241)) (lf 3260681)) (node (node (lf 1286173) (lf 1026915279751708696) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 9150566955237920948296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376103969) (lf 7674755343157132083220) (lf 6376103969) (lf 6376103969)) (lf 3440961))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 7527172387765978988572) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 828739306377019400) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 7010555471708161441828) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046280383705464964) (lf 1053936880133685292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 8412670155297269645356) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 7305703361494888349704) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 8191327254005001420868) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 126452897726550) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292319) (lf 1117002666804314176) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 6494001588452941152268) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 121506572230805) (lf 116553870213144) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486189767) (lf 1053954470104973388) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772459235) (lf 7453232285785140805654) (lf 15772459235) (lf 15772459235)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 100064618266648) (lf 13221601413) (lf 13221601413)) (node (lf 3288653833) (lf 9150539909450900865052) (lf 3288653833) (lf 3288653833)) (node (lf 114912724033677) (lf 7969660047360073564168) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 7969786164642314584102) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 109955995140107) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 8634112148975479734316) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 7305793433487435923464) (lf 119311307530437) (lf 119311307530437)) (lf 140754200477912)) (node (node (lf 819742003734659206) (lf 1035953265466703883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161584323) (lf 126450683002944) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 7674755338759085572108) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375389)) (node (node (lf 6375596059) (lf 112155958018072) (lf 6375596059) (lf 6375596059)) (node (lf 4899528713) (lf 1117009263874195540) (lf 4899528713) (lf 4899528713)) (node (lf 125909249589412) (lf 8191291199919214952470) (lf 125909249589412) (lf 125909249589412)) (lf 3539285))) (node (node (node (lf 110510650499205) (lf 774704900767711243) (lf 110510650499205) (lf 110510650499205)) (node (lf 15771984035) (lf 7822239236948668891180) (lf 15771984035) (lf 15771984035)) (node (lf 6375989323) (lf 6493974564656153624584) (lf 6375989323) (lf 6375989323)) (node (lf 16040960177) (lf 8191291208715307974694) (lf 16040960177) (lf 16040960177))) (node (node (lf 5436088337) (lf 136347495432203) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 8486403093894271664182) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641372183) (lf 5534689831825006821388) (lf 52232641372183) (lf 52232641372183)) (lf 210014640652382)) (node (node (lf 10330573015638421454856) (lf 900805692213133336) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 112713432342723) (lf 8633995070778330677320) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832803997) (lf 828750302298767380) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 4362346527) (lf 1026940568519524376) (lf 4362346527) (lf 4362346527)) (node (lf 119310502125705) (lf 1117018059967332438) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720846502) (lf 7674593220167616217120) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 8043600157037493141532) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 882793495747133472) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355929156955920744490) (lf 8191264183819008819232) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 8486403088396713525292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396576851988690042896) (lf 7010510420318724866056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 1071965575314260038) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 116557292945492) (lf 14161191059) (lf 14161191059)) (node (lf 12752076954) (lf 8486529194683838267446) (lf 12752076954) (lf 12752076954)) (node (lf 8120901705) (lf 828747003226963980) (lf 8120901705) (lf 8120901705)) (lf 3195149)) (node (node (lf 15944730714125) (lf 100059853537304) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 8634112164368642523208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 5973352481) (lf 6125039690877872898070) (lf 5973352481) (lf 5973352481)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 8486403079600620503068) (lf 30239724199971) (lf 30239724199971)) (node (lf 100344827939109294114947084) (lf 7674476113383164837896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 855785095276511268) (lf 7315742765) (lf 7315742765))) (node (node (lf 385035) (lf 100064618348598) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 981879282807259180) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 8191147077034557440008) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 8191327255104513048646) (lf 974903) (lf 974903))) (node (node (lf 14295474325) (lf 128649974693899) (lf 14295474325) (lf 14295474325)) (node (lf 35738356162593) (lf 1026932871938015296) (lf 35738356162593) (lf 35738356162593)) (node (lf 12765561280206010400794) (lf 8191102043237306908684) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293463)) (node (node (lf 121506572181645) (lf 126450682822680) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177416278150) (lf 8634058123372137234508) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15504007363) (lf 7674638250666331865110) (lf 15504007363) (lf 15504007363)) (lf 3440973))) (node (node (node (lf 1105927) (lf 109960223064088) (lf 1105927) (lf 1105927)) (node (lf 401445) (lf 1116978477548617756) (lf 401445) (lf 401445)) (node (lf 8707854109071898132676) (lf 6124994647185017716744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960527) (lf 891813892429758502) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 116553870213131) (lf 1695903) (lf 1695903)) (node (lf 12416491669) (lf 918834384642506806) (lf 12416491669) (lf 12416491669)) (node (lf 121510599237829) (lf 8781532959386884407304) (lf 121510599237829) (lf 121510599237829)) (lf 140754200232120)) (node (node (lf 819742003734659206) (lf 1117018061242564708) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 1035947767908483136) (lf 15235342531) (lf 15235342531)) (node (lf 6241869901) (lf 8191327223218675843084) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 10805829783) (lf 1117004865827602456) (lf 10805829783) (lf 10805829783)) (node (lf 48933166948361) (lf 9150566961834990714964) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 7969714100451206758426) (lf 7449927751) (lf 7449927751)) (lf 3490135))) (node (node (node (lf 109960357789828) (lf 85766202163211) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055082509) (lf 8486322023603420708908) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7305631303900850290696) (lf 7449862223) (lf 7449862223)) (node (lf 15906513073) (lf 855785096081817648) (lf 15906513073) (lf 15906513073))) (node (node (lf 11879456909) (lf 1026930675263766600) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 8412634131997808754742) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 6124985642184786214924) (lf 5973401685) (lf 5973401685)) (lf 2105593)) (node (node (lf 85232590831888008332066826) (lf 981870486713761816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 8412670170690432434248) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376087639) (lf 8191075026037589147668) (lf 6376087639) (lf 6376087639)) (lf 3178801)) (node (node (lf 4362346525) (lf 1035953265466703896) (lf 4362346525) (lf 4362346525)) (node (lf 119311039013001) (lf 8486529214475047567450) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870067985174806694) (lf 7969786161343779700768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 900805692213428252) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 101166210785318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 8781623044573571514400) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479126669) (lf 900814492802809900) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 918828887755554860) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 7969741112153366380552) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 999917876880851032) (lf 1859795) (lf 1859795))) (node (node (lf 945840594210685075) (lf 1035944471588290644) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4362575901) (lf 9150639002936354357302) (lf 4362575901) (lf 4362575901)) (node (lf 136354006204616) (lf 828750301761896460) (lf 136354006204616) (lf 136354006204616)) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 100061329932312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687899719) (lf 8043735291414593568844) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585318751787155488) (lf 7674566193072293806102) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 8043699236229295472668) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301387) (lf 5903624711100845686792) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941739) (lf 7969930278730879074340) (lf 1941739) (lf 1941739))) (node (node (lf 1187979) (lf 100064618528822) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1116987273641639980) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 891813890416492552) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8191327260602071187536) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836387863) (lf 1035947767908483083) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441187619047604256) (lf 116554004594752) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 121510733373595) (lf 8191120057635816423436) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 990878240020267148) (lf 954873077803057176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 9150611993433217990732) (lf 48933166964805) (lf 48933166964805)) (node (lf 8634112179769926238370) (lf 891813891356016662) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833))) (node (node (node (lf 581639) (lf 9060401176) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 9150566931048665137180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854107422429315212) (lf 7305586267904576503816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 999900283486847014) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 119855827861568) (lf 1140957193) (lf 1140957193)) (node (lf 1343636) (lf 1026920777310011446) (lf 1343636) (lf 1343636)) (node (lf 990910679573217476) (lf 8191246156226359771144) (lf 990910679573217476) (lf 990910679573217476)) (lf 892989)) (node (node (lf 18143619768329) (lf 1117019159478976523) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412161093) (lf 1053967664244621376) (lf 46734412161093) (lf 46734412161093)) (node (lf 761885) (lf 828744804740546580) (lf 761885) (lf 761885)) (lf 3211559)) (node (node (lf 12819095707) (lf 1035944469373550616) (lf 12819095707) (lf 12819095707)) (node (lf 5436416009) (lf 9150621005030519259220) (lf 5436416009) (lf 5436416009)) (node (lf 131407143526599) (lf 8191327230915257237530) (lf 131407143526599) (lf 131407143526599)) (lf 3473755))) (node (node (node (lf 221195) (lf 954848891969896476) (lf 221195) (lf 221195)) (node (lf 90673421238057828838834188) (lf 918828887084367916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730831) (lf 8781370829800298774536) (lf 16040730831) (lf 16040730831)) (node (lf 130857723101360) (lf 7969885249331675054128) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14026940553) (lf 1117002667811340360) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322663) (lf 8043735279319965663286) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 7010429357724455305228) (lf 5973401673) (lf 5973401673)) (lf 3318163)) (node (node (lf 10537361555) (lf 1116978477548142616) (lf 10537361555) (lf 10537361555)) (node (lf 112713432342661) (lf 981894675970048072) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 7969741118750436147220) (lf 778271) (lf 778271)) (lf 3359031)) (node (node (lf 87045020344130017658339344) (lf 1117021358502264856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 972888033719779464) (lf 9150621008329054142554) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121016393) (lf 936849888300892192) (lf 8121016393) (lf 8121016393)) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (node (lf 10805821584) (lf 8412490002516081475612) (lf 10805821584) (lf 10805821584)) (node (lf 58829979639883) (lf 9150639029324633423974) (lf 58829979639883) (lf 58829979639883)) (node (lf 827465) (lf 8191210140623480274976) (lf 827465) (lf 827465))) (node (node (lf 1400971) (lf 981870486713761803) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1035922479140831276) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 7305649318299359805448) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 891817192172601406) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1026932871938015243) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 1035927976699150390) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426882073) (lf 7969660049559096819724) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 14698143899) (lf 954857684640038936) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289221) (lf 8412697192288196706376) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610177917086) (lf 7969876226739257507860) (lf 122610177917086) (lf 122610177917086)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 1035913683047809052) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 5903588682303826657288) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690218) (lf 8191102056431446442020) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112711552966797) (lf 1026915279751708683) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 9150503889449974857772) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 828759097586614280) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 1117009264881107028) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362592287) (lf 1026930672914726976) (lf 4362592287) (lf 4362592287)) (node (lf 136354006204616) (lf 8191075021639542636556) (lf 136354006204616) (lf 136354006204616)) (lf 3178773)) (node (node (lf 88521223397517) (lf 1116992771199516696) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 981896874993303628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 8191093041535610290198) (lf 7181492323) (lf 7181492323)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 85770966892568) (lf 13221568645) (lf 13221568645)) (node (lf 3288653861) (lf 8043735265026314502172) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871693) (lf 7305577260705321746440) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941709) (lf 7010555472807673069606) (lf 1941709) (lf 1941709))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 8486529189186280128556) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726246480931749908) (lf 7674701293364533772296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141303956299961)) (node (node (lf 84023517546408279848181766) (lf 1117012562409111563) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 1117009263874179136) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 7453340366678639755276) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277083)) (node (node (lf 4228128799) (lf 1053952271081603096) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 1026937269984608340) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497435301) (lf 8191237156723686408214) (lf 130307497435301) (lf 130307497435301)) (lf 3424597))) (node (node (node (lf 1122313) (lf 136348502523928) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 819749694476828716) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 7674539163777948139528) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 7969885243834116915238) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 128649974513675) (lf 3288473609) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 7822320307239519846454) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232775721031) (lf 8191291192222633558024) (lf 52232775721031) (lf 52232775721031)) (lf 1941725)) (node (node (lf 48929945329673) (lf 774704900767711256) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926090784102505085681668) (lf 8043699260418551283784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853197) (lf 7969687075554907602964) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 1318945) (lf 126450683002904) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 1117012562409111638) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143297191) (lf 6494001599448057430048) (lf 131407143297191) (lf 131407143297191)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 7379517370382741323804) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 999876090942701580) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164705535475786) (lf 7674737335355692335136) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 900814489246040108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465229) (lf 8781388844198808289288) (lf 5436465229) (lf 5436465229)) (node (lf 974931) (lf 972885284000301124) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 1053954472319729740) (lf 5570224147) (lf 5570224147)) (node (lf 12819194011) (lf 8486484158687564480566) (lf 12819194011) (lf 12819194011)) (node (lf 66526426865737) (lf 7453160222693544607756) (lf 66526426865737) (lf 66526426865737)) (lf 3293449)) (node (node (lf 18143888236565) (lf 1035922479140667416) (lf 18143888236565) (lf 18143888236565)) (node (lf 7822338331541218279556) (lf 8486529204579442917448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376071249) (lf 7969930269934786052116) (lf 6376071249) (lf 6376071249)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 7822320292945868685340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 7231754255613330292744) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 7674638258362913259556) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 1116987274648551468) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 8486457131592242069548) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 7453277314084833198088) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 7969930297422576746566) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 126450683002891) (lf 14295408787) (lf 14295408787)) (node (lf 105015575691422) (lf 954875276826345536) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625001034) (lf 828753600296828940) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211543)) (node (node (lf 121506572230797) (lf 5771886616) (lf 121506572230797) (lf 121506572230797)) (node (lf 927851487757353094) (lf 1117004865827684428) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15369789635) (lf 7674593214670058078230) (lf 15369789635) (lf 15369789635)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 100059182202891) (lf 11074183301) (lf 11074183301)) (node (lf 401447) (lf 981870486714236956) (lf 401447) (lf 401447)) (node (lf 121510062301325) (lf 8191020976244990836744) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 8191147093527231856678) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 112159246352448) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 7453367386077380771848) (lf 119311307530389) (lf 119311307530389)) (lf 140754200477880)) (node (node (lf 86871553228934) (lf 1053967664244621323) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235326147) (lf 128649974693952) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 7969903243938975268876) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 4228112407) (lf 981896874993221656) (lf 4228112407) (lf 4228112407)) (node (lf 5436416069) (lf 8412697198885266473044) (lf 5436416069) (lf 5436416069)) (node (lf 1062975421309026468) (lf 8191327228716233981974) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359063))) (node (node (node (lf 79174032212100) (lf 819740903148535836) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 819749695953223724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 828750301493461000) (lf 7449731147) (lf 7449731147)) (node (lf 17248936145) (lf 8191327237512327004198) (lf 17248936145) (lf 17248936145))) (node (node (lf 5436219409) (lf 954873081225707592) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 9150485880549023481910) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 5682263784414951669772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640652350)) (node (node (lf 10330573015638421438472) (lf 918820090991050776) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853827) (lf 9150503904843137646664) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832738461) (lf 7305631310497920057364) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 35736342732825) (lf 1035947767908483096) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013061) (lf 1053968763756265558) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071983720075411622) (lf 7969741125347505913888) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 8412535038512355262492) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 909815093511405600) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355938164155175485482) (lf 7969930276531855818784) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95117487743109) (lf 94562295316491) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 8633977040986658373676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858317001) (lf 7231871349203642138632) (lf 114912858317001) (lf 114912858317001)) (node (lf 13651122103079349665842) (lf 999910180299456586) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10403111059) (lf 981901276059746388) (lf 10403111059) (lf 10403111059)) (node (lf 1392794) (lf 8634103147273783115830) (lf 1392794) (lf 1392794)) (node (lf 5973286937) (lf 7453178237092054122508) (lf 5973286937) (lf 5973286937)) (lf 3244301)) (node (node (lf 33537051025429) (lf 900819985864507416) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670172896167501956) (lf 9150620998433449492552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585318752055656528) (lf 6493974572352735019030) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9150485866255372320796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 7969624018563054534664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 7674701308757696561188) (lf 7315693645) (lf 7315693645))) (node (node (lf 385031) (lf 100059853537291) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 1026915279752052780) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 8781442887394336833544) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 8781650087062056714310) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408773) (lf 136348502523990) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702576) (lf 1035940071326974016) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287405265141786) (lf 828755799320117260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 128649974513688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177349128326) (lf 9150566957436944203852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007331) (lf 7969786155846221561878) (lf 15504007331) (lf 15504007331)) (lf 3457357))) (node (node (node (lf 73735) (lf 109960491499544) (lf 73735) (lf 73735)) (node (lf 303113) (lf 8412697168098940895260) (lf 303113) (lf 303113)) (node (lf 8117504253868195217548) (lf 6493929528659879837704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 909828290939273254) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695919) (lf 9060401216) (lf 1695919) (lf 1695919)) (node (lf 1507492) (lf 954863182198341686) (lf 1507492) (lf 1507492)) (node (lf 121510599237781) (lf 7453376393276635529224) (lf 121510599237781) (lf 121510599237781)) (lf 958573)) (node (node (lf 18143619768341) (lf 1053968763756265483) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 1053962166686400576) (lf 14161633475) (lf 14161633475)) (node (lf 6241869853) (lf 8781650055176219508748) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 12819112095) (lf 116554004594712) (lf 12819112095) (lf 12819112095)) (node (lf 4899512329) (lf 8486529211176512684116) (lf 4899512329) (lf 4899512329)) (node (lf 7449927719) (lf 828753601236353050) (lf 7449927719) (lf 7449927719)) (lf 3359067))) (node (node (node (lf 109960827576454) (lf 900805696441352220) (lf 109960827576454) (lf 109960827576454)) (node (lf 90671650296583557193433100) (lf 8633895976193365557292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448523) (lf 7674566185375712411656) (lf 14027448523) (lf 14027448523)) (node (lf 17248690353) (lf 972878686393663536) (lf 17248690353) (lf 17248690353))) (node (node (lf 14026940557) (lf 1035937874518523976) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 8486421108292781178934) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 6272559594774731063308) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 10404368998033136959498) (lf 1026906483658555416) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 8486457146985404858440) (lf 125908377182403) (lf 125908377182403)) (node (lf 778331) (lf 6494001592850987663380) (lf 778331) (lf 778331)) (lf 3244337)) (node (node (lf 2214797329) (lf 1053967664244621336) (lf 2214797329) (lf 2214797329)) (node (lf 972891882211819716) (lf 8634103167064992415834) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121016421) (lf 855785095008075808) (lf 8121016421) (lf 8121016421)) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 6778363941) (lf 954848888547180572) (lf 6778363941) (lf 6778363941)) (node (lf 8634004080183119200394) (lf 999910175803162698) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 6494001601647080685604) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552868493) (lf 918828891043889196) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 8043699245025388494892) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 8191102041038283653128) (lf 114912724066449) (lf 114912724066449)) (node (lf 16510632146) (lf 7969930293024530235454) (lf 16510632146) (lf 16510632146))) (node (node (lf 1220629) (lf 1035944469373550603) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 918844280247222336) (lf 4094009373) (lf 4094009373)) (node (lf 14564360392) (lf 7010483400919983849484) (lf 14564360392) (lf 14564360392)) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 981884780365135896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 8412670172889455689804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585317652275527712) (lf 7969714098252183502870) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 8412634117704157593628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 6124985639985762959368) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 8191327236412815376420) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 100061329932299) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 909828288926007304) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943)) (node (node (lf 47832447000599) (lf 1053962168632688730) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187618913386528) (lf 981901273039798336) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245066907) (lf 8781415867995595816972) (lf 122610245066907) (lf 122610245066907)) (lf 3522841)) (node (node (lf 990879889489035404) (lf 109956934729752) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899528773) (lf 8634112166567665778764) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 972878684648833046) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 1122439) (lf 119855827861528) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 8486529180390187106332) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898083468) (lf 7674521149379438624776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 1071957877524906022) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731789) (lf 119852807749643) (lf 2214731789) (lf 2214731789)) (node (lf 12349374612) (lf 1035927976698970166) (lf 12349374612) (lf 12349374612)) (node (lf 990910679573217428) (lf 8781541966586139164680) (lf 990910679573217428) (lf 990910679573217428)) (lf 761917)) (node (node (lf 48930482233367) (lf 1117019160754192486) (lf 48930482233367) (lf 48930482233367)) (node (lf 55530505183301) (lf 1117018059967332416) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241820749) (lf 7305586274501646270484) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 14966579355) (lf 1053958868151468056) (lf 14966579355) (lf 14966579355)) (node (lf 5973286921) (lf 9150639019429028773972) (lf 5973286921) (lf 5973286921)) (node (lf 131407143526567) (lf 6125057710773940551712) (lf 131407143526567) (lf 131407143526567)) (lf 3490139))) (node (node (node (lf 352267) (lf 954848888546885643) (lf 352267) (lf 352267)) (node (lf 90673421238059478307602444) (lf 954857684640202796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (node (lf 1153052362329948336) (lf 7969930285327948841008) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11879587985) (lf 954875280248963148) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 8412670160794827784246) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 7231790286609372577804) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 120407060603027) (lf 819749693805658136) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377215173) (lf 1026930672914841672) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087639) (lf 7453250299084138692628) (lf 6376087639) (lf 6376087639)) (lf 3408183)) (node (node (lf 88521290514576) (lf 6715389547731715719196) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211819656) (lf 9150639022727563657306) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 991335) (lf 972878685319921696) (lf 991335) (lf 991335)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p35483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca768c0851da1062e042818a876701941d943b580ca0ed21d7c065075d40e635d8f7e9e2f0d4478b4efd808a3bf2764c0631d911d6e3ad81fca06f16e4017476f90221dba1dbc065076d40d67d68782a067190c14947858fc61e12818c57915691ebe3c387aea05f127422a4741904a1d02816c08503be4002815c113005d40a6107822ea04f0aec334472180be011403940bb8e4202ea7e4c04100be3f22782c0451e0940960228f2ca047040c23c80d8a003040c7dec47b01b101be00f801900dd1cc67de80948e3f015c05d80570e3e205c398900102851ef63ce87068e3702ec3de871aa043015c04086ff2015407e3a1879e8beb3cac2fa5003868e400a80ec57917c9406e08190188f5b209c3d65019810e0abc06c44218112108280bc2cf01b1405607f82009f5702ec7d581448f4302ec38d871f104a205c38387a100d600141cf442581121092809c06305620362808c48d0d051ffe3ff882d201f20ec3765009a0121092805c46300ae0d1c805500d80ae402e1e383a08f7b20943de8494a013008406c47258e4a02ea803c4d90a4d401602b815d0289400e306840ca0030b8411e4fff8e3602ea7fec13509c53fee02b803907ae01aa7fccfad0e891d9e3f187669fef0ad43344ff580c2078c0a7479b902e1e6a3d3c7870f4d3ef67de80ba8e3b1c7405d4ff3856a19e27f8cfe1067d3fbe07a82d09fdb0dc4775480b841e202a7f5c05701ba02440358fe98e161c5a7f3c551095a15d42984f9b80c63e6a12ec07f04b93f9618d82c7067d3e4e02f80431f253f5602f8fd48e331f043c387189fc703d414682d09f83020c07a828d1f813f8640e878c9fbf0ac411e4fdd8dc2206c416882a9fb703040668fb28d8b1a8425585130aa61b127cdc2b11f353cee79d85989fb320ec3ecc82d0fb1207640f881c8e471c8c05d4fd78faa1fb442047c5905a1f127eac0fb1f653f4e35985790de13f4611782dc9f9f11f406c4fcd8912161a7ddc0f11f75053603081e102993f2e10685db046d1d7e40b875e8e17205c3854fc981e201ba7e3c05901763eac0a44fc58202081a038c04300e11c5641387149dc71a5c3708ee310253f0e37888378dc23b8c41b4fc1809602a27dfc0bb01263ef638d88250e253eee041804101511bfe3d380bb0dfe1c927dcc71f01753ede40b87a09f6b0d1c27683a69f67010c0374fb181123ebe23b80d88ef31de405d4fad902e1cc27d5c731102e1c7a3bcc7211e42050a37ec6fd0ef11cb6412872c90170af403182ef04791d1e40587469f5307240a14743904e1d0a3cec8250f391d8606082d08e671ccc40587609f4f1cb441287068e53209c3944f1581123c523b1c6fd0ec53e9641d8fa3905a1ffa0a6c2f102993e863b180bb0dfa1c8a7cfc3f300e93e7603182bd1f37083c11e407580be01d27ccc30b0d9d3e5e03182bd041e08fa779c0471de53e5619086ee9f2703e40374f91890a162a7c7c3791f1b15ac26e4f8b842e1a7a381c51b0d991b1626187cb0d8a1c0c4104f898aba07c42cc4f87813a117a382c8190e0a20dc7c2c6a90de13d7e08082048b371b842cd8f5f10551b4635e86d09f071af437a86d186161b427c0c7eb0e061e4419c4f7f8dea1b327bec11f1ea53dee78c802e9ef307e428085989eef166435284a90fd21f1c2614f758f123dce38288371edd3dc6108804b045d3dbe35a86f09edb04d426f4f6b86721b7c2cc4f698f121df641c877c9ecf035c2c44f6583ca0cba7b1c5971ec31f147afc82d0fcd3d7635086c49eb7191c7acc5670dd13d5e2b78f558c8e1ba27a9c30b05b11f1e40f87c69ea305bc39ec7030e793d3e027822e9e9b1f0c3ebc8390fad1c0607f82d085d71c043c082ea9e971f0c3e7c8390f9d3d26014802b0b793d1e35c8501027e13c27a2c2b704dd3d0e2b5864b070a11527a0c6411e7f159c20b84549e7b165c79dc81d103e1fa279cc5c90dce137279bc6b506460ba279ac6a509ee12a42604f33802e00ac1c74f3184220c5a797c313062e021c10882b904dd3cb602f80fb00dd3bee1a88efa9e57022423f835108493ca67948e11078a385a794c3d90792383a793cf2719ca0f1466d4f2787b20f2466c4f25818203142c3407180be03e40384f238f463c8640587329e3f021c18b4f1d819603440174f1b8dc21fd440f882e9e33084c34f4f1780ca11fc1d74f1589021092789c0650d9a1aec1db4f118cf21a0c15a8f0f89120362786c11509753c2e0ec85829e131aec3694f078aee166a782c0f91e07017c0374f01822204e2104c0bf019a0812101c2090182080a77fc0d304093bf602f80fb00e53bee044847f08393be60ec82009de302241a58ef08b0b11e403283e306920ec22c0c58501aa160277bc1d908f6161a77ac05f08f20fac1d84ef380be03f41f880709de310ec23b841c9ddf11e41f583ae9ddb1b8419b882b105a1e2a775c22d044a00ba774c6af0a321b12773c56f0dd13b962aa84050c6614bc37087d71dc720e441447f3905a1fca770c2791dbf1b843b7881110613b762aa84050a693b6e2a885309db31bbc76bc8191dab20e441b4ed38d421ab428386c49da3046c0c54ecf8d3a1a6c2f885eb057e08f2766c6a10d5e1b12765c4b3096a00ba764c215056e0912763c5511d8b15d4761c4ad0a5d3b0627f851516453afe5a884fd1659) (ReplayFast.packedGroup 6 0x448440d87d900fa3b4c3d99119123e430c49e85590c8a142c40c8ed51f461f143a7807f0982129c3499145121644f44ab86150c6a22ac8a6d14b111e434c472514b8ace029c8a4c181037944f62b386a90b5a105c2a2913d0c49451e32886eca28b3b4c890881b0f661f6488c891f0ab21914040807b086e18cc31d8957115616b48a0c2290b95446603e808100f6450488c911b127a1594271835b06fe0e1447c890b2287124421951418a9e15442ad893d121612c41c284e2a2431aa48908f5ca27f0dfc272513d8ca215cc376513b902a200c30a51378d3a172c2e48053069a0e3a769ced3226e156448f5137826a44dc4475139870a173a89bc55d1da544d61338316a26716b43125131864244be0c08312a25b159c20b8544a2571d5441751298ffa1ec2893c7c50af244963f38596a24707c44324ed39da6448628c88649e730dfc79c511f826a223a88ec5b1005d3b4e432892f0af23b4c41087eb0b3207e4472511b8aee14ca88cc07d0102129c25885351279445e7c48864a22b1f6c889c7c70985444630a8956a21f0d6c040807f085e0d8c30a894d0c8a443683c8956a2170c8418951098d523d72883c569220b06042a35103903a130c3478f5ca20307e42cf50ff8266138a87ec5b10b5e00ba869c55d21a543ee3fe8828a1f312342cb50f7891a167a87ac4b10a8943ce34d8544a1e30d8c48f5017859a405a861c553218543be7f08338a1db04d416e50c78c5e431a875c62f0dd143a603e80810ada15a449e90c3123d439e1338626a1cb223c871c31d11c943861338310a1bf146c7bf50dd842209ba86dc6410c96255c4a690d9810201fc86250d78c5e020403d807f0dbe156c485864f0c82192c4558957129a169430a88070ee6435610f827ca1a701f403d90d1863a433e0fa819ea19b3f9c865c7db219320747ae50c7810201fc322863d129a255c862c5a50c29430e2558534a183020c07980d8a17f159c2a550bd809a02aa85dc7150f3d42e60ec81011f7942de02c84ed104e3c8c0a450b5853e0cd419450b38b661892858c29f066a1c8c3c28328a15f00e41e083a1215b1ef403550ab808202aa854c64f08b914fe29f8ed0a14f175432c50a5839e0b940a150a381c600f42188094a14319b4374509f83aa081a84ec1d7040d426e1fa8076a13307942c450378b7640da84bc02b022a0edc84ac5dd0bc61a7a849c083037942462b686e8a11f0d541a9869ea11b3ed41c7508b88f20ec2844c4ab0a5d421e1f68072a10b00cc1e88431210701ac7f4cfe9012542060f18154a0ff190431550658c7a419283ec65d0c5105360a6907b802e3c0a83cc5ad0b9141de15a82d0a0eb19dc33a86e8a0e7035c25250718ad61ba20e5c1cb02e541be15981e520013c3e0f28f0ea0db0d0c1cf506b8cba0362834cfb50725419e2af86e09e1f0b0478750658b5a18aa831c72b0e2d418631e862aa0bf12141d747278e4e049a7f5c70b0e563eb47f5806aa0bb042c0b9505b8862024a82cc56b09bd415e23c83aea0ab11e4252505381ee06d422780aaa0a300fc093504f86920e3a826c02d0721412e78c822e8e4f1cb4393504989da0522823c1451ff205d2822c349076d410e2e983b6a083121c1a483b0a07f0114781503d8bb2408e1a183a0a04311e41db500d8f261b82802c49d0d053c6e78d840aa007192c7734fff81ee11340564feb825213dc0a24fcb8dc21e4c19c4fb5869e0d3434f4fb388d2125278fc2c1065d3b0637a86d49d7f010c7814839905e1fac2cb483582021292419c15d1f511c7e031871e8e6301ec398483188d64082416c081200520ae02e8fca904f11b47da482580f63faa40fc0851e3d205e7608ebe90230194811480f838a40122e1c465201901ae02b806a88171a8c2e1417380fa05ca04ac07b012905d603e817482ef01f40bb43a380ba0e8a1d0c05d0741024603d8090874f0204205439f80ba0e7a1d2c05d074d08de02e83a480b7016c11b414980b205220a2c0590289051e02c8146828701640a1440981021022049c07b0125131635284c489931a9426444c78d4a131a261c6a50985097e03f825e881b020420644c18d4a1302406c0611f651f4e40f87d28f53207c3d44781903e1e0239dc81f0e751fd640f87f4901320b441547b3905a1eca3b5c82d0ed51d3e416874e8023205c008472b902e1caa3f6c8251ffd1bde41286f68f5720944044795904a1eaa3c9c7950f251dce3ca87728eaf1e543ab473f8f2a1cfa3f5c7ed0fd51f7e3f687de8fab1fb43ea47cb8fda1f2a3dcc7ed0f711d563f687549007204440147b790221eda3fbc8110fed1bee41c86fa8ffb20e43fe47878f0e203a3e0c7870f811f8e3f1880c8df3209c37c4799904e1e62370c8350dc120be41986e0905720ac370482990521b8240ac8310dc1204e41786e08d2f205434b46fb90261a5a008c6fb00211be637c80108def1bdc008503b83960a941944fa9821601647d44fdf80c63f7a381c6bb0e053d160438f449ddf0194777441d81121072058c083016102b604180ac847b018c11e441f8112107a211c0890845091603182448483018c120423f80c608fa121c063048509be043826e876301941d8415380c2054a0aac06102a901de02f80768157020c05540a9810602a2057c083015d05460308150829f01840a7407380be)) (q (ReplayFast.packedGroup 6 0xcc2158092a0bb072482e514585660b428a1c2b3065d44fe3c987e0a2531fac4175123810e0ae406c511f9e563bec88bc6410c4d44467788d029ff304240858cee88a3114432480ac9f5701647d54173839205cc7fc8144a1e3014c01750e98b6a439635f869ea1c7027c14950db88e617541d050d981ae031411f801900e5435e0ed811702a9435624283b4886711fc21950c78c223dde1908ed384b60c42754c68d0dd9353e07a80ac92bb15bc05381be92af1b7c48f85790f86253676a86ec927b08cc728492f8dbe13d47bb491f895213d4261486589522192485c6df09ea23962bc8fd311571664447c7eb1081219627a8fd309861ed63e3883c8ee31bd436743978f6a223c87183970ee220121cbc93d072e1dc64ae87550ee10e5e4ae8397123e1a94432893d105d21961cb891f0dba21943ab87ef0f6a223c497857909ea445a432c95d0ee31ed4891888e8a6f0c847e9439792ba1ed4447807d00f61dc436e839709e624bc432857903e23e240cf874f0fcd0e5e3b888e5072e14dc2b5890b0c6e18cc4a689570b5a0dfc2e44537872e2574754894d0c6e14dc485837909c91dc64ae893d105e23943b8808100fe1a1c455911092bb1ed42ae888e915724f403d807f0d4625342d685cb043a08a413e88aa927b1ed487248e58f6a223c317864521b6253448586a321b2158c4ab882f0c860c7c45547b591ca1ed449e8ed312ba01f4040855122361f6c3ee87c71006353c48f84ab218e43544a686f51da62574366892f0d3213d42e4835b098143563da893d0aa2020403e911b0fba1edc40190c71a9e247c03d91690ade242c31b91449a9f020403e87b5127a154488d87dd0f6e23942b681351a9d3aa61cb864506fe39ce26e8e3b8d3a17226a7c397010201ec272913f06b60de44a6890b0c6e10da472c7b5127a2394279807d010215442bb911b0fb21f9c2cc81f910c934ae2588f8e91f30ae41974807896213723dac5691da625743da90d722cd1ed62b48ed312ba1bd4374862f0c92191486388ab129a200c8a786a3102914de769895d010201ec37a86e90c5e192432290c70c8e22ac4a68807100a242c3ab87b90f6a43c421b44438dea10d631e86e8872f3b4c4ae86f5072d10ce1a883b0872f0e5c08f88f900fa020403d84330a9e43a448f856b0ada1594485888f127a124488d87dd0fc21edc3ab84350dba0682219c4330c3622aa219d14f0866110c48f85371a55110e8a78397023e23e42218d4f06c234ae37486451299186e32486e88a6f137429b87dd0ede186a219c4331c76247c1cb84db1a5622ac32791689c7710cc69588ab0c9e45ac47c4d2b91f20e5c2198d2b123e110c8a78e3a888743a42214e3b86b623e41cb811f1a9f1a942ac85091a9345742644d2b870a35244a686a30c7204d444788e50aba44ac869461b8c7201ec03f90d488670e5c48584330c36158c88f47bb8c8a1a0a3dac11f00fa01ec3da461b86b601ec040890b072e10cc30d84370f761d5c69547b58f6a352618f911e9a572394869911e8f6b068488f461b89b6110e769895d0c5e459a219c90b072e0d6c08f88f9010201ec48f855f22861ed43e3915b09910e5e47c91570866110c8b686450c9e0e361c6801b072d114e3229166888723e48ab891f21d2110c1b0894d0c8a45a2221c8f922ae247c219850921d23b4c4ae807b00fe3524739828b22cd10ce47c9157123e14242ac90e91da62574040807b00fe22ac8b7894d06c218e42218ea91a9239cc8b3808100f6111c30d890b12ae1244219912921b1110e8b788f922ae247c284808100f634ac8b68053072e110c2298d4e9a5745bc4a688f922ae247c4558509043e020403d8d2b1c7601342228396a2df19148b6c8f922ae247c8b5d0e922d33b4c4ae91678dea1ba28b2c0f70159458e026844522c30d2c1c7515f8d9a1a642e5515d8f9620ba8acc64522b1456e2888864a1d3153c03e808100f614248ad90c321d224f44478567121612441ae84330f6a1f1c264812310c9456e2a7808100f61f743db915b127a159c485849106ba10ca8adc7db0f8e14242a786e50dce3b4c4ae84ab09820d6c1b0894d22b3172434c86cca2af01f4040807b221a24f48ab86e70a9e15ac485849122361f743db8435086618cc31b835b12ae41e44a65157a21a24f4040807b09ca137c29b892f0fb215fc3f391570b0215442cb8ebb1aaa1244222890aa2af141443251558aee44862a88598a21b159425884de9da73b4c40d91209da744344a68fa31da6255c8a6c63121b13b4e8aa910d129a18e4455863712161b6c3ec8ed322ae24f43a7914ca2af01f4040911aa2ab1f648aa85510ab615742ac893d1216223c48f84170a6e060485f51558fb21d3c350807d0102202488d893d229e22ac47290d3111e454e133914b83020c5a8a2c363086d14de03e8081094e12c449e892f0afe14da88cc6450dd1443e25884e2a21b448440d8fa30fb21ecc7699119123e19148a2835b2296242c88786332219443e1ad85590c8a020403d84350b921684887514b9da6452c8a788ab22a308a416e514f863623928a5d14506b6448440d87d91da61ecc88c891f0ab219143508809229622ac31a910ca2970204890881b0fb201f476987b32232247c861893d0e9e453c8a5888ea29f1564891c07d00f6448c0cf51458102) (q (ReplayFast.packedGroup 6 0x22d606680bf0d6e081c0688061116a16246d05233a466018402f80cd01a2162463152338d6e48cc09f88d7245e4902919c0cd017e081c068805f2466162463d52338d6e22d692788b4a45b033446380d10b1249228a3c06500c2017c1e28c5c90b3019402f83c518e91ade92292330d96231c35b924901a203342c3922d09223d6442c46b7a466491436486cb09e6231c246806500be214442a851b07f6217442d835b0952156426087c30f8a3b543f3859903ea211c032805f091a0fec7ab848d0042004c1ca920d10c6191435b91470cf1495e32285c8a4ab00e403583690f321c22929d24f117148b6248922c9adb018402f8d6ca4a315447e1524980ca017c1e283dd19b94916917925124924912928d24900be48bc674524d89521302924d249118e0f6c246806500be1654926816107fe2152927c6bd0616483a926c0cd017e081c925c061245e3682924c8c7019a02fc02f82070b2a48bc63d50af868642ba921c4f50a1223c291fc247049232ca463d22f118d39a673485010a2e23c2734c85509fa2172463c8c71cd248fc921924580c609447374e69918e48fc7349244a48f1e641b35245a486018403182511b6539a691f84eb118e490c031806504a239a2921c06500c2017c6748c6309d6337291fd23f11ae2174920c0cd017e017c0fc820718f548fe46b923f10ba033405f806103f2081c6d0523f918e235c06680bf040e21740fc81611c3548f62c48cc4a477330c0af8c589adb35746b68c4300c2017c91cc15718b135b60308d5d00be31ba6aecd6d02ba058c6ae4d6d9ada05646cc414980b61ccc0a452379dce2232918cc5f02ae312a917c0d1019a162290dc0d1017e12947588f58a387135c3744eb782ba3802758c0d1017e191c2524d8580c2017c627cc63189e31ea463d22f01a2033405f8589118e3ac41038d849d630c2c7584c4f82ae313a758c0cd01a2162491b80cf065e22d4758806100be318c1728cca9d63094491b4d8580c2017c63d92391b41231e37a922f019a03442c4923700ca48c491a88c71d623adc3358d85046622d490d4d8580be033405f806104021ba40d98cc51b8205646c248c7819a03442c48061118e470c4965239819a02fc0ae8207243548de06680bf00c6018402f8c9f1b6605741038df09ce33adc73485d51ce13ade2ec85d71d6d3ac603280631d621764736494d929a1f9291ac6bb0ee148be9179233a462213406880cf019a214419783230b123a22918c06300c21af4183522f89e61b2c917830b109948be42883231ede21043f585970a9e156c374922d8c8e2162915c3231ede48a619b92278f26210a45ac1f91169489642a81f9119535860ae81631ac1488e0fc88d6a44311243744e6580ca018c1e682511cc9487e635824f18d9487612882591bcd486e031805f1be2094463d521985020b4290bc5690dd135a6031805f1ad1485662082511aed484e42d81f911a53d2e7a584c09913388c1288c889b7b0194030805f1b7a32f40ae8dfaa42308a416b520f80c60184183520d80ca018c905c5ab0be1482638687a3078e0e7c002806aa40f188431185eaa16b071c85a520586860ef41cf51e98ada1372020c04123d13e7e0238f9ea407121c1d8520181aa031410351ff8cca16cc2f551fd818a030c33451fb888a1d661a5841c83fb1d640fe51f99f1608f28fbc0a91dce02b28fac52d02ed47ce0e4810b029147c61ac869ea3df150477d51ed8546016a340c05107220e5426c83fe8cfb19f43718680a3d7073c0a450478392042c0c78157208d47a60788072a3cf120c30e8359083d479640187dca3c7053c18451e192fe023c4b4502187fa408420051df808601d28eec51b1f1d448e0eb91228fff1ffc30748658ab221928edc6e7037606e402480aca3b316ac2e451d78f721fe28b0c5cb0b92014c8b04439902a1edc21c51d5825e0b728e9c5510aee14ba8e8c64f014e0a4a8e7c371070600ba8e6c32322d9472e02680b0a3931f0c3e784f0a38f158409191a6a38b022404285690a91470e09f8dc0a38344a42cc46978f961a5a8dfc56f08b5242631d8908a37b194437751bb8c7a22b632d867a9153022404386370c6622a483288aca373020c04390fb8c9a43ea8dbc083010a15b409a81bca36b432440951b38196031c04480850b121522881c559220546c640991af903a4422881c6a10a1620bc40987cb2205242604480870c6a18e448451ad880a14ba8d5c50d235312ac26151a3811202142b291a2a34f12a427d84c29ad335a41288c3ca34b101430a51a38962152a8d0c6e70375467e3248292a33b200c30850fb84520a52487d0fb0c212426487906512110bae175883ca33715dc2985113a226204a8aed15d098146660ca8d24a32f0adc10a823ea32b3fec8c9cfa702854646158917ea31f0134056518d8d1a1a4c277518b8c6a194c404883b22f1462610c869ea30f1a7c10c8316a30b3b1c27f857523071f643f38598a30301fc14d8722a2ff083c11f517d82163eaa8bdc5910b2a339a8bcc6b10ddd45de07f917583ae03628b9c0ff03b203628b8c487076945be01590e91d9604e28b6c31b067145ae2d2840aa2d3014c8344fdd9d9a0c6c7ee48018f8e2002856d0ad073d456e683816119d9455e7ec85308d2318b4320841c85db04040798d0485cf0b9c34882eca29f) (ReplayFast.packedGroup 6 0x2fc22684a498930f3401a4c3b89da2172442c1d109da05121edc021002610ec778910d071d00d692c8034848f0f5c61d4035848e00d4031806504a237aa01acc31006a399412341298ace116a048c715012100d601a81c5048e0184032806304a236aa01ac24704a2034405f83b9094a091c03283cb00c6395401a8d33089a0f5c731403580c201940318dab0212034405f84a5084e3ac40b180e5006a066462381290e2e12f47d68feb101e399c28e84c50d9615d4374921b0ade2212123c05f00ca018462e83cb07b6496463a81c50212055c0a2872f0772091c66c8c318b264722123c05f00ca31d406880bf094a3124123803b007e30c42268ccc848f109c38a805f00ca018462e810900c6326402a8c4718621134666843f048e335c652834518b5091e05f80130152018c032805f1932325c1418c87048e32b2623c199188d325e05f8013050e02a2624c4270e521c5402f806500c2317463a8157021206346248c31089a41446664c5b80fe083437c4c498076311e06f8092922b10b404948638b92167634e84e287b70f2c02f80650772033405f8e6919b6149426283db19b2164c1038c7487b7019402f8e6919b6149426285730a3e018462e811f01a202fc252856b24b231d40ab857510be12c42a2843b09c50f2e1dc80d1017e019402f859d07b60f2c48a8d6f094a3ac462d8c4700be019492c8c7500c63264624866f19be175c032806310c5316e032806300c2017c1df8c9718b613b42ec824f195619cc2f7892c9adf0f2c48a8d5f80ca017c66accd5199a0f3c66c4cd5878a497a625c3bf18b524561eb89149893470c9314c3b87ba3a9248ac06507960f3403182511cc51ade32291d887970f6c66a83cb079a017c1dc802100260e3c26c80d1017e1adc2528c4a87970f2c1ed83b9122a357c2ce8cd5079a017c2138471019a018c0308055003a312c61c8c3f089210ec2268c49068e1764413879f0f5a1024294852d1876062c92c81be9abf0f1466ac06500be357c6b78cd51b1135be1e583db0772008400984d9122a0e3a6afc3b907960f6c2ce857301a202fc2528449087624546c184cd0a8a01940308d5f00be311c92c8d6f02ba15dc42f4d8381a202fc252844922fa1ba4670c6cb0a4d245680386cb19c10f2e032805f0796492c65e43cb922a0f2c1e6805f00c6324c83a824f194d245602f89151b060f346604d83922a0f1c45a491580be019465e83dd1d210f2e1dc83db00ca1b9426a83cb079a499c6c143cb80be1354372926718850ef61de8cbd07aa3a2a1dec3cb077a32ea471c6ad1eb90f6e1ed8d8f0772034405f84a50892238c734806500be31346c583c11b0d238e6c786e707720f6c06880bf094a1b9493243db9b1e1674032926d11c649dc937917b07b649cc75743db87720194030924307aa0f6c7528dc909b613a448a526fa4ee0ee402f926f24860f2c1e184e7077a245426d8cd0a4df018c93783c71cd60b541248e3ca4ef033405f81b3040149ce2c98e109b1f49cc93b83cd1b1e01940318e7d049a399a93cce5b049a39da93bd273077239a4031805f196732cc1278c9ca4eb0f241e98ccc9b1f0ee473448e380ca238c6c78d8b07b636226c7c3cb078e363a471c06500be238c623526d80ca49b493a83cb078e3a6293ace9307b63a42939c06500be41d493892411e4d49c6032805f079a3c9a753c3d707be3a9a937c05f18f2164c672517b8ae6019402f8c7522f6336a933c0210026499a936c06500be32f466183c31981338626c926309b249aa61acce1085a30d28d4c553235149ae01080130726192c1c7526787260e3c3259262a4c30efc65d525b877e334a920c3dd07be3aba66ac3dd188d238e62683c31895167602f925b098a49042ce8c4d0be70ee4292459da482131492d91c907720194031805f19aa167466c8cdb1d62149c26b92610be6218e2f7886303f2238a930c05f00ca0ee466d8527026a17f49305241898a490266ac4c52482499c92d91c9098a49ac66a865100ca018c2ea85ef0c12256a66ac3b9098a017c93690070a4e135c66a925f1d6217ca66ac3bf19a949b602f82d5191549ae1dc805f24b6330c26283bf200e32ea2cec59d0fd21cec0b7860910cd499e92d84c507720f241df824b24cd49a62d585caa4cf018c02f8c9d200e325a4a5c5fd0c06252a932c56b24c700740098ee70271498644981f511d5497e1df8cd0a4bb1eb43ae525b877213141ef83cd0a4a034406680650b123ad2910c66f244117ce33786e88bdf17cc34c85eea4b30334929c0bf040d37460e28dd0a497019403182511ca904a60cc8128a4931aa43765245882e1892920c5150a2e219a919c5410b0d48b632780a708bd47269179248a2fb008400986470c8a0e42831c1c922f9231e2b286e88253024c83181289177191c31e841e916b019402f83c519791ade032805f078a311a262c6b7248a48b445a91c9027e131428d9252898b22d435b91c9027e48cc0ac815d248a13cc463848d00ca017c28f83fb06b6131492788ba898b12a426292238f8a1f9c909c5590b31472691986b7116a05640ae922d248a13cc463848d00ca017c478851b07f624541ad85590b323d8426448b5a46648b406680bf0d6e081c92284f3118e1234032805f116a492c91281630a360fec909835b24461ae425491c90989)))) (q (q (ReplayFast.packedGroup 6 0x1e2a952c0c125494ade2b5843b08ee137425984b108494ad60448ecb09ba137c1a592b3825a00ba958c7f520a54abe4478596a55b109423b845ea47b48f451252ab8a2a14644e152a981aa0cba953c1f512f540ae04484dd09be0d2c81552a5831603140158424a54715e45f050ff8ad60e1c87f52a1806a23f2465c03511954a7e19190ee91f700d447d49338af224ca8ccc6ad23314a76616833ea24b1f64892529b8ca62fd294cc49f01b14a5601092949fe33fc47ae50c58c62431294bc6b506461bba94ac0d108494a4e3e587f89d4b3a9434386890c2a479429a4ea5905244ec3eb8ea4a5230d641a585c8a1971aa428590cb24f54a3e1bd91d8a51b076c08b818aa51708741ad85cea5133b1c7a6891e90032004261528782e20c4a942c5ab24fd4a0e89581a2a503479493d527f8d7617aa5e2c5770af22f128f6c50d23d949f627f851516e149ee25591d2a4e7130427783bb0b2d430e2559273218549de76a8fd2a4e73d3426052719e060fea937c57717fd49b63728682a4d71f5c3f246c582461b12933c0d3040d1c163828f5c8c2f169c3298616a4cb15e42cc52639fa6223c909526180a6117a92fc37d08bd496e0fa850b21dd20fe401883f0ddd43be8778ecca49707d462c52438a12142c5cc52418f8a3e8c26086930c2948f60f889b2a46f0aec33e5233806a21da917c03511dd48b635191aaa43707d40ce520d857619ea904c3e90bdd47d6284850b09ea2e128f6c50909ea26fa8e4c39d1c21470e27f89d6a35718c42d2913aa33313fc8da513d8c8244f28bec0e92411255e3598956a16f074485b50a788e6429a84bc487212d20c607488309a6718c4699492d8c8624b28bdc0ff213d3a9e1e68ea6a2ef154c8d541cd839a47d2228c0f708a1416e071905aa2d70acc8bb514783b216220b9c10b02e5446e2a8911aa00b191c802508581c64212899c2a504b920b6235882c90570a9c415482780ba209a412c03310493c1e2a88f069d1715a47454deb8aca37aa204c463081144a60ef8c248f5b077c3d645f381ea17ca882c56f245942ae0ea814ea0a718c48b5505186463dba7f5c1e51e3d247e2ac891e9ebf07647af4ee98d423ba27a2c63f226522a631d88a88a7f077c29f4f278092414a757ce691d5e02b2778c421083e12c41a584e29d63108420f835722093abe00c801b04de035c20f4ea58d2614d2745c1810a9139a606180c504de00b420f4e658912398e15d80d89bd706046514dd5841e08f26e4cedf04f536ae3b5827a9b1f0ac412147a18f42000400590ac9b17083c1204d898b5a18fc2e546918d22189a1d1c3430745360e07b80ae9adf08348f64d3386c645aa1cdc39b2332375268cc9d90aae25c2670c6bf0765336635f85ab0bd533366668f2699af0c5c1408f2e999b0f349204cbf97ba0d8c5e04cab81e242aa652c211045d328e2588546992f038c234873098bb1a7c7da8c4b8b6e00ba61dc34920ad10261a28429081130c610a8f44984b1204919495b8c8216e420a86249297192416842ff81fe081a0aac5ef0bd60bfc0aa492d84ce0a42446c2b1047d17ce14183cb809a02a204ac07700ea031400d83ae806b018402f8095006a0f2c1e6925918a10f2e01a83cd012a0ee406880bf00c2017c1e584a51862317a1e5c3cb012a018402f85f3184a06640f38035023e0ee448e8c3118be3ac444684491895223602f806100c6315403286e90cde17bc2ec888c923b15bc0df45f380be025403080350be6451c62f45f380be01841dc8c5d189502561e5809502b217ca42cc56b09c502561e58035012a17cc0ab805f24b20efc63942358aa612ac260409590b20ee411a8095006a0f2c06880bf00c6017c64b85f302b224744968c3b24b231ac63b85d912b6252c1c284a4987705641dc806500c617bc651917d1875328e02f92590cde31da61dc1590772247426a86e8923b00840098393071e49ac670891d241a1b24291491d80c6017c48e85d924b231aa48ec91d024648da496c6c907721314276892d0c0e24aa496c0d1017e018c02f8385241a129449685d9193517ce01a8c3b0be608d264bc235077214941e58157006a30ee61d84c4990f1bb476b8f5c90b330c401a9259078e216262dd13f0a613166894859e986f14a42c148b58cb617ba3d6c54103151c9e0e280eb1f550f6e3e284c0873706640c78d18846b00d41e683cb046a00d40ad84eb10b908d601a87ad046a0e6c42e42358f5a017c1e5811f0e4e31e40318c9d006a0ee406880bf00aa22d41df8cd307b631746718c37068e08d421384a4916b017c63c8c3119c91c9e01a927100be00d406680bf0f5a081406888b5186e0634393858919d11c9e1e5803b021200d4393888498930cfc623c59f185b1fac3c848b580be0ee462e925a8f5b017c1e5815724b231e204ac0950796047c92c8d6c812b017c6248095116a330204ac03500be02546249260812b0f2c02f806118923164084803507723174616803b190e109c21d8cbf08d60d1c04a872f188e07449178cc4812b01ec031805f1926033c02a801f0f5a1c5437c8c5b074e082c651860b190609bc1388281012a03846534c479892017c1e5806118b200d408480d1019a0514276923c846b00ec03d8109038a311c06f87170e263eb400887ed046a050a643c3b901a202fc2524c5d81a2) (ReplayFast.packedGroup 6 0x50763528a9113822c94286831b03f24704a0dc57916f9431e35284271586381c9f2835d09221424a0d90c713e24c545ab541ba7ca3cd48ae512788a619140d6913705ba1a7c2d78eea9e6b14248938f34a2bb2d2418d8ab4a18f1a949e68829105e45743fe87cb094e12a4264811f05ba08b401a93b70d3e1aec5f190c71569506628f86d49ec70d7424885091ec608d2a0bc7db0f8e08d2a0ac8290fae466a998c6b30af24cc2a09c04d03795046256940f8aea3d1a9eccb7313b2124498a45cda7b24d947978019005a0e3c2e6530d8b564cfc35d8e07226e1b8c986540da7a617c2a05c2ef062124ce49984c491f30c5c47c8312a81313142bc8928a80f1a6c2a55405858e48aaa01c20f0be1403e404900ea803120420f53ff8c8a4f8a9fec2bf04794fee10893aaa7f3191493450c7a316194c2d390c6a7ef19142e853f583f20cfa9f2c55927c9449689291d2a7e70f3c2cb4f3d9e7a3d729f8d3f10c7618cc55853f1974618d454d53ef82e24f8a9f6c4ab1db54fae0dc81bd01e602b29f4c4ab1db94f9e00c802d071d4f962ad855117393d367a6919aa7c74f6479785caa7c316ac87253df880a432a561cac30c6618d454f519b8956466a9edc5ff27b54ede2d885af276d4f765da835d17154f6e3048b76a7b316c49b253d7858e0cda9eac51516414f4e1779368a79312042c44855806a215293ed1f524fa4f22861c55321854f462a88bd4a77f4efc9db53cf875e17ba9e6c085004a4d929e5c551278d4f265e684fd16f5381e7fe838b06ee0e142b6813521260b741128e0724b24eda9e3cfe70aea44929e2c6a123694f0e2a8859724d614ca75cc4051d714f062028692a77f033c13753afa75e0c4c9dec1d703713ff62b686450b921a747fe53bb9326140455e4315810a021c18a53b98a3213fc28a89bea76f00bc9dac17d26c93a865628fe71579381e84981bf0372463c0be80bf005d380e7018ea10b2a381a701c5910b1e380a74fce051d3e164c7515093810a424a9d9c20703754ec641487d71fce14d44f4840513994ebe0dc81bd01e6081a9d6c55b0aa22bca956d2ad08b94eae157826ea7534da418453a78696107a98ac517262945e62d38653218e45e29d2d3a50c6618d455353a595a218ec5e1532184b64c8275cc4911d712b0e561863b17694e8e2bc8b48a7431a6c26686cca45348a4377539f86424e529cec5f10bda4e6e24383aea7330794189528f8c964a3a9afd297064648a2349c55110521f5c40a88030aee446c8e981710d261a3c30a8fc304b64d7a9cbc1710a694e5635e91e386220c4c618817b02fa478a9c9c76d0f1a0cdc19f832103ce0c440df825b011609ea9c8c11f03ce06e29c7c809271b1e2c19f522389ea488a9c5c3590b914e262bc8f88a70f1f6c3e98f46a70b1f4c3ed5383809202a29c0ced50a6d4dfe328867aa437157490d52a38aee4a8a9bec55b0aa22ec29bdc3231fa54de637a86630bde4dde158867aa6eb169c60153738aa2156c5db537196260c8c5ac536f8d7e16dc34f536d8aa22fe29b5c5510aba29729b4cc3106214af695e8113062d4d9e1918fc2a6cb0c5c18982b904dd4d8e2a88b0ca6c315442ad8b32a6bf0c8418a535d9e763d729adc35b09c54d662b284b109ba44341a5935780a20e42867c08f219d4d562ae8892a6a71a848d8535184c60a5298fc631263d4d3e1958310a69b15742ad8a42a53f120c33e4f759eea0ce22c6c3231d9a4a7c40c858d1ee528fe2ad855d147d317635f8c5ca6971594258934980a6013c27153479f0a4d160b8910aa6870c8c7765341858e3bb2979c64525e54cfe35e869ea67b15445554a478aa21574523533b8cf2252c33e52f1a5e23e9499553398c72202299bc4ab266b12a45f34f878ade3e1a999c7e30f494cc637692fd0b2d4cbe31b836322b94cb60298392a657194c35886eca653142c993c6a9063646d2992c31b105d4c8e24e8b2ca64305c418a52bd862e4af40c5531f8c6a2a1298ec4830cf14c6e328867ca633096c86252d7a5ae1fe298bc5790dd949de1898f5d064249dc40c511d8ba2172c1c4911ca5ef194497b4ff39fe61a0a7fbcff70d054c560fc8c58a4e71fac3ea87cb0d6649ca989c5791f8549ce254857924e54c4635f8306a61f1e4c7f2530d8a3e1b32931c57924c54c2e2a1869ea61303fc77f82d0a2bb1a948ae530781ea19f2982c49d15dd4c0e3e6873f02dd4c061908310a5ff127433c51d7886e475c20552fd891a194433c52fb809602c297cc48d25ef0b0c33e52f589e640e28f8c35723e14bce37a8678a5d318c497452e781ae031497352f18b4e194c30752ef811e10da976c10305a14bae8de8678a0231fd46994bbb85864042552cbbb0c7218dc5524bbb959218ec5dd52e98c6a18cc55052e785a24b4a972cedf04f91ee6047882f0f7210da51cc5590aba156c51c52e3809602aa970c1f51f954b7e1918fcaa5bb0c8c19c433b8eae1e4c0fa831d062e0c440b88321219e0cec04582c305254b6e319863117794b6607b80aaa5af1f2c26452d583ea3fc2969c477090619fa968c4b90312151a967c477083d488e2bc9223123d4b3627a8beca59715e48e052c986ae107a963c35108fe107a962c3f7008e0ffa961c18b062d4b061918afca57f12ac2548be0a57b0cb418852bb862207740c552b98e9e)) (q (ReplayFast.packedGroup 6 0x2cae5958f4c95ab3abc5a181710d7639a229bc57713562cc4280853715aa1af418582d9026a357c5b94537966212b42bb82e11e8e3cd43ea8171108214dc1894b25888e4c849b08b331f322b6c2c0930f16493e6637a8f4b8d7a3e62592c9b1169214045928b3f09520d8c7a58f46964b26c45a4813f05c214042b68135275e435c6e786070a362c929c0c5770aa20c4418b832102e23f0c99ec68f1db54cc62868f4ca64315bc97449278aee249a754c5770d4a2024990883b1d514c862bb8551101220a441d87d70ffa1bcc8cd861106424c82400c801230d4ca618d93f49b6f05646db494d929a1662993d38127294c9635986b516094c662ac933ca06315dc81853138aee15e44f1530f8aee4e8a986c1d7062520fe41f9186a5d3191c8b351878b4a18425ced18726c9111e2238b9ca53315a40c091070a964e649e44b9d83020c5c7978b9d05ae4e6418588f8a52b2f1c3599312888f06042238f2f24870c2c16b44478dea15a4374856903020c4c47c939903ae152422381baa3eb15642a88bcea33b03e40df5127902a16948ce4eaf9d5e2cfa864c50d219144965a9831b157d433624191f10849125e24b9298a197479430750c9a82e4fb2808d0111025431e0c093aea1870c6c8e04fed8fae3f9a7a6c40506c608d486187c902e2200c98c8316954b4ba45524eaf95ae26b459e84ad1d5d39a69b28317005239a279acad516623abe2ba93871fcd357e25585290ab21a9408f812b0986357c0b88eae9db31a0c81283fa9d63423c1db4eafa6ca0c5c734c02d09764622703cb4b281e2b726afc7c30f961f5c7f38b3112c22a725b8d0c716e214044de4c2d818a16225cec5690a923ac47578e6901aa4eca595c50d09ea26ba561c8651579258631a9324928b21945a8401f803e06049ff493f9db23d72490c6ad2199245e06a84a491ff0b1c3708eed0ee623be1908ed304f122be0fc898a914b1e2c7f245cda70a3b1a00fc5cd165622bc2e68e07003e23bc4908b45127d007e70393e5115e507c9e685cd0c8a23bc9f1801f004205c49df8311064223fc56189170a162294350932711b923fe2bb8b451f0a23fc41d84050fb2446a499c1570b3122be45785cd1266258447749338b9a24cc47748af915e17345ce894511dd308608f82dc97471f9c41d9330973b1734a0488ee9717154489248af8b9a22bc595c56f06f6192c24e8455252a23ba493c31b0a1a3b92488c31b03f24c3c37048af8b9a381c5c588af124e23ba457cb8b0aee173435284ab11de24444758b2b115d2e2e2bb85cd098a23be9e6941f276e19149ff925711de172a5b9cb2f1536272c0fc859916cb30b47f24ae589021082477c17d1fd91ca623b84208b9b1ca42e68e07245e2b92394c8ef0b9a1ca45b98b6517152dce5a2896115c92d9e9a2919a8e5323bc2e6872916ce18d44528ae496cf1ca42ac8b6716cb00d4572c64b27c605f4a0f93cd276e17242e583751dd51ca63258b450e5218d45728a98968b15dc2ac86a90a1643243ed883d268e466a394c64b0e522b9628485770ab2507c9e693e302e2466c3ed87d90f8e1f9c11a859706b60f4424685c91abe4eda394c5590d4a2cb454c831b10521f5c9f7919a8d271ca43cf45cd9c0e4f9447785cd02e22b949f88b650d2615dc5d18ab116f22d145ef849106361a8428a883896cb2f5459f8b9d15561a8418d93d88d271a4c5b28b2f174a2a6c3508515264d2d962bb8405092249f49e1469396422d945468b7b080a0c6c350869295cb381c47785cd02e24f943228ae524862dcc5da8b8b27ba124479a8be496e712ac7a6941f279a13041ad85c911f64eda572cae51586381c47786a527ca2d9c2848b7316662edc9938a9e96e723bc70393e515ca2b0c5b385090c8a44dc352835d09223cd45b993e117ce2d2455a8fdd16052dce5b98b590bfa2d525b9d15d10524c5476a87fd22f227ba5b3c6a5171a2a449948b2495cb381c47785cd02e212ac32293e50aee466c3ed87df0fb220743e388410fce4cac572850927e61302572d13716ce2dbc5b5850b1d9a4f845724b678aee10145b385ab22c247d42c0851d1d752d9e8658b9691df23bc2b78452963f1f5c29848ef9c0e4f944778b1f27e22a6c5ce8b65165e15dc863831b1396160428f81f91842470258fce0727ca23bc3528b1f16662b0c54f8b67063614244179273174d2c7e4778e0727ca2c7c2e6817116e53b960fc91c096e714242bb919b0fb61f643e387e727e608d258fc6a515162c7c5b68635063615dc40491ed13761f9c0fc921296570c6c77248ef884e381c2e6817d02e24f349f28b7316564fc44778491218e449c9e384051795449e8638bc52785431e27e851713ad23be2138b7911de10142bb92f116ee1aec8934b2b96e6381c21393e5218e2cac319863b152d2cae703842727ca17340b88b73218e1a94a0f817b02fa4f34a0a8577098a4edc9868a9706362caa986c51f23da16042bb84ab084e4f9420293e90fb61f743ef87d90f8e200c42087e722f24c3475d86e322c14c362c091ed0a3e053c26185990d9a373c35d815713894b061978310a18f15dc7b14b739c0e109c9f28ac3218e2cfc5e98b73155627640fc84910636145c2cf87e70fca1fbc7d18ed50f2645e45e8930d25820ce2863c4271586381c9f290c72839507e098822d05b9) (q (ReplayFast.packedGroup 6 0x264416c86a30fea2d8c7548ad08feb111c797818102f605c410e856d157615dc2a88991061a3b143fa899303f23a849dd91828feb1a8c18d896110261f7c3fa853120a6129c9ad4ec58bf62d8435f814f16a22b5419093a89d5f04d416e8f2f0302087416c844716ce2ffc5628b59132215b416393930fea1f4c82985fb06b62ff427284e3061a13cc253869b0d3a2f9c2bc86b309de0e64a064ea9922227f25b3cb5906362b12561c6a903020c4c797832105ba047c7ae881b10321f1476a84c31e8e3e12558c60503d52a9619782c1057a17ba0f5c01f088e07ac5af8bdb0d4a301456586350ab20c6c4b0880910521f7c41d87fd22f2300c5528bf90aee3aa49c0919b20a21944618817116324d9435f82190bd92a960c0831306423f4c5f649458c8e117a493c76b0f1523a62bb85591daa1f5c5b38f6e90030d8c96b8d328fb71fac87b41f790ca2e120f5cab10ab2111c4c887db03d62b4454489930a1a07e40fb8ac50aee4cc42cc8aa70fce15bc3e287d922ee2a948cd41f7888e06042b48313275e0c8408f8ac283d7156422389910d4625140f58b6317fe249c4fe41eb8ab2111c4c886a303d60c6c4b087df03ee466c0b8831306424d020fbc559122227ca0f5c559088e264447688e916b226e42bb850d266207dc189831102e2096c8cd8eaf0fba1f641b088030fce07ac8c341f7888e2d644dc93310a1a15dc47488ed0ab20c84400817123363abc3ef87d906c221043f386f303d716642cb86570caa07ac0fb871a9003111c4dc850d095615644c883171e5e4d944008c3105ae0864328865305e617b45b049458ab2111c0c0856906264ebc190811f10ca251480689ea932318e43188ad08fb72ac42238f4b0fb62b145448a790aee0c8c8288f73107605c43e28f2f05ba047c8bb89928fb7111c5588f4b0d461f6c5718b130636264458547db8ab21a8c3ed8b6306463de23edcf4b0ab21a8c0c690c906260c440b8825b0d6a1f6c18d832310121b8440a91ab1f863b147b9883b0ee61fdc040857d0af608744a1929704fa09e48298d330cae3efa3edc55916b2466c3ed87dd0fea1f1c40190c50806101459d856f0c8e455c16e821d20a60d6c1b0932308a9455e08f917713713efe070803d1f7d43267a585590d460c847628f2f02e21ad47b98b5906363f0c861c57917cd3dce2ac857723363f647b74ec58ab20b7408f86b51ee60c6c7628fc303f240462bb89f29ee726e45ac91770aee3dcc3e1500d83f23b127a5c559030215a418983171e5e23e4190825b05ba4e6408f85490806251456186a31ef20c6c9164ab1888e2ac27a3c573094e441a558cab3168e2ac43518f4717aa15447a54f47968e2acc0c0831306423d1c3c48ed51fa62f32804c7d727d93e9610e8e6890033cbc18b82dd04b6047c4004f7996c63d3618d93409e9724444f04f47a2da07e44f04f358d464042558c6390c622ac2763c30d05b13b1618d900d22d93abe5ac90c9137139a618682d69c0f4a4c6994d5f86162b8260fc323066d2dce1908ad496570c2c3b84b2586163c2256ac6b3095a15fc8ab86f095a710147624abb80524ed2552c11f02e24eba4e8c0a3123927360449008934b05c40dc48ab91561bc229bd1871f4a1bca223c01f088e4c84552853726fa27342c08abb15aa4a8c4e889a50d4a1a2459289f717d62f6456981351e8e0b641858b16964b1a2420292f123a6307c3ef842306ae0d64420869f267e414435d8b14934b007c2239321154a14dc9be89cd0b022aec56a92a313a22cac4d249d1975227442568ad303f214047a391c115ea1a941858ae1173d2b565f092a313da07e428091c10b321a9434487e9179e1f4c09a8f4705b20c2c5864abb96ba2cd45a9840525464f0460f92f108423bec211848306b249fc5ad49cd803e111c29b912526422a944e6831b15422b245b9898c939b2d2c4d984ad15a61bd47a58e06932315444c7c8290fae25fe404883b1fa64d147f34537803e4c84552853715aa1a8c2bb89cd1576269418d8989132212b420286f523a64bc43ef898f10821aec82886cf061625fa4d2c5770aa220249e0883b13d241447e9939f13492aee2bb855103f22cac18d8b73157612b456985011e8e16645928a7696e707e42bb840525e22dcc8288d5f1f3229ba6afc5510a02460c7634b738aa220ec42087d90fd63b1c2cc92f515712cae0fc85770aa220248e0883b09e6140482893c11f062c224e6c5770aa22cac4e689850d6612b418d93b1268a3f0a595c5770aa207e44888a9d095a2b4c2808f470b3229ac592d3270fc92b8609a82d895ab14dc351801f26422a942238ad50ab62b845928b73133e2c0c53881f90a02430a592c3230d6a41447e18841063645743f58f7913152b86989891120612b565d38a9f139e15e418d81f90a0247049f2813505b20c2ca028af28a6f2c9400f85770a6e2d3c4db86b3095a14045698f4709e22b8409d86bd06160c1c16b82d9009e40a2569c6b30aee1f443ea87d910823f9c9a286f08a6f2c9422393210aee4d8400f8aa50b4a14dc20292f116562b545698b738d7a4e54185832d05ae0b64027812b029e40a41834ad395b22b7c4ca8ad7095a1bd43818501171612445694ad58aee007c9908aa525e2111c17086b515aa15b409a93af02e2446c3ee87df1006210430a8f770de1) (ReplayFast.packedGroup 6 0x19a2831c4ed20c5478e07a918fa3fa19f2751c64520f13a0e70d8ea3066a3a0a78ec6451c9f08a42e84cdb9e3a00bc25280cf1c9d2ab61df8cda91fb2ab499a8bd48117022c1bb83850ada020c998918f017e04d487688fd1dd5458e11490ec995f04b447ec17d275d022e3229163011649a447e8287003e196c7a248fd8c8a49a48b1804d20ca007c053809b04460a341c79137276a43a48f1408ba2c619149db801f0b5a3d1432e865f0c56465c2e593b11fc61b94045852700821da693e809da4f2330a045cfe3043a007c8b18f451ffe013416a808b071e027490180410a4e333404193af02f623f406c408ba32e096c8b1801f1e8a19447ff804d06b601041a48375069a3ed48c793eb23561a9c06080f3061e161c2938ccd0ed2022c9758caf0646380a657cae70a162bba3b4c2e105f249f465a8caf193a0964726408b8116010465a93910ed24a4c3b6c5ff0c122ca23b4c31b058e09dc3b68769103a1f1c76a91090dde4a5c580823526e14e469c093910bfe2a529dbc04d014e0e3c32285af22814df6341937d0cf54ec67ff93b0a7534ea477553b58cfa129406b84790bde336411e53b38c8a08a493453b18d063fcc7f753a982560b629d1c63b04fd4e7e183939582321a7a9c8c60927214e4e1e283dd19794e463008acea70f172c2d785b105ba4e16095802e9fff01347ff53818aee2b129bec47d09494cc611493309c9f19a433e4caf849e09446578cad18ae31042ec8109216d32d665a8e4f04b2327a65ac24f04a232d29b6c2bf047d24fe354893ea6c7122423d867c990f1aa464353618d1e1302998d3310a4a04d42b6864509be1a742e5535b89b20b729a3c1f90ab612442cf5331809a029c322838f179716bc2e545078a0e2f2a0bcc179036d23f647b85ff11f94c9e2b68ecb005e04b426f5293a7ca4a4a991c229052d4c7e05391bea5d74bac5968509168d4bae28593d4a5274bac9494b71a3da2dc23d0c05d0f414bd6028908ca5d715dc5ac527f822a1a7a62dc6a918b5329e93f8e4504a2329a854c56f21514b5e99091670ad2107294ac2331e6d4a4e59d8b59168e3d8c5964b8b8aee2e2a93fc24f24ef096464951e584ce452c93b91e49ee70c8c7b952778b5a190c1338627200619c48e851e58b5a190c13386270c56120c20e834b0452173a8f1c317062205ec78f51d3a3c6474c28884f7135d478e59e8b210a0a26b25e5cbcb168d141e28384f90a0e144c4d751d3935213ec59151b5890a0ffa287c50f09f2144c4f44507967a141c4d64bcb96a213ec4dc4b7996f213e4289898896f32aa428389868a1f2f2c28389de8a07140c28784f91705140e5bc8503179546c62558553163d46be1ff92c51e0546ae0c0854aa3331a6c26e51778d622fc28b6c0c301820cba881c349076543de0ae9084a05f169430749cd89062732806c26f06213f7609a8ec69de31aa441d92ea9dbb1afc2f64eaf895612a45a44ac386c62b0a58fcb1f10513aa63598ec50dd9316e35986b516152f665ec85530aaa2e925eccbd50abe2eda561c36116dd2ab625584ad17991fd62b684de83d7479476e401f8fea111c00f81eb180a316c55685510ab22fdc5618bd898b714644fb4aad8fea007c0f58aad15862fdc2238c05026a0b74797817112422faa561c56d096206046f5854b090204d47784aad803e111c3fa81eb180a2f64556801f088e1fd40f58c0515862f62556cb4517ed169e2d3861091d313fc62d41eb83d61fd400f88e9155a1b6c2a88ea915622f8435484ff1eba206c40c8fa31daa45e47e98bf506421afc8f14ea98ab21fd400f915d23ea2f1c0c086a924ed2ab60f587f5003e2ab45588ea90c6a2adc55f90310d5213fc7574ea9955a2ac42b681eb0d421fd400f8135275e05c481790c92362316e28c89e4955b07ac3fa801f22ba316c7ee8635155a2adc55f84a90d5240c47544fdd8d4246c487b912506362d145564c5b803e1fd40f5915d030215a4189832118b618d45568ab710ca4e4493148e983d61fd400f88e915623f7436f93630aa22d4c8068be09fbb23a455881eb0fea007c09a82dd1e5e05c48178fdd263e18d45398ab7157e0c8c56a4fdda1922f845a58edb160923a60f587f5003e457447486df0ab22d042c68afe91d3007c3fa81eb22ba23a431a8aad168a2b0c55f48e9803e1fd40f5915d0d42316c87b91030d5e3d748da8fdd103244944748aaca2bb142c8abc4ff178d440e57f8b45161943de5a08b4516a5316e0f587f5003e0604797831305ba0c8408f910318b643dc27f8ac31559440e3509103252943de3fa801f18b60c6c27f8ac3168143263509198a05f44944908c5b96960c6c55b41eb8fea111c00f81eb026a0b74797818126da2fe40b88acb0c6a2d7c2bb831b13f207e448882c7067e1a2462d4edb8aee1ad4828832310763f0c3ec86891db5403627f858c9de315b427181bd088a3bc27f3c69d09664e72625c5b518953f5e3238379205d3efe19092870a613e169b7802e9ef30dcc2714f4b80a60e44016822e9e8f1acc09f90511d8b3f5c2784eaf895a3aa67ae881b10321f6476a93470a6126964d28fe69d431f145d147058d521c1255dcfd3235e20f2558c4b125311fd63fa8ab092c30c6ca0247f58c0a1fd2490c4ff124114ce82984050fe21f5c29947f59d5e1544223813505ba))))) (q (q (q (ReplayFast.packedGroup 6 0x5186302860915422a2c35b835b06fe2a6c2ac942aa8bf15a48b34bbb8f9a1f143c987e7067e2eec2cf5303a606132296ec31d25b9517609a910ca8b715ac22f54598b6617b2a2bcecb09b951560298d62a24f1a8c893542b89f250ac8845453980a18dc5e1545184d6098400f4faf83a602140808faea89f03bc24a544d8356062aa25cf8b048151261db8eb1005a0bdc1204fbd81fa017c0f28fbca88f0d44795911f0b660edaa22c087056e0362841c46b068e0e7a1eac3d5085a420a824c1d12091369607b8477087e02ac00d841c9ab7058c0ae8d5a9b4316b43134ca38aca328a6c2c15d1b4935d62d990e69acb01846c28da11aea05746b24da182b2058c6d042eb8d660bac7e95443898a51062bc88d6a87f156c40444af821212bc2784eb79b823adc66250c78ad2431aa1ec4030c4950ee310841ea8730c84382410f821e042426144ef895213baa1bc651190d24a62bc8577125150d62bc885ca8670dfc92b54318af222f29aec5590a164d72a17c06300c21a64183542d8d3e133c16e542b903650a63e2924ca84f1afc18454258d7e483a873c64321cd508e24683faa8431914a0ec37f23b1505e3248671052d50562f3936ca4370c7490d517d88ca45f28c2c55123094ed62b493b49ec718f47b150a9814e42a2817c631205d46ae2b491aaa30f18c48c34fd78ad63f5a523c559148d401637a9004a273192c89c53e98c9a4fa2403c565100d45be08890aaa16300b48b7477980b21de222cc1c72161115e22c86e708ad503e1e8803900d542b60ae917d078e3c84407800d000642b299cc6a3267150362cb888f0de150260218072a80b01441c753ff856a45ca9f9c1f50aba16627fbcff70cf14fbe2bb8f6ea79b020c044845ca77f0214044854a955b3a9c5568cd29d6b3ad41e68ce8a44b0bcc34f51778d3604728b1c5af06ee1722801c16302ae315a720c6a922ed2df62f2869e91f712ac26341f78d7e17c2045cb7d011607dc1148645052e4fdc1c483851b120b3c93491b92006149c3389387019a4a8401a93bf244a23ec10388f70ca6387271cce39279a39025bec1f70c8a08a48b18b7ca193156c8644caf8ada32bc01753e98b62088c2e552678186499a861c57721854f8e0eb81b6a7bb16c49db53db805e05f418948398af220e29ecc1a526830c4c0eb88f8a66b505c93d41f783ee4d0499a92a1006a13fc47853bf8a1648ba9a0d27d03ed48e617c869e9abb17fc5944c439aba31bc91c8c42a4a719e46a18682916718ec2af934083ef22cc0fb808b026a06f40df81d324a64cd60fb808b026a4a4c84993d527b14a4e1bb84b309c53d8e32d8626979741dc33e4b398c7618d459c48b39166007a5becbcb277d22ce5be92a111653a661168d889cfb096c99a48b383ee022c32293d5283e22cc35b92690cb608946b18f449167207c04581f71166149ca0f93d50c8a1ba42d693d90b920dd474c838f06960d241a690651e8a46ac8cb866f25260b1c73f8e7d1c9a17641e28b969167507c9ea88b31d464f641ba8f62a7b3507c3228eeb270d3d8e5598559071e3d8c20d834d23554f5e2ac855b1749316631d84910ab631629e3c57916a12df65be801e9ac702246b14b7d83ee022c32285ad0b920d6c2e5822d2212206c3e286e927aa4f1c7a286510cde321c22d8573071e3a2c1a493e50a4e01d46668bc5046a13042548b7ca78f16b42e4835b0b9602248b0834b082e4f1c77553d582fa04ac0de529f89324a7a9e6c6eb1c7d4f2623d8588a78f48bc01a823511e54f0e2ac855b165d4f0605e80c905a14efe2e8941f071d4ed6095817f03794b4e34d939ca1ef3c5c2f7507781ae4b4a75ec2af056a189a74cc5ad0c8a1ba433891611e8907de0fb856f0dca191474c937d02021a0a74cc1f701fe1d841034917808e01d23b4c0c1122d07de0fb856d0dca007c4568e99283e0b6403a81ad0a4e0c5c8cb876883b7076c0a74e998dca07dc00f88ad1d7a16b42b6856901161914186941f0a4e01d474c82d5276a06dc188817b02fa465c2c3927d029e3134778d31319693a662b7856d0b9e0b7497a81ad05e60c4a456c6451159355628593da8ec3034c3b04d43a3fa41da0fbc56d0a9e1b940458645003e16b46c48efd0a4e355419082b305a202f405f80c122da040c9da82d92752047c095814f1a863d1432d91710b9233341ad927d03ee3bc43e284c927b5350e2b6927d0a4e022c0c6834b1bfe3a3c6618e991a8643dc6df53b58b5a15bc2b482d505e606dc34f830f276935562b685270ad2007c6c48efd01160634188808704220abc16880bf018203140818587277e0c4c0be81ad005e49f40a78c4d1aaa3d1432d9171199a27244de8b451381355693e852706964c4c6aa53bf8b5a19149ddc0530b914ede32285caa5a70314168505b807a416a75ec6450cba4b4c7a241f783ee2dea756cc4d262535566aa8ce91d5a421475e4d63869600ba626cc611ae631340ae8d6298c34e0463081631b3d4e060ab815918f13d8e5538ac515664e047b153b58d3a191431390650cba4ec61ab841c99b70c1c18181e1029d022e04586450b92336c2d6801e9ec73d8c54c539186364f5a66dd1e50142026c05386450d6e020c2e485d10b5e16c4143828d062e05f466d53358ca2189a8bbc6b322ed4cc615e823ea5d74f242a552798582) (ReplayFast.packedGroup 6 0xb2e3ba877704aa33cc12c8c2319f63c14678824f19ea202c67e81c701de0a84165827108ca01743d28fb70fc63ee4853807f0c1630c467b477784b2093c12a8c2319f633d46798f05101633c419a8cfc8eeb17541e282a108ca1ddc3ba877b1f6e1eac3e090db046e429ca278341068e15e430584271a06500468451e788ca11cc6828d0b1e1e12848f35513a2da4272a88c24b204a33caa87c6eb1a11476e32391daaa1b25c4285897caa170b5c16c804f027154262858b40aa0f37fca82cc6f02c236626acc16102ce05a46ac55038ade11526c6d5031b1a10b46825503886210a468155018a1a2f7aa7fc34321b553f624394150bce00b41db4147838a13ac0a343b180360ec2a7dc1090ef153de00c80aaa9eb014c1ca47a988521ea2a78c60517e11c6638c849498930c742ae8c48a8b3061c189524b863a492aa04c6bb243f196ca2c5215801a0e7a641d21504a2092c64152159c42095c6494d2d9b1e519c7b14c2b862e07741884c299a5a30ac1278c289a5b094412c8d2ca22b487490f4e1f849609446474d7798d631a66ef825118d131ae12b824b18d5324637a94f529ee53c43664c81895644542974c7f8b0e46cc06c4c3fa42a35dc1278c3e9463324470f8c7f1922387c640451181fa5022282c505148a144451845058a0a13ec5174c9184aa095c1258c9098ff093c63f54f98c7a3af432f867aa9ef1a6c23d85810b121da40ef8aa0a9eb1bd431e86790cba53ce9cc8588a9e318f437a8581118e147aa77c63715154a760fc929d0b3153b618d831d140153ae07d8076a9d345841c654e7844a3622a72c88f1e0d538e25484f90985538632594e09acf12ac09184c287370e6c6b354e18ad60e149e650cb880a18cc865852ea9bf191c97f4d7784a209646bb4d9b827e366a6fbc64f1dcd36ee6fb815d1b75091e1e68246a9bb020c04281b7018e02f41034e1f84a2096412b8e1ea33f020c043919ea71f07d49c7524b8aba492aa6dccf30b8233faa6cc089010e418280fcfb70741209e413901f03994476325911ca9af192c2e454d58c92459a2cec56b070a167489c54d38c66158c40454d18aba287aa67c55d10e5533614182b3062e077406c54cb8ab22932a64c55d0ab22922a63d4c3298b098c18854c3805e062418954c18b5a00ac13390e720ca0c5c2418189083952fe043808920c952f6133892d29770a5407a80aaa97316c41119138a96f0b5c16c804f294952d618f855d10113c2e2a08f0aa967404c2f64b2b965608da3dec7bd210552c63ce8796a95f113485e54ad81d2503aa55c51913b952a62518682a94f16cc31354a584ce09b41174a6b94d6363c33d54a39f3a0b5aa50d27f005d527e1318316a09b0064826549d809202c28fcc2bd05de47e2100c0f90401526e2b5838509b94ffe24493fea933105c745539983be4e62a4bc645270d52562bb92489d8b12a43598fd30af213d476254578ada515a8b2c04b22c9524e02884dca92312b48d6530ba6160c5a7b1c5b31ec5523e32585d0a91b044c08a8546a91715b427154898cb642caa43c479076938ae715825504963912715ce2b049e388299ec5771daa1f5c99e86eca47715ac2724dbf8d4a15844044d73803601ca6b3cd071ace06446b94d85a47605a40ae8dbe98a7314c0b48d8498a7322c0af8c529f17090c11f82f71f15521601383908a671554299414582160512a41c10b02e95206294818aa8ff0d3c1c8547d85360b2aa3dc3e3187551e61a3846b074151de019806aa8eb13ac4df53a788ee4e9aa39c08f132551be00b946ea8e300ac00b86410c7e0e42801d0190621356e0f181529883356c8018c40a8df00ac1c8509b81fa426aa36c64d0b9151ae4bc81f9144d3a7e07c909e9c07380c74f54699f820a0c10d5467842a0adc11e54659baa01140618f02a8c71aec12180d302a5076e08b81daa8c303e4103533388fe0d441db51218af236866d081f903ea25ca6d0c9af03e22882595d3330cb111d623a84690b2d2aee31f8da095471b8c1484aa1882e42fa53ec11102a129ae15f8242930b07840a9489f8aea44823d4c46309291dfe2ae91c08ddf13fc55d45138ac2048c2644447a44e4a5a1f0c77f07c21aec553946115390f863bf8b2b14d60f8455386050c122a8454585ab0d6e0dfc1ad8a9b130a144c2ac8ee910361f1426084a70d3d0f863bf8b2b207229f44c284f307c22a8435186071516437c54e8a9b03f21564377862f0c7a4b2c18e84468ddf26145358a9d027e29f40fc86f50dde1a0c7f987610e020cbc0a983231b351bbe53e8a9d207213cc246859f0fca3b549bd43e1a07213cc4c28a7d0dea29ac2d593f90d6e19141ad889f151601a4551867b0d061944331848d1baa1ad419186ef0be220f41cc87a907c12a8e83b8f9b0be2280e1a483ae913f191435b93f90b5640e437a83ef07ca1a0c7cd85f08eff2cac535889f11422a8c2ff86010bf608cc5538a8b1542191437a8a9d14fa261409f877f21be3dfc54d84f303f21564a31869d0b5a512ca32848d0b3e1f9c3e2891f0246111e2238a02a8cb1a0c7f987610e02054c6ca54638c8a172c92b8d8b044a473c1f786831fe61a7c38081191b291dfe54e8985027e29f434c925706b60dfc191845315360b9c2a784fb28521dfa595cb2b1f322a9a595c5ff15461afc54e8b2b154e)) (q (ReplayFast.packedGroup 6 0xa640148011016e08f205ccd05020603f4aa340b78e8a342c17d8d01016e004405c8107004601bc1708b7d0ba6199414e8119097233b42c58d09209242dc39b8d030f4e18844198cf7078a051c6824b7d80220a643a5c029047d1d160088299005208f4156874519f90bee00882fb0276004401582ad1a16179ca6d47458f4a004217dc01105320aa6014823c816f004414c8029016e08f20e6c1cd1a0502de00880b71a160ab409d40b780220a640838029016e11f42438489090634146808d091a060aa412282e1081a0bec67684ed20923c8c84142fb8052004414c82a905f60912206c3c72a3a308a17dc11705f60c4a154c0b7090e34042418d03068e1224684847d1a0a004405c81070ba60f141d0879f0e86073414e811b19dd02de14c8011005202dc151c23f053b177c5be40b78056004414c810700de046425c811b19da10946778d030cd2174c2f38d01104e162c684401199ea0aa467e8011016e426468440b799ea0aa467e829d19f2008c008801d22d633c480d80b58b263412008ccf50556342c2418d03090e34041a384891a12007480d8d05054633dc14e8cf9055233f405c80b7016a041c1878cef0a5a07343a2874b1f6e1ebc206860b19ae33cc1058011006e308ca8e951aa0370aac685806f08fa406a0a3c147054633d2385c06f029d170e15584ed0bb647ca165c46908e611bc6828d011a0602244084003839e01640e0815d0006508c383870b0f3a1cb40a18007001a4c3468594fd1a0211942e182a50ba60b2aa11c1c1000b0f740354003839e01640e08001000a000c01b814319e61cdc7d691910f4e174c2e18d010bce342c986c469055a3ee280fccff1a020d0c232805d01120ee40e0806f090254fc685930d19e2508c02f80fb2a52404c80c82b319ea33dc67e85db038e407c152553f8902123403782b52a520fea91cc119247154d6160941580de0cba7e7c2b51f9d05a6072816900d5465607e8076a223057c683506d84a2308a0e0c0e901da070281ec3bb20d93fe61dc83f3207a33fa037c06f19ea3fe4611953500de1dd27fcc06f1f53094467a472f8b6618842f6429b8dce1a0a073c0eb01ce07066788787184504ee3d28cfc80df01bc67680c101a604ec6118f0300321eac11e413b80de33b40698cfb05360bd46ea406f81a604ec170806f18460704888815d00d2342c678829b03a60764107917f1ff23424a0a85d31a02412427684710e6e1e9c11b413b8182034c11e8019041e3c0c14d8c2280df01bc0608239027600c467c829f84aa40fc679406f8182034c037823e8383308c0e080d3232a095c12c8d0919e633ec67c8dd522fe0bd417782e105ee33b467e829f19e2074c3808cef1ff20a047d48f630e5e1d0c0e681770dd6340c29490cd1a1546560f181e503b233b414f8cf0a22344440ae8ced03c233f40f1950ea22333c40eb8cfd03b2543a419c4ed046d0a7e61180e519fa070406980cd018e54fc685954704ae33cc67d820f1baa4644aa182f705c2174c2ef8d010d3e0f3414f8d0903be33bc7fc8833232a1cdc7908cff0f4e1c34878806b097200142e183a11a0a11ac88855479846551612c8cf8aa7f308c0728cfd2a7e33bc0ef950eaa87034c2f3917e853f03940e083cd09da11c43d090ad055a0a7c6828d0b0ce633e2a9fd53f1846551468084732a8e550aaa2cc232a8a551e107829aaa8b042ca9f8c232a8611a42378d051a060a6c1a881c101aa034c6118dd505c2465467f83e3075d550e085807d0382034c38f553f98460ab41508cfd19f254fc14d554185c208f2a9fc32d1f3554867818c22a9b7121c1db4d8d9f360a6e12b8cf2828f0a6c1538cf91a16040c23e9012806303ec158823f1e061afc676878719e254cc00d8031008a011ca6d8cfb05de33f40a38cff1a0a0f3c3c38cf101da016407d80772a2e0fb46808465068654843cf8fb70f320a941b48cf7084e363490394010747164c6844147808e33fc2e9878719e203ec170909b1a0e0f4c0af807707d6340427581471e460e8aa9ec25719e633ec17a8f9aaa77018c34f8fb502323b2c25d43a788c60d141d35539aa1e342a77ac6eb1a1535ce1f58d731de954de67a824f2a6b544467c4787a61a3c14a8c4149857e342c06b80d30dd654c2077c2b719ee01fc1588cf9057e342c02c829901ae034c07784690e4a1c743c387430cb218343758d031a12162c294854119de3fe40bb4009800e00240a451f380b61ccc8f95533838a071c67682fb19f954c62c48d08aa5f341407e952d84b2308aa95c0f919e203f4682951f87da547aa94c05f01f60362a93c1c7053e1fb2152c07f054a3ee280dc29d054633e480d8cf6aa4b11f42c450f19f6a43c2a91ccfb05ea33b2a90c3a121b6174c2ec8d0b19ea01bc9b6551f8b2a341aa8ec3bb19fe011c1dc8074aa3717641d0551999e6095467c544f803200b4a2780f901fa545e6838d052a2b1654678544f87da0ebc06280728ef711c43bd8d08a74f075c17f530d85fe429e0e9930c9f7b409416e47ab85ea33ea3d2c2ef19f510ee21d93a68ef711ac2328d031a0a02247de477785c20cba3bac24f19e90b2e8cb8cf680170a84077846500ba0f1412c824f04aa308c67d8cf519e63c144058cf119fa071c16590db0682002c1a387250e36340c3c38593084e429c684860b2801) (q (ReplayFast.packedGroup 6 0x33e405c8cf5022e33b417281ca841b083468580b919ea045c67681c900fa00146808011020e0074011806f056a0bec0e680d92a5203fc0818c2319e234140ae846520c61de468482e10e6907361068d0b022e33b40e4807d000a340402c801108c2120c244847d0e4a340c6848d050f4e0d1a0a6c20d1a16045c67681c900fa00146808059002233e4073814d0e4a1e9c0e68483091211f46818d091a0a0d1e1a384ed081a0e7a0e6c171062e045c676806f041a342c67c846d0b8602e467a82e519fa42646848023003a036407381c9002201f402c814d0e3a1d0c08391fd0c4207320a6ccf908da08346858171000a340400e802300de118423580d91a0605348fe45c399f211b405c8cf5000a34040e58cfd0e8a1dec2e1474599f2039c1068d0b022e33b40e4807d000a3404008810700de3f1c2768d090e4712242c441cb88da039c05c8cf503960014680801d004601bc230846501b2341407e85c3849a308a236c0e7041a342c05c8cf5022e33b40e480051a02041c03782c1057633f467b82e50e8a072c0bb84710a523f34684420d817233d40a3846d01ae001468080b919ea045c67681c9020e01bc15782b319ee33f410682e50b8620ac684875d0e8630dc0bb446d800a340405c8cf50bb6045c6768107003a008c037846d01b6070406c8d0508f611dc68488271a0511b608b8ced017233d439182e519fa11b4a0a4723800a3404239811719da0724008807d00b21c943d387230ec602e467a85db020e1de402d824f001e082c67c83a119e60ee40348efd184511b60028d0108e602e467a85db022e33b40e4807d00b20044083801d004601bc17083290e461c947e387630f4e13b4127805b1a1233e4007900107420f146824329800a340408b8ced020e0074011806f01b6070406c8d0508f611dc68490b71a0502e601480b90652039c4468cf8865305c405c8329005211b415e82b119fa33e43c281ca88db02e43a54329800a340408b801d004601bc230847308e2342c68482bf01b2047425c8f2484bb1e9411e41cb822e33b403e81c9020e004402c871d0e86072c0c68459040633c205cc171000a340408b801d004601bc12e82bf0652118423280b901b10ca608b800502e2097415f82fb0bbe33b40e4807d1a0201640088107005201bc05d8f210652412468484890b1612e4872823c84bb45dc2f5869d023903be08d80b6800b045c676800504ba33d41728cfd01de308c170806f065e0acc1268cf884bb001417080291fbe519c11e8cf919ee0af4073825d19f903be23685d3000a0b8408b8ced00521e1c67881c50eca33f41728cf50e9208f41f580ef1a091d963a4846d003a008c03783ad2a56036415982bd0eea33e23a4c01700e91cd61728feb19f91cce08b8ced003a008c037873288db00ac23683b68e6741bc0818cfd20260b9467a46598f0e5452237c30f19ed11b600282e1022e33b40088107002e00a406b80c508c2121423f8479048a34246818d0519ea074404081c105ca33f42378fab08da01cc84e8c230c1b0574678446d99da11b4836446f88f234140e0811719da016423084851a120744008847f1a0602043f68707000a00ac09f84e90766341c1f283ed19fe503c6114005800a1214684811719da11840e884791a0a0704083801108fe340c04085791f8d001601583af0c1a308c32c8cf52a8a00a40378005056211ba32cd06d0c1b1e1c1f583ed2a2d14b6037858888db1e1c1f6911119e1001608b8ced00b20044083802b000a0ad415882b3055e342c67a8cfd19ee073c03f852d1f72070468283af07d2175c6b7876307d61cd4611915b2149097e3998d6e800b045c6768011020e0074011806f01b22044a9480db01fe34146118cf102ba07140a187791e420004386800484bb01fc08b8ced0022041c011802900de073c12e8cf904be33d4158860d202654a407f8c2319e20574236877908df0b2c68585e7047d11b615883298052550212fc60d022e33b4172820d04ba33e40e7807f00b2004401580230a5a1d947dc825f0caa342c15a873684bb045c67681cf00fe0164008802b08de33bc12e8d03065233d4172860d0a5a1e0c7dc90b508c611b46788d051a123d7c0bf8ef686530ca4306c485090e54e2194c46f19de046c05b8b7c84bb11bc677811b005611fc12e87ab19e9097623f811719da073c008802b041a0b9429687650f06097416383288a5b1d7c8218d6e88df045c67681cf020e1d240bb85290a5a11bc3ba452d890a11fc684852d1a0511be008811719da073c02c825b08de46043f1802b0ece342c5be85d30bc2447c681860d0cb12df601583b68f0b0b84120446f8056118423787678bce0eda237c4611a1611bca238d028e93045c67681cf00fe0164008874701761d1467a8749057e342c2348d0500563bbca96474988c200ac00e802300de03641db85e71a1611a4a9747458e921e143b3820d05ca44cc163903a86330934a904147849e33e208bc1470e8a33e408b82b3055e0c623d5c0b7076d1d16a968147018641ea0a6c621062d051e011814d028e187639b8cf4855318742f4414d818a0aa467e814719ea0944611814d19f51cde037824f04a233e4a948c228bd3109420f85670a8d0bee00e802300de036c0e080d908fa3412154c1172215051e3d582a8816f17842f4869e8023) (ReplayFast.packedGroup 6 0x2c6118147000655120a3c01101b6002c61180571a0a0bb40818cf108b233e2001c0110016308c07f8002801311c40048d08827b14e40c540118022045e005952c8023004467c40b9855e486201bd4671f360a52001c00319e1004600885d3022d00460058c230022018c7d44011903e002c611800500de00dc128825719ea33cc67d90131f36083c17b880b08c200448788cff027a340485780b905fe33c209eccfd1a161214a874037903e01bc15a80d9006e045e0058c2304a2095c67a919119e500de037881f001e34140058c230906340c2438d0120161e9c38883dd038202d467a85e5006e54f40358ced05fe183201bc00b1846001401c803719fe33cc073c20f21e102d6836800b816a039c0058cf881cf0a7c05ac0fd1a0a03143c38cf100de164ca98400b8016342c40f878719e2017c037800f056a341408b80d880e7011c781400b8016175468085d719ea174c03980c3289e08fa039c00b0ba6175468080b51a0a175c67a878719e2547c03990d9076102d607e8d72801754dc0a48397027a02d46808473001634147798cff077e0d0c1d087a701fa017440f878719e201bc8cb8cf7054e0534a99872501ce051c67c414d9b1e362ca8c4149816a3404239800b1a0a3bcc67f83bf06860e847db805d0ca2207c3c38cf100be001403785ef02920114107802f0b6a17ac0aa86bf19da3e6ca338f9d038a33e467b8cfd01ce0a920a4c651016a17bc0058d05027a03f440f806f2a32051e24d9012827b002c8ca8d04801702d4680800b19f253ac32c8d07016a34040058cf9078a07043c38cf107e633fc09d85931f6e34243df901f0f52340a05ac13d0f0e33c42428d0908f202d209ec81f00be001409e8cf9049e095467a8cf319f60114107802f06a602dca24413d903e01bc07d90132a2233d209dc4650776408a08bc4890745016e24283b7004e5514037805b202502e60ae952280b7363c07f8cf102063414001ccfb05c20bd41778ced000633f2018c5ad0b9d0076002870a8023039467881c11a0a01bc7e2400f82063f3a004c4610a5900160028d01017233bc004847108d634248948d02801300c467a80091a120014680806f001e070407381491a0a33e406b8733056a0abc2c18d0b19ee176c6b7925d0275003e08b8ced006233d40048d09003a008c00781c519e21e1c6118011049a33e490091728023035c8a3400f806233d40088cfd001e0acc0a3400f801e0b84008941519f9003e004800f1a11004608b8ced006233d40048d0905ca003e09e800f1a1612240188cf500461cda007c13d006233d40048d09017233bc0028d01022e33b402c8011003a176c0a68fb91f6e1d7c127805b19f2003c105902d074233cc68283c7204a308a0a6c0091a1202e4677801d004601bc0408d030902150479280d8827b04f467c80c3006233d400b8318827b00c467a80051a02045c676805900220ad41578d0b19ee176c03f8fa11add00c60048d0900620adc67b82bf1a1601fc00882b119f2039c08b8ced00b20af467e81cf0e4a1ebc09d80d700de162a09dc0b919de001468085290a8220b468140318012342405c8cef003a008c03780311a16122406c81891e4900c609e8177000a340408b8ced020e00a40188c23078e1d2c2e982370f463c8411e82e123d604ea09ec1770012342405c8cef000a340408b8ced002200a40a6813d039a342c0188c2302ba33c40e88d03039620c20e6c0b919de046c01482a2829b05dc0048d09029202e4677811b022e33b4008810700520734611878719e207140188d0b053a053412282e10ef100c60028d01022e00a411e8031001633e20e6c11719da002468481490022041c01481cd0e3e073c67e802904b907462408f0a839b002468480b919de01bc0408c251a0505de0048d09029202e4677811719da0044083801d004600a40378d05217211ec67880d9038a03f4611815d0b06150468180810e3d052600e802300de036c0e080d908f63412004c029001233d40a482bd2a82002467a8149057a045c67681d1000a340427680b919de004408381771f8e01fc2374177805207320a4c00919ea00a467e814902ee039c67c82b1039b0ca40e5c5d3047d05de67e80051a02041c08b8ced0292074427680111f8e053477a4149801233d41708029029208f2004c11719da0024172820d19f900260bb8cf9000a34040e58d0b0bb6073408b8ced03a213b40088107065200247e3420d82ee33e40028d010396342c2ed81cd00de1dda0e6c0051a02045c6768107055e0acc67b8cfd05ca097c82441cb8396053605c8cef005601fc0408cf7029a340a0e5c17719f20ad417d811719da07440028d0109da00440838fc705c20b94a9a8cfc82ef045c67681d1000a340427680590022041c00b80e7049a308c3c38cf102ee3eac392815f0f4e341c7fc807482ef01fc67b80b919de0014680811719da041c1878cfd05ca412481a90b4829b120c3108189084902e60028d01022e33b402c801100fa072405c8cf5041a33e40a680e70ba605dc68484ed08e21c943d38833074a0ee41a18cff049a245c6114177839633f4011820d003a053405c811702e245dc0028d0102ee11ac68191e70be105de011820d19f211b400e806f01ce073406c811719da072403e80590022041c38e874302ee14a479241cb841a)))) (q (q (ReplayFast.packedGroup 6 0x522c87f92b29a1715e467c488f911e4fca684c6452951341e79d88e28eb715dca06472b8d764a149059269057e3752257c4a90d5a142c2ac8f5d26ba206c40c88210f8a1f3c3f594e3249a13c42578597007e07140ab812701da1cac3ad410581360412682c401208a0ffa681c55924e533e60fa8cf89a0307e42869212843708e410d4cff8d4a444a2e1c6a50b8533f61c68d8699f70e1435b4cf9a0a2489c96e4cf789624d2c8254bbb9b7632e2545c31f011e158c76f827e94d31a8c3528b74940318eca5a489d8b5a022c3d3c37b24ad1b5e12182bd062107ae92181eb0d321aec9db87a683d707ac534898314f61bd436684f3113a1a749db8a9315162a5ca0486d6913b1bd436684f3023e07ac4c18a7b151a227444c8cf70c8a114c2e8854f06b601442649497140253b40f78bba99ef2a4c534869f0dae477c518898314f6227444c8c23140207bc67b87011aed33de6348d7694d307ac16b86f519ee4fe4a338a8d0dea29ec53486c919ee3d8c54b84f313062a2c8fc831095172a4c37a8a8d023e129c67c8a8b25d2191c990854f29da130c0fc8bba99f3157c1b1880104ae07e49814cf7952a29ac32285fb152529a64c18a690dea40e4366824328c60af4547832309f604fc6e14cf58a9e4ba2548cde91b5205746494689a8ce0c4418b82bd03ba0cba0f5ca7b0d1218bc4c18135140207aca7681ef152213cc547855d25952a46344864520721e9e54986d78bf62a52344c135140215743448a93023e07ac53d94ed19ea1d2ca774689825e04dc44e889921fa172a0f5c6a3152607ac36b8d8903d61a8c54986a5151a04bc31f889d11321a2236bc6a115321a2c7a98a6913062a3c09f8a7b06460baa344d1631dd507ae44c889d0d462a4c3528a8d0f4e2a2c36b86890d0e2a5c67c8cfb152210140f5860f02e233da67dc6a5151a15943518a930d42114c54c41eb880a07aa67cc6510d462a4c3508a990ca62a549fc85ab0d7617b432286f51f323e6c33d4cf79f4620ec67b41eb83d6183a67bc6851f2a0c4a3d3c64b0f4e0e1409b812f21fa17220cdc7df0fb220bc3f3819b0b3133d60fa86e10f260ce41908757250e486a174cf6905d100c631f80308d1b13d493145a18b421a348de862699e7070434e8aa099e3146488445a78ca6169a37fc05d0dfd33be27f88e299db13d414f4ceba06e4182667c465215919c633890a099930deca474ca18d4a3522646ccd10856333a1d7d08f075d31ae00c8029027131a60618efe984b00a401693e7223a0e4a611c1310256312a5dac05120d12df607980ae96e70134834494da6c23d72446c45f0ace109422b483388ee10720dcc1bb009206e2418c04f009606f2416d027105749e41884827a1d23e12408c649118d1f8e87e946c8f7f044c0c547b980924b623d7c11303a6062a3d5c0f30157012405547a9a11e0eca3d3c56b070a16742718225045a3b2a3d2c4b9096e3baa3c3c57712991e1631d8637157d1e0e5db863b15891dee2cc926b0a5d14c62a88577230614c23bbc62b052a120c8fd47758c8249123b3c5bb03811bfea7f84730dfd1d9632491da8ec700a400b822e80eb011403a472f9e561cbc7b1475f9bc61704706475d8c86099c14a435986b2108a3a5c56b25d11d2631b863117691d1631891268e874a6c5fb47379c3e328412b8e288e671ccc63487350b26322239ace2704a23232399cc6b04ae092c64f859319351c9631e94891ec63bec903471f8cbe41aa38ec6e508bd1c2e113865982620b7230ec1ef06721e4c2b186e08c1b1a3c2b091128b87158409191128b0714642c1458b8a1652aa2c1c5010a1a2f32296c57917c508060e98200898313044f084f513d5130628591c288df272c28589d488db4db4313446181a608fa22ccce919d61bac664440d98164a0a1e3c63d1e8a51fc31243b180c6039a1d2cd852a0d0e8e095915087430c7c31d87b8873f0c7c31d808f0ac64b921a3c37924750ca61bf84e10d3a495a18cc17116e50bee31f826d239e41e217bc3e30cf10bb6191939085970c8449f42a784ce3d8a152c56d09be0fbca4542a3a51e022a14fc4a906c6157c260425f86364ce212ecef3204a1a0a106c01702564faa105c64304ce18aa0e8c2f3065d073601785bb04da07020e5c13726960b720e0c41720fd05de110935082ab089c09b82dc829b1574a654149805e3b2c1b9948a828f1904327801e822f15649e840db8dca1b8c22a845d016b03dc054406f8d4a46c202dc64f263d007616091748023044ca26400b8086421a004c6e5037d001e0ee93e2800b104432090b28007000c00880c5018602f430e80110016308c0028cf3003a0024680800b1846119c2348d091a16179c02d4005841e0044061800b184608fcaa28011018601bc08182cb1a0a342c23285e71a01000e05a8cf5000633ec40582dc8007002c6118fa9000a33e4001800b1b1a308a002c0030016308c129824d000a33cc1078cf4800b0044061800b1846093411e8cf4800733f400880bf0016308c00280b519ea051c03f808119ee340c10a800719fe51546798003003b3414081801c8007001403f8cf7042a02046818011017e5154679800b1846000c00ec25319f1001e0a3800700020b8400e8ced039e004406d800b1846045c67c810301fe341467883d102ba464c035414785c2) (q (ReplayFast.packedGroup 6 0x2fc05c80d1109a0c2c960485185aa0342031c06300be35da426c055108a033c3d080cd05fe0b0c32486ab017e0194030805f0042004c349895d22a20b746268fe30172002437490910a9e0e54293831107f60c842468c470679211e355803510ee048c917484580aa07e43554199a22a066461447a18d56015406680bf00c6017c10381f922291df631891788d57034402a806300c21aac433830d10ba50d467784ff0dde208419087eb06120c4c9f9869b02e2211c490929910bd1aaea1a84c48d27018402f8d59098731440ad8c3c895f04d486842ab89fe341a104c3230d19049e0938693027507ee7d3814481a303440fd885b15c212bc068886710ba33bc41087eb09fe1ab402a884703ea08249f941fb81a212bc43380d103f60184031830106421bbc42e420980ca08246fd80611b3213b402a806300be08244408de918de0c741268ff083f707ec285805501a2033405f806300c2017c103884d1b3237a46378ecd05ca208c3c9824d067907ee428850b00aa03440fd81ed109a3b3440d88190f8a3b543be884501a221342ac86ab0772015406780cd00ca017c2618695065e414494b857b06463cdc65c82ab0f423a1a428c50b0ab2238c254881b0f8a130c422c11f05b10fe629083f881a34964030805f074a0344257852081a3033405f8207095e015406880cd00c2017c6b68dbd026a07e46cc8845126e13b42c48eb6908b01840fc8d9900be0e942798dbd00c62a44068884510a20c0490783210d4e3d7484c88231d6e1e4c2768339063a2202428d0f51eba20843f588bd10de13b47c44845827e0b94440831d21dd1aae257805500c6018402f8035254249644228ae12466215418e81ef15223664a8286ab11720b94877484590aa018402f852707491aae01a806300c20c04a1783210d560c6c44c942505ae08a447b85f711e91aae01a806500c60ce43c6881d03ee3d7435588f6895f493c02a80cf019a02fc031806100be0cbc2629431286a081c0fc8a9117760b946cc447583ea1a32129c7750d3a44b20fec25319390156439944311d6235c0c688cb01a203342bc8589095e234c09a80550aa2156c46e88cf09620de442c405599de20843f584ff0af2321c37782ad031a211402a88511a0e11d407681e7038e1fb46b281fc90a31aa442894411e7921ce43988d690a31464428487390e6533c2bc84c511d613fc68381f110a1444e25c911184da0c5a885c051282543fe2588ed0a1eb1ab435788bca1b343646018607172d436630085fb172531fe24c84a118fd218e32583850ad6218a739c37f0a361b3437186e51ce543462b684e49e731a6434d851b1e71433e2d8820f0b950e3e1c9838f0c9649a205ec0bd00e942ee75194a4a17310c401e83bb068604eca5883689a2f01ec0408d16a16f11cc11b50b18d461a945ed45839d96138a260c58309812cfe2568b3e8bcf1a7c25cc4b9096e00ba05ed4651f3202f2077c35721d1039e1d580ef005d02f60228f03018645fc07e80bd01ce083c02f90b10bce0fdc14e8ecb0a4111be2c1846ea163011478180fd204a19f2073c0451e06030c8bf90251de642c407350b58b065432073d465008a3c0c061805f103e45fc35f80e7216a1a7c08d82d910160c4a85ad465008a3c0c061917f0d7e409440f8ef300be039c93f90b18bbe19f2856c323063a3f2a048c0910f3d37460888fdb029d36562698f0c9b27082c24190e68393364c0e181c91b29364e6e88d92a14b190c2dd82650c4d40ce1339032a143120ca1d5087831212e408e50799f5242ec8514e65810e3992217c42f0852183a76bcecd1dae4a5a837c05f00865282836d3b90a0227227bac64d1eea4fa48e7506b84ce2aea831d21b0aba44aa82ad3b913d6145c5c243cb88b60f2c22a5049814e193c9565045a08a2ef431d8acaa08b18e431b8aa69323264456586351809410e35885770de10ba61748338a07b0054a42503b8bfe28d2215c0e3085540d6241841c9873057c61c4f759eea1722816c6050c122c9a7bad0fd04561742231c3231ee910ae21584630e61408e2ae92e08a1307d496e44399b7e1f9c352835d09221424650859f033210e23bfc1f50efd407e2ac94d0a0373c0c1fe500b93b618c44ef488f911e4142800c96d1ff307e450e42459d92091415f8aba9eab15ac7aa4d678aa6359a681c4f71a053fae0f295249fc31acc98b4c818aa632027efc55529213f3e0ec82069dfb1a7477e4fcd8aba43421d3c429074d3ea6232903c9f43193c7ac4f71850e3dc27bcc56b1ef13e5606e94769f0b018ca224e638c8e398a7bdc56521e91eae0d887aa9ed30fd428847af834a1eba7afc63d29113cee07b94ae9e6b009c8584edb8aa23b6a41fc631107d22ee45d92d68a6f18c429b4f238c6e3cd22c6c6df0b193c5618d90ce9e1718dc8eb4eff8d7617b277ec4b725a520062af88009deb15b495a4eef82b64e0276fc5532335398e37a92fe98773c5c61d845a9c53189431584871cc5389e1f190549c3f013c7bd41458392051209ec1df022606b409e4e0d8a823c5215dc2bb0c4243726f1c3bf29fd370e34c87a89b7704cc0968c4a94530af412149b7936e07c40fc8a28936f4a9c4db4d8d9fc233c2624c1f51891361e08f921a9b0b15e4a064d738c9242426b7d1dd0d36437a6a4c64b070a458c92b869d0b62) (ReplayFast.packedGroup 6 0x147427c86bf08b215cc70280c508f6121424080770bd6333434e8581221220848d587eb11e628bc2cc4e05a9e61166361851d09f21afc22c86e70dca3a1433c91f3020608ec702807705a215a48fd860305de3a7222cd02d09f21afc7378e052466031480c920100ee1b0c28e84f9103e007c42f86031d3a1c1470d920f05de3a0c1408458a46713e47378e0504721afc40f83af0bd616cc2da8c2305b20bbc917c01f0e1636da737c6c30a3a13e435f85ef0bda3c5c04a869d0a8a180c674ce6f04a233a2913c61b26d145f609b917ca42716248e7c1df0a9528b651693c511ef473c47b8b90908b207c37386e50ad63a1433c87691089483ea1c83108c0741b430192a2a3ff159c0948545013212e249bc93706252dce22a8b7308b547ee22c91f985020c4227cc6090c0a2dfc27c8b74a3e717bc2f685b5075e415c06b80c5267547ae42882d89c0b1b0c293820311e637fc70e8e1b05de3812479d02d0c0a182447951e7865a2db400f51dbaa161d8c16b51d790a206fa71cc32d01b1116622c82571c71473e47b863316d1470ea4984de9e7b1aa42a885771e793a1637386e50cf53a0e0f383351d061bac74251b19c3e138a8cdc661075a17ba3bfc31d0efd465623c83aea3274b1c24e867ca03318f480c518383ca03628c0d33307f52a2e31d8a8aa2fb04bc01745c38952170a8bacefd21d145ce34e85eca2d715842a98a56a2b704c461188470bcd44ce18981db061144ae11c81f6973f156c2ac8b9ea24f194449f4f518a321aa46788ff1104209647a851239896179a88fc4b9104d4476088839aa2270444183510fa73e336a883c57909fe321a87ec6ef14a143d69bd8b7ea1e30c746df50ef85b2434608981388b430c842d04a2f8ab2157451750c1946a0c7c54a4e058dd63812478c56f11e124ae385913502fa24aa849c181225e217c0f288f8a0f3089c017506d8aee506a82ac0a70ade06ea175c13f05d540de2bb9250a057519c87b419b8ade066a80cc66523fe11fc85950178c722442804cd732011404e029895ca01315b40314b8f8bfe2e3a801c95d09bd3ec637382969f5f4aac5c94fa78aba283a516c55d0ab628b27c4c4e305ba30d625a84b3044e08840174c33a8de3bd2355c6ab186a10a42188c32829315b405381bd02fa424c38582dd044205227c0d3591ef53dd60ee93bc9eb331ac16e4f3583161efc3b182dc8b0703d405740138026160a732c0131cc9039e00980e68bcf004c2f344b9802612e270fc0131c3d3c460098f749c53004c7144dbb802636ea6a4c0131a9133ae0098cea85f7004c17d47a580261e923f1c0130fc530960098c249897004c6254c238026308a413c013104d1c7e009871e9e1f004c7d84ef5802643c2775c01328a9003e009800e803b004c00e41498026052276ec01329993b3e00994c69d97004ca614eb7802643f2743c013200538fe00994569b7b004c9ff4db780264f6a6c0c013270d32be0098cae9ac7004c6b14d6d80264ea26b4c013264d125e00984969acb004c88e4c5d8026317265cc013205532760098ef4991b004c8e74c7f8026448a623c013203130be0098f349777004c8b54b6d8026405a561c01321812a860098f0e952f004c788498580263baa06cc01301b100be009802e92bb004c765495180263b3a4a6c31d03de0cfa49bc1db0609187618e861c925721dc8734929a9da287418f8a7a924318e4a7748f78c6e18c45b648f585e22612479c1f9138523c600980a712ba44148548faf037923ae11982e88337029c85481bd08064e5a0cbc6390c622a5a0c9c575032e46a449787c3032640220cbc19703364fb2471c64f014e0a5246ec50b12990e2600985ad082e41fc13688d709720e2475148d78026105c2d6907f04da233c469838906ea530a0e6c3870399234e0098aa1030e44b420b85670c7a3d042508c7f0e3e09ac31448cf80262a840c4912d082e18f41878ceb0c523c3c25080990251232e1368310917b02c48e5804909c522e605888998092012c16e48818ad2004c0c08881220e04c488948938ace105c0e0830f0a9122265bd8ac31725220616e8181293220c489a93ea839b004c1c88aa10312073243ec69f10ef004c81b485f8e16217a439d06d20a921be3208f5890cf3e042cf485f8026452c8838263097107fe0e981a503fd2176177946690b70dcc7c6485589da41e2428c01302624e12426c0130c8640cc13386291856003a423c2391db9211608190128f4304440a746ada72a053a355cc8d185d1a4e1a18366898b12a467f40d19c7e33a41248e6e819f162439940cd9e4245f205fc8ab268a14c2032ce5104a232e2031c435003d018616a8c4c80bf13ec92640558ca620fa01ac565221d00866db8d808027033c05f801305a21e82009c0130f42033417f884500c608a442686ab10a21a4c1618055004222244a8831d1fe21ab449540218d561e8406682ff108a018c428884d0d260154161860511264d5418e89370af24a72009c0610d561e8406682ff00be211403188510d26313432480d1006a1bd436484c50026231c86f88f10aea23ca009c4c501a20c2c35587a1019a0bfc422806310a21a4c37a8229109a35a405f80650042004c423885524e20e547d0892890ab0154161848d189221bc43e82091101213606787a1019a0bfc422806310a2))) (q (ReplayFast.packedGroup 6 0x39be2d8917c9bbb128424c80d89b2301b4322881f0d7e1adc9fc85ab00a63d4403686451b2244dc9f04d918d8601b435b93f900a616ac35f808b103e0e141ba851d24fa4e7411c80bd0bce00bc2c0927f27c254ec08d82031cde386c6c88ddd031e18248004f51a2c64e7411c90189c530c6c18e8a0699e312a49974c358ab2156c5d0473d86de35a22bec637287d0b169998e2882db207c837406d80da40341708605186a374467881f91042208c39e87eb0f2645542ff839717ea048452f912f218e0c8408f833d04b205ba090ccf110461e4c41087eb0e7a07e418e93f3129a3d442be857b0af2096416282c902423f1c0b6506f8c922db4341500d8c0a146461a4efd9dfa15e46164efd8af22e3a6e8c5ff16b53176016801b045d30d62ff89f4985b17fc5f44b9d8bfe2ee25c7c6c30bee53c22c5c5ff0b1519ae26f83ef09c511663028609171d0b460608c2c816f18f432d867880db01b416880b7103e04dc0978c4b0d7e116205bc2d100da1afc05b8459a3e6160205bc2d100da02dc34e866b06f21162335c4e30bc315942c0445985a2160440f806d0d3a02dc1c08c5d05a216cc2da94010aca06242a542d1903e02dc168849b08b214ee2518cb885a301b440f82d1026e04bc625853b0cb6211c80c453b8d7e01b440f82d1026e04bc62591f308b204d419092bd2032096c4238651127e146427f853b13ca14dc4f442d188b21afc1688f63243e217416c42d185a2207c0368459064219ac19682dd186a3cbc00f90fe8bbf449c33e42d185a2207c05b806d08b2177c35f838106f21c9434f84b512ba0cb416e82210422007c96142d1903e02dc03684590bbe0c8435f869d0b6619ac1bc82d10bc119ae27084e309e61b9c37291270cf1178622c80b700da0b64177881f19721a7419085e120de17745ce45e189e60f9489385ee8bbf12c4651856509c60e0462e81db210d116603686bf0cd6177c22c84cf0d3d116635f806d0bbe47cc22c80b70bc2191c2b58fd706f2117c7e483fb1e563d8c356cf7105b9178635f806d0bbe02dc3358459103e1a7c26584cd1f12178433e82dd1dfa02f4a7e83fa8bc31afc03691f30e4a1d843569369284d177e40f806d0b6e16d48be80b708b23bf42ef85e10cfa0b746e891f9045d37461c0804507f519ae22c80b700da19ac35f881f201a04dc34f84d312ba100411c8dd10611403635f806d08b202dc335881f0d3e40348ab895ca01b0e042008e9d808a0b72335c0b70d7e3a74899445980da1afc22c866f0cd640348ba91e6a3e712c434f51e78d3e132c374517588b21afc2ef9132a01b1afc8069157847244ca806c06d0d7e02dc22c865b103e198c75691570d3e25740aa900ca2af1afc34e85b70b6a177c8be830909c2052c1c08c5c88b302dc251806d0d7e207c80d823908b20fa41f785eb0d3a16d48be917509c5116640f80b70d7e01b480d82390946455c2f585b508b245f48bace8505ba02e41885157903e1afc80d823b1d5a08e41d583e30bc245f480c84e502aa1d84742501b903e17b42f7869d0b6e16d48be901a8a7713fc2bb853aa0df0ffc26f80fb0dce49b2794c3811e5210026ddc69d1b760a9280dd20907c6138280cc95d21c93ca602184e09d5b126c25180d89c0b50a441d42d18cc20eb416883590bd514ee3028be085a319841d6848a8597142c302915681cf2f14924406d816e1afc361852100da126c33083ad23363a742f5406d8d86148405b8e0505963a7411c86bf103e01b4a7e83ff07ee02f47da906f05b901b674e823904761afc40f85eb0cfa0eac29d8f6321ce52dc42e82d1062601b4073453b8d3e3ab417791e70a753ab61898311023630c425d818716d90b2e36184c105963ab2036c81f0032005c036884508013bf635f91329d5b38143618521016e2e7635f85ed0b6e1a7433e921f103e44cc196832b23ce54a45b68401173a3cd40c48c4b108b3bd44224e9d8bc2177c1ff92c51d073cb433e4e05816e1afc24e84a31c0a3d8c90f8725185e3e12702c0b709461b0c290881f1c0a3a0c11d80d90d7e207c65c869f0626516408d84bb00360eac1a6901a9d0702dc25186bf103e38e2737cf0d1d5938e665c91329c0b207c05b849d094616d42db86bf19720c449178313226630c47c281830c9251646258571044e41d416e8049052d32e61958e38985f061c1968312945b3f241fd48f380a6211602882dc8c073cbc7ac453b85b249fca8544f9803630ba165c6510d7e0b2c89942a983b60c4a05bc2a90d8614949dc80b70ae650dc35f881f09f208ec11c853b018a035423d84850cfa17ac4a584590dca2a5a05bd3b90d86149415480b70ca2321c30184b119463dec2b2936f238632e205bd3b90d86149415486bf103e13e411d82390a76480405b85eb08b223cc2b286031c3502de062881f08f202dc33e895d02aa0b4229dc2390d7e207c4228459075e17aa22cc69d0b6a116227cc81f0bda47cc34e85b70b6a1b9422cd17d09bd0aa622c86bf0cc20ebc32884f9190e24fc2b9860306420aa414e8a2d0a760c4a516c4590cc21afc1d784f90ca2321c2b98603127e0c84154829d04721aa432d86630d86147425b8321205a207c913922f28b20c4c33886e30cde080c47980d90a8647fc7948df5066228b2154c6bf03ee3bf48ba830903b60aa42a644598d86) (q (ReplayFast.packedGroup 6 0x2f65208acd017a2efa517c5ef258e28ba60fc85105b905e6112898510a205e253bc67d1f3617ba517c5450d3645ca357c01f0d5d046636f901f1402156408c496f8c0a28fa357c06d0d5e039c35b83830c8a4fe4112896f0d863cbc0898ec6925328044949352933347844cc4a019d9a208c3c98ed725ee307a494c92914e618c453b49298c6a18e458b46af80da1b0c18691db01ce01b436186af1cd20b647978137194a40a418891772336077419790991e6a198c8c98f7a8d5f01b43b082d705b2013c652914306211636a0189508a173ab498d41979d5a19f2090c06d0aba285a08cc06d0c0a2bfa073c1970d863ebc2ff81970c1216340738121207643d43508a951402206c77489c481cf01b40cb90f50c1224a407385ff145e2bb408c90c116ee1abc28593c4a1eb01b43618459205b0c3490840e78ad6191c1c2886327ee04bc0734acd8c7618cc56640bd8d423d7405e881a9f5f022c22c4fa7a1fe0a42494c19708b1163603685ff15d9065e0cb8609276616349d989288b1b16348168ecd0c0a206476a90f4951b08944ae4197951a01b4361881f032e19149fc9163044a29ee8be8ec6943b20a476a9051064616447e5458d80da16320cbc1970c1224a636186051f5d16363028aea832f1824036801f032e24a47d386af1eba4f1440d858d14f61a84a5a8a1c832f065c549863517213e9e00f892915d63e9c0cb9352a0e3193c8384cd580da1b0c7344247848e3352748d39319820f34748506f9d260f346614b83822623e2590c0f725c52b9e18f8a84951b45d49d986c324fa45d45c186c301161aa47ae88230f2641bc036860916422b9c54682c7183d2e0e361927d22ea1b0c0458b8320df18244944b83a2ea1aa435b835b0d86022c7ae8609103628bc83787c5249a2a3c31a8b82a2ef0c4479781dd154945d603690878c0a18245bf8aeb164e0c8c377506f945e4f1271ccc4b0bd935760888ff49a9317146ae437586ea535a11fd197047d2d1693f81389673012c02781be911b19143d3837b0b5e223241bc38529ad1c162ad88371fc1177e76a8fe08a7712e42a2446d88da39da264c64d26450ac62d78e6e847f08fc158829088db096466143e18b560e2c80c43dba7d245f48a842f7802e0e2c073906e858b155c2b18bb2824317fc5b54119972a18d454a40e7a2c6207c2e4869d0d3246c205ec80929a618d41f040b1825a522a036c12100da191440f80bd01620dfca1991631d464fdc34e85b1045245f427186e524a601b432280bd024202c4a1985b106fe1a7440f916322fa138c372897b0d32126c2518e38816302f4361806d0242352440f82f71b123a8c1168229044a0dc46468521016221440738b4523ce05f40db40e7844a08b424d84a3197236da058c6c300da048405e82f71b12207c2d68521044a3a8c6468229045a162c6a482030162039c08c8b390d3e0be46ff85ff28d5039e03682f71b121b0c0908d49017a207c2d685210d5208947518c8d06b6162c8ba86450a76177c1ed832d210e0b148128f5d0cfa206c40c86510f8a3b5407343db8bbe14ec03682f71b121b0c0908d49017a19142d6822508da207c29086a91d4632341ad858b22ea0c248bb8f5d103620643e28ed50306062416290250cfa1944073cc8707b6039c98984a9046a13240918a4e8bbf14ec0368121017a1b0c10182f70a421aa4751835b0b1635248ba83f1189a3d7440d87c50bfe277492689e68a7701b417b8d890d86048405e86450b5a089423685210b160b5418083210a760cb416290250bbd0b1640f8d0507fe0314162453b80da191405e82f70b5a3624112846d0602048440f849b0a7511b68cb846c85ef01b417b8229003e1c128f3cfc9015a03146824b45a4023c1468247058d8601b409080bd0a42191417b822d044a25bc114858b1a92080c797818903b6044c2b88b45223a0c441908704a23b09bc1579236968b160440f849b094641d47818cb9189a0c44989919719692ce60ed911c8e0b162c8ba9109127e1c1441186510f2619f41618b390aee2d1419e8a83063e288a5a2c5ff1b222d5259cd10910461e4c9a9833727e22ce45a28a8292df207c8f342f7817a01b409086c30b1635248ba86450ba225bc1ad86a905ba047c0898f5d0626206c19087c509921bbc17b51e7991a3adc2e451af8cba1d628bac5ff1869455e24391ae99b3536c33c497b847e4db49bb496f8c8a207c2e893dd1919129e8cb831085ef17fc5e440bd8d8601b40908d49103e19148ec94210d7e4fe42d5835b07060dc49d98985044a179c9f280bd09824f84253811b041a1b9417b865107b50bde32291d905ee336205ec6bf0d8601b40908d49103e16ac32291d907064fe411285e70e4a0dc44c293b3017a50848e585210982080c2d586bf27c249fc08c811b189a0e6c4b7897b12e24f7c4ba51338d7e198c11d85ec817b0f9c05e920a87b74424643881b07b62f126a4c7a70b5e0dec751849d19924a3c40f8645045a08a44468fc91f8e10046a48520911b115c4469077253d3f1e0548fc1231d36460fa946a9483282431d8a409abb133434f41219b221b0c036808b05c23f1c28c86091aba17fc1cb81211469449e16a93f6a1ff4b8c149506f903e17442e5838b1d6d400603a89170ba13f1e2ff8609138938ee1c28e3b29353d46446931d08ad) (ReplayFast.packedGroup 6 0xb742d885af10a1425643289ea9917322c1e783d719c940ee2b6856f071940ae09a838ca03f022c1c6501ba73619e2806c65b1ebe40ac7b14fcf9eaa0e427cec6450b62173a755c21f15153a560ed83009c633c5c8b88f4490e721cc9dc8f9c91eb15ac22e43c19cb605846d443bd877a0f022ebc8f50bae176474a48f59caa175472f42a991ea0aa2712c6270c52022443b4c8b9d560f7466941fd83fa48fc645824d1c6107f672681fd1c492d160288b449f8f01441c94d7d84224472010cd7d049a00826becd7d02b236c2737c287062d140e73791da887b10f496744f78a062fcc5ef84f717313ebe015801b027132ee14093fa85bf014402982de8b1b1a7434d858c8c97192c1ee83cf19753e7628b84fd13d53de68ef807505bd3d0e2da85b71d2745f416c43c187823a3a746c5610aa62972661c04f1e010f0666183c11d25192e66083d71d1903de2ce94e1070a15ac3259293255a012c00994b90152031407b84251e8529268b58bcf0aae2922506d33308a927fe4ff8a0c9e7b062418b419ba35208d408f819a9e47021c04182949d5f3c4404549519d5e254278fc38500693c5618b8c2b0f7d3bf61ba89851ac93b7611082dc9daf0c7418d89669d9f08a41bf87e29d9708a41584ec780ea39de8ef82dc808301dc02091df233939be16b82d91e5e08b48684e3ba20a358c02d4dfda37219346c0d41f1b0127fe18e831b13fd37ee31a94b4856344e4a7082b10b3928f62a88a3c8fc747540aa87e287b746e4326916307b50f5606e83d48307008c0c1492b903e24aa0a4c135029122068e2888090bf471442f445988b24362612c0251849333e0728cce9acb0dd46b248478b6e211a6fcc569229136561a68d949b7704047e743758b5e0dd268bc07d1a2d366635090b09adb12cc7bc47778eee189a19dc55d06751dee2a8877a8743158c1d0460d8d0a18323c3c5510f0d353e0418edc87ab00f41ea42fb810e0bea612c0191849341e0759526990f15548654c01862a3b2a5cec64329792cfe2af8f22954b157478a47e3a3721f8a546c3151d9d29ee6b682d694cf299c0fa923c94cf28940fc8976930325ac18f8980941b283418f8a6694ef2a0418f8a20945b01441ca496f9da223e24a8cb3f167924fe259917c90ab2b7c18e8a1883370d6c0cd44ff873213ba194c37f026a43b4a45822d15190bde1468d4e859700b41a9895081cf192c71d40bd93420c8c4d9403781ce02f401b82cb0c9213fc1998e29154a0bdc19444ff81ce0b2c05e8e290652127455282f792de1b7c17b43338ad60de47eb845f266628b217bc2f712de3bf427f86ef0666341a1d5c37f27ed0b2e01b806d0d863f7407380bd006e0b2c1d58cd50cc2207c616806d017a039c01b864905961a0c372881f19aa089c110895d04061b0c18683ab0ca209c416c909514fa45f41b784dd07f613cc7e48f0305a221548908c8690ab38046fe8d1d1bf237ec42a8d98875701b4361881f1cd2088453b83ab14f5162e0ee8f1e859700dc05e80e7103e0b2c2b68dbb026a3e2415283e30d3612d416e83b10be10b2e05e80e7006e055424d84a3093a192403686c3103e39a41108c2d12ba3e9ca3382cb0cde425430d830d05b23c0c26b84db07f90b2e74282cb0d32406a165c5ef241217b4a3d919881830e0402784e4806f00dc05e82cb127e38a42c586c300da39a4194881f0d52424c7ae88191daa0304328867d059a0a045c7c31118560cba060ced701812a963028b9d0c6617fc600493f81ce02f4714849b094612341658037103e11b4190858b00da207c8498605127e3cf43a142cb81ce01b436182cb093619841d68a771cd10b2e05e93b3006e1924073806d0d862a9416580c3059e2e3c18685211cee093c72d4aa580da1b0c40f870b1cd230b4110846d1cde2a9447c83ab02fa00ba737c06d1f3a05ec61581d7050e06dc16a8fdb194d11b6189831102f6514406c40c180da525458785f7161900de01b80bd059e0304061806d065e1924361809706260c348774097844e025c14b423d87fe10041d58394806f02f4073846d006e39bc24d8e290c9201b406a80d7065e08f4188831301720a0c16e87bf081e04a2737c0e708da01b406a80d7065e466ca338310806f02f401b8e2980da1b0c8164037817a039c236806d006e035406b832f0d8608f418880b91cd108f624d867d0ca2441c17b40378936035c3248661233619f411e94f7006d37460c393990a9111b605e806d0d8640b405e806d0d860c3440f82cb0a420b5c1138c2d1e0611b2616cb6d050230aa0c1c311062609840c180d8971f519c11e822105212b9e9cc88f89483060c08e4a018bee27924b7c2f70c0a43245ce42f7971e30b2058c56d28660dfc17b869d01623ada296c5770a5924a664692568d5f12ac8d640bd803e02f2090d2c708760ff208cce2915ce289205ec1190d5e039c05e84f302424032194c6051ba1048640f86452866458c7378328817b046403680e70d86207c05e86452866458c2d88a7a817b1abc35480e70c0a37447148121093a25bc05e41219c5201b450081211251046652086af0d52046451c80bd0bfe22364468a090636289a446c31d063e2a1a08cc6af01ce01b424e888d023218146e88e2912512efe0c49364817b4d4c2ff80bc911b22346648acd80963f1a520c6af0b15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a66ee894489ef1a8c2df92ab11123c6c45485a509ed443e4f0806916f531ae22c86bf1ec631ac7af457d8d4615f266dd10500b60d6c2019334860708e488742db85b60b64181822105ad31ae78b920688c3247c7b08c9e85b7167c23082db0ec60c1666d8f9722fe0c14069814e8b3f0b5c16c8131025640a466d45978b3e44842cb446198d60c0e18193312226336a181c305060611843d0536d8052005c80c851e99fb49f4293888919f939068f884228de33904378510b8ada04cc885948aa64f156c5e0510f8d7a43fe34e910e9ad3076c99390fe898f381c26344b3896635a41c3813309c94da682c839109c138167028fe0a6c3012c05a4c3b9e2e30ec22e50ff8aca43fa298c4ad0a6149262b5924911e943fe25890fe947b157451e4e258c7a491200ece250c56120c00e52c1a0ea116a930c08701060a4a859c64301de42ca92fc0ef1ebd46ae0958e3a9c7f034c06a86688e7b1cf471f5181a302540a88bc56f014649827c3c56f0146497a6a7c17d062d1c8e20a802e874b353c34e872280c301841d2449f893e3e1a4adc95b222e09b40174d4f882e46aa3bac641222e1894a2892c08e4715bc20b87752932374439148cb919636da496c267125a1d74188919d1a9d4d761338b8e839b07344695359814a0a5a851c9f1193e2f92467c4170416438434e88ce9aeb1c64851466784ce35d43338b8e949f15e452745a18c86438413385a0a6ab0b64a5b8f14a273100c12d862a898f0d8c26350e58b664392831c5291df53ce631e80d3057249121c4d4bf071128f62ad8a3c843716dc10d4dfd845237f23f1c2290fc5216e2dc9138896712cc42d4e739e7239ca21cc55f087105e618e9062818f031c0bc5093903e424a2e1c4fb0b85235ea5f88d68dff0efc37f5351903e30b26c2c023185935ae3598d849a9f03d46a74b9d84ce2e7498f8d6b002e00d495d9134a677082c6c9841ca66f04ac16e4d83810a02242a440af8b06360c057867d219247f229dcd630a754cbe328943ca35f16b431f862b235e2aea4dbc653136d4c9e0f18ca2a6470e0c1b88db6a04f11f481340fb81f60a5a3bbc2670eed4c7e5ce804d0eb94bbe2b192eea63b18cc30e531ba1624eda98bd19728154bfe8ea8eb6a5ef362401b4c9f8a024e2239ac73504ae092c64f52eb8cb63d8c7af94671df617ba970d2ed016d134621a84d110f94b760219020a5b704ac11088511dea03bc8544e4d84a2393296cc49708bd4b5e7c983fea5ab3f248128292a5a73ed4516520393e610144ea44338866480c3144e8f91123a3a966c31d20454b166b582dca583104406c4927863609e44939390a57b4ccca6d8628a56b0c5c6158f34a56715a40bf820ca56346dc09a8f8907020dbc76e802e9537156c2ac8a9aa4f349e460242f780960bda955d2db28a528b651694f505b919fe16392d4889f192406182cd05723e9c149844f0cfd4aa634e87a50b9d4a9e6c582d69e3f4b345ed4e9385ae088474940f79e3e03da950cabd011e2eba94dc80117814a4e5f984f517bd4a1e31c863b17514a161128928a50729840fa8b5e92533adc49452798bf6301a93acea3006d41262b790489897312ca1652739bba19f2938c2671e2949ae5ef856114c949a62ae8a60a4c74cdc263525da36a3412484ca630ac62f02444c90911113c6e3518f1aa4b32fb448f8bda9d4b101475252318d3a16e41c884e29ac32acc5d2808f14993496a438aac9a1b35849184c27906619e20b0c1ef011e34346138d2102c2136469252538c4e18a42dc841ca4a349fc0174d9785ba44d40d5875c9ad72e74024875c988331046b58c6d02b2365a927c37722f93a5674a8312a48b1c7c3135233a48a5362675c02f083633aa8d1d1a32465492605a8454a48b1a749df4ec38a5e3b0c2558bc6a47f07bc0ce523d8c6e1b82917c1f9245d48ee5b18a65238a418a91bc08f181545ce3c28bb09d1b45cc7468a8884333c5410c87bea1ab10cc86a8f7a8f7f4d948fd87bea46721dc8f94e8da2e63a32917c9b903e228aa913c647093a483e1bc945aa3ff15744be51fb81a609bc61551f997322dbc2028b8c910306045738880a3d7435c47c81e183c20c4a09ed399027a23e28f3d0dd171d47861b7917ca3b713648d850418866410431251c596c60c745325171a2e225f27f3c4df0d363f9a08ec185023946e677a82daa3633ebc7e351ad830a151a8cec0d72551464e5ef865317b93a3618e8a0a924324845b4863b152533c6a5d82909213464c8ce8bda9153204c95888a88aaf3a345ea8557149922a65ef8bc319e22fca450c909115222828cec35d06c22ef28c9c35f06c22e928bbc6a30d4a276a2f4c5470a9a1b9c21e931d0bd145d64c38865131145ce18f831b145545c60fa89b8a2d71aec292514983ea26a24c0ced7130140be3b4818b11f136466c889b48c5b15e45f9447f890e11fc3164d199a3215842a989748c1f40bc9ba860ea273105483f5107890218a287fd2eb0a8d43d64fd850d17b943be4f3886513b9436616b822123d53aae16093ce990315dc6404ea7803e0c4c0d684349917501416e43df8d463aaa1ecc31f011e4e8a1e9cc8b07be0f4c1ec8cd0955b2ab475392748333066461f50cb846625e2355c6ab16dd432631e8682a18300ac1c95013a0760e3481e904d026a43b480984dea163) (ReplayFast.packedGroup 6 0x1b5c59c4811816a007c804901f1d4642ec62e8f71009e37e406787bf8c7a188461340cf9d463d7c22c40b58dea033c3228f57003e42442d69137267e45847af80b52831033e06780b90dea007c7ab863d26f9033e652804f1ea6519c06190dd296e502406743619192105c7af8b1b074a286c2ae87bf14f20c7c1c48b190b4618e410f83611e362c041ad84b111a50d861d28a1b0f7e29e418f855d082e3d7c58d85a30c72087c78d835b06c24c147a047bf9192233a28fc37b01151346a5a938c8997304c5be8c0c898716b43d344b389ea15e42ac84a91fc23aa441d88410f8a1fac49991a688eb16cca5b862688e31bd4a0c443d8e5a1e742768471242a22121c6cc4d1ab20e34777816518a10e366ac8c3918790b2e0ff934082a70c3406784c302a616ac3df82dc82a7130c1868153019e147c16e94dd0d760e3402984b3045e40a410982ca871b522c34e87be848f132c65482571c59054e18680cf0d760e3436584d10f7e1a742d585b50a3e054c029839120e2412a0a9c30d071a130c06786cb09a21efc28f85b50d3a1aec27186e702a6465480d415389860c3406784d10f7e1a742d5851f09c61b9c42c80350b66080c03a80cf061a4de46ea85ef0cc210f412387690ce6054c2c08c411de110f66ea820300ea0aa48f3847526a210f23dfc6bb0d3e0b2c2c68dd501ae0eba28fc51f07191ebe1e991951559187e163892689a3130c16e44cb84aa096464242cb8d3e0b2c9ce44c3903e0b5418680cf0d760e3428f91d5026e312a1c6c30d2072033a07dc7af2681033e40f830d0dea03ec804851f019e0c3407d9321016a0e3403a8967019e03ec16a80751b162dc4863906d0b0233a207dc0cf061a1bd405a80fb0d92130c265881119ed132e3a5847509961da447c896f03163cd478c869f005616f4419884c89971bd4265861b086a35f495a44cb8dea1b9c2658ff30cf21a0c34f8b8f0c3e47f405c44c38a3e03ea23acf7125c6030c5c740fb8552033c16a8075061a02d407d874b221a130c881946f08ea40bc66644c3819e0b5407d910d061a1d2c154807509c211d41e9876912dd11d6101807520da16044b5896d132e33e44d440fb8552033c16a8075016a0c3423a9103071a4ba410184490986333407d44758552033c16a80750406130c4b380fb92da26f44cb89a9137e0c8c23a40cf81f643b473b82dd019e0c343df86c901f61bd409b812f09ae133c268869f0e96186c3b4821911ae4f247bd48d7a3e24b3a067c30d0f7e1b2406780b505ba476c3d482468f7f0b7446b80fb061a1bd405a874b0ed223d426d904d0c3610d49e48f810f7d23d646b9487155a033a46bc0cf106b0f4c8818ccc81f7033c18680b501f64c8473b838d0a3e259a36bd201106903ee07d82dc83fb432c4b440fb819e02d48ef91b11f5e0ecc07d41eba3be2ab207dc51f1559033e06782dc81a3192407d40cf83d60c3437a80cf0c36477c0fe8569036a2dc428f858120da0a3c06841fda3be07ac18686f5019e186c7ac813d0406090447a8d7683d70b7418686f5019e186c2b2906d0b0215b4838864923be04dc67894670e69033e16e81eb016a0c3406793212055033e0f580b5061a46c426d874b209a090448b8a310ec241dc98480ce83d70b7418681eb0d9207f4876851e83fb477c101851f099e135ca258a310ec241dc067d075019d07ae16e81eb21da39dc18686f516e21b5c0fe876122863a9a36bd4670dad07ae16e80b5061a29f48ef81eb11ae3d64120820314621d8483b8d770b1223d6890873491af201c2c0906d040623d446b44b380a6088425986cb0d9237dc61944b3a076404c2598df70d8e41a20b3c56d1f11008661f802102b6059c62b824f18a900860108cb2851f519c6c7828e9923005c8604c7ba3e21072629c31105662e3a4c0ce6104a2332a07dcfc901f601da4b3cd2507a523d65338c4f043e314a46bcde504ae31ea05ac30d016a245c88186450dea235ca2f93211bfa459c2c0856d0a3e4f9c7998b710d9a457c0a88eeb0d32007ca7c8f450cba23d403093131d6a313a47ac8350e021eea46bc30d016a235c36488f50a3e352416e48d7861a1bd43228a6b016a440c366915f0d361a6411482d522ce3ff464894f912ce53e43228a6b2206245c8f582030986260446b8449262633346274981922e080c26189812206472ca748f450ca2456466692ed1b3945664de8983137626fc352863b0e0936760cc8d9c92cf08a448b8385221a472c10191eb12ce4bb4666906d189e25ae4b58060989f260c4cb8961135125ae6ac8c4e92cf080c0cc8c4112ce25a44b59127a62625827fec64522ce1bd48af822923a611249c248f589b2147a21ec199188225b205ac0b51ffa147c8ac40b5a24e454418691590d963a8c16e822d0c8a459c92b85af23a602d421e851f11ea4e168f39073818641ca8e9d2f31a861eea8acc30d0dea4562282c95d09c1130e62691d31ab214140f784c29b3b18044bc4c41988230fc88a8259049e055c62a4d719ae231dc0ac8d9c9ff307c47fc405d80ae017465e50ff8d3643fa9c0c2c715150b6e35e82db05b204bc18282d6a6ef098c10d537595860a5a998d19726620c42527c577149d3d868aa8f6123514dbe5bd855f16dd45fe9998f7a887318ec21c4dc39b86440c2e44d039a062102889c577170d)) (q (ReplayFast.packedGroup 6 0x23607b827116c2031c531831d12b22f0448481f50c9209e45678c030c6e1b84811875706420c94193831321c205c419d8c071f9a096c046922d0e8a10ac375859a959f03dc114827916c2031c5318909178203dc18e8b9d0756301c5cb863309224c544fd427996c2031c53181f501ee1a8c60182291d9e03444fd8203172e01a460440f7959e30f45e0863b04f2300c5b082c7018e298c18e80f7180e16b45f880c714c62d841639433172e12446068c48987b2b3c13c8c03018e298c5b080f7180e16b41c481f50f4e2ff47f28b970aee1e443f593f3181b145c4fd4bf197ba36fc3c58c0c84f32d840638a630d4618e413c452f8ada04d47c440c78a5e30f45f88267018e02d46c48c0297e330f45f840c78d462d8412d8267159e0c6c10f82c7018d315644e91af1d4530f629793270aa20e945fe452f92be007c1d1852f08b12fc618b831102e206041908bfd15aa2fc2297c01f0a5e1b9462b8b6125622f7461e831702e206045fe857718aa3b7a61ec01f0a5e1b944af8c5725622f741d18c0716c230f416e811f13f607e49118bf0987b098ca28895f18ae4ac4601821d1ee2322c0b8818102f62ff461e8577178232fc2994c8b84c651444af8c5725622f7418981bd0376047c0eb90f5187a4a6a62bc17d27aa39bc99b452f803e1924603900917ba15645b08f57242e2f045fe8577095610142978c558fb21f9c68089fa8de3098c136801e8aff2fc42bf86f087470e8c7574c51824627ea626c229276d312e1308292987b193c24b8f871c7530e60c48cea8eb307c43ac475b8aa21d6a058c0b10115309e80a8c0a9827062477e49a58aee49ec997900e8aeb25a418b44d182e23b7a13fc5750aa220bc8e087df03ce269207bcacf0c6a182c5b080f718061a8c13c801f14c509e6163831b03ea134207bcacf16c20b1c31a860b003e298c609878b0e9e1dac8788bdd03ea52d407b821d05620b745e0949d040648da07bca63063618d4305827904fe096c0478317178205c46c380f69827007c5318acf16c20b1c606c94d13f52e2e9ae90e1058224aa5c2c0b51ec52e06280853096ff39ac73f824d19c92df62bc92af1fc12ce623d918296470af41778b8e95d33adca6b4a8f8a5216024dfc641079525ae7518ca492d302d49db42ab83e20aaa29cc5390b0124f60948f24915b15dc45547779abe054c57040318c9a16b48f2826700621ddc0e0931e8eb314347b046cf915a2e0436785fb16fd1b3e36792110eb224f43448b23151e0b1c36788ad17022ba48b68233228a391249ec8ad0d9e0b5c112933112d22e0474a893d15d125a659186cf115a0c841918ae90622465c74a46cf82a60c2c36749678616054a0c2c6bb1f320612499c6bf07c24232456c75907062e1480680368eb33e64367c06d170916c618585b30d7e0b6485290b32486013c92843838d76061637a81530d9d0476322811d25220614211841d1d46362406b80c5090646bc90c867c848b21cca1984c0830b0614189853d22521914948808925a226120c2c64501124edc2e8818507164bfa0c2c645276e4a442d885d1191617441c18c0082971d3c5d1411d8c8a25a47518d8908ee1d64499808912d6061412286bf115a3bac08e8111291a1b9416a897b0601047634d85ad094619144b3814b023922b632294e712d109166c480890b5a09120c2c08908ee19144b485ad1b123a8c3ac8185048b1e9434f418592d6128c32289690b5a3a8c6c484770eb224cc34d8245044a0f8c45a84770eb202247758313030a3ab4a7c86f50d8109167cd820f048a3bac4568f630dca46b47c2496f92de09641278c9892df32b41288e4892d719144b48d89044a19144b485ad1d46362423b875929d224cc65181891dd525a6967843b2715259e756826b248924ce23b8ea30eb215041894927924e09641288e46924f32a41278c9491af2e5c3298b98857f235c92b85af0b5a4b3c1fd429d857e0a747c548f581fa3c0c75f8e9c91af3a8c963471d8dc61c72464c1f9164d21360f8946a906300dc361806d1ec60a9c05a8e689023207c41345f5a19a17d2041c0830112116a392c05306fe329217bc7250d7e4baa063c6391dc102d610880b5018e191c24e9117194a1e9c2d6911c818f031c652804f009637e40228053016a021c00f945105ee4024a45856d00121a6c41892010e4a3ac40e987bf9d5a0fea17bc0c7194a013c0258df9016a007ca28801b0c7a0114029808705ee1bd43df8f5f0eea3ab40bd800706251dd666c83fa85ef031c17b8ca5008a014c05a92010eea128c29084008eeb021c63f846c85ef007c31e9451018e3294027804b1bf2014c00d80b5010e00240db87bf02f63d7c7568cd91db1031e05a8211010e007c751837105ee4594251849b28a24c8c7568c7f018d0bde05a801f1d4608440439323003e02d4322808704223a8c1b8830f0eea197440886e50d060bdc5dd8851036d2046751820d19191dd633c867d0dca0bdc9d381ba857712ac5c540b5816a007a067c3d321162ab205ac0cf016a0aec250856f0c8e0844043808b194a31747b88053009e10d48eb845d037a19bc31181d30ee90aee3238211223a445c44e8ca4819f0844426911d019e197c157867c819f0844426911d10221b9405a808b194a2ce47a587010cfa0aec067484d90221b9405a808b194a) (q (ReplayFast.packedGroup 6 0x100c0ff8037255627544fe855b13d6146c246857916fa4bc43289209011907fe20d81cf802a16040e74173801a03e423b84a503c213cc403841d27621ca477d802d0056006c26e8e55193a05cc27584e71b523fd472e41739e4e34bc27983b908ee00541fe82531f2637a42c88e5d0f5a078c6eb8da9032205ca0f0c00d01f213647138e5b1caa07fc1bf8ec103c20f021e3c5911bd10f0600a89e50c0a27aa129c60b103e395407c80d90e3e0a6472f85d708e62caa0f0c4eb09ce07846d44201a39e4f220ffc00d01f2389c26c80510ed241cc2528f0f08fa0f1c76085ef0bae00dc04641e184a639720cac1451bad05463de8f94801b3d54371856b084e06546f481e1001a3bcc0a6400d9cb615ac00a8e53279a3e34403869b0d3a045487f81511b5207fc0068c9300860fac57486d31caa17c4275807193ce28044f5400d8772396c21384bd007205a438387090e5a1e641b3800d101e13a403841ff9cb6005428891951caa0ef4a3a41e1897a3da426c8c931ca60f5c07281e10072005403587090f321a4c1b38e550682415a0f0c039002a0ee41f4806b1caa1c243cc8692832b1b8c2b58427097a00540ca83b906f2394c9e6916f1b5207841fa83e91926395401c86930f2e1e7421e8de31cba096472f8dbd1c89078600a8d2b1dee073e9898e5c832b15ac288814da0ea329a071c6731c8900560ca8e5f01c6005472c814d1bd2329c9d38e510dd636ec72e419581c6324c00a8e590ce613420adc673194d038e00a8e59213605346f480e31f2635e2071ce5b029a37a40ad8e9f1b5101c62c08e5c802b05346f48203002a05346f480f9036235e40388c9302b2427c6d440719f9200560a68de9214e07846d48195002a394c697814d1bd208040ff8e5b0782056c6498d7900e20ee41f380e322863942071ce5509d6207c02c80e300f6073c2c78e5d1b7a397c2eb930d1f6e42da0ffc0151ca606540f08da9029a37a407c8f9f192605646bc93a703fe0c4a100c14d1bd24e9c18041e1829a37a48bd819581f2005472980730de1059607187190125005607c801507720f4403b8c92802b34bc0a68de9002a05949d3831482cb05346f481650862038c0ca82711ae906560a68de902ca10c40718195031a1c6482d4195829a4c246f440158de234bc0f08015002e01140218e211af217044498e2b086200f423381951caa1e6c1f6836b097e396a0cac14d1bd21c5c82d818d032a08046eb4467886200f40a68de907320d0c85c83690bae1e5c6de879d1cba3ea427690ab1b51059623484671cbe36f472e414d81f2053464981651b52055c75f8d7883c303e47814165829a324c07c884d1af2059472d907b1fea397444983f503c1224e07c8076909b053464980f9101907862c98e58829b019c0f38a91109a078403381e70299213603381e703b62a42085c175021636a224ad1471bd10c0e2328431092903e616883031cb239742c98de901fe391407c92768e63164c72e46f1a4ee3912268c2591c89058e8948dd6829b2a440b1814c8607040c72280fd24ed05363d08d78822f433c9fe40f781ee0534138801f0606053413880f70a9e15fc26891f50c0a4ba408b44d181ee0c0c182d32111390c0e18193d7029a09c407b80370bfe181461a8b9f170a4fe2181c14d0a9e0c0c10f8453173d0c0e0a693c327ca03dc36d84d10c3e096c8a542798d7a0c2c16b82d9009e0c0c182414d829a09e439843a5903e029c9ea870b074a38ec11086f111c50e9624c84a1197211b213cc0f7074a37f413c855917b509e607b83a527ae029c6fe8117103e153c426861b276a17ec13c86bf1126089c110912291271afc05382dd282e456a426c3a5022e424c07b43a581ee0e946fe860523e90e9607b83a50c0a37f45cf43a5806e0e9407b473181ee4c642bf8a9a86070c2c4138303223d15fe1d2801e89a344c407b442b83b20bfa129c1e3279105362a786f529aa03dc7ab8a9a81ef094ca64860501ee0532129ca39148e03dc0a68389006d03de67a8a38809b191c20b912d04a61a7425b86e920c2224c337845b08aa09b40268c0081c341d44a240d1909a3642063cb61018e298c0fa827901c203dc1148031180e10ac3198bc119922e5c06889fb21ea149c101806918f110ae07b827922a2047c5b080c714c603845ee86a506fb0c74811934502f109e6601845916c2031c53180e117ba1a942b084d1178210ac6038631063a408c19083130b4a09e41ad837d1e36087486882dc89a32d840638a6301c22f742b086a5063a18dc81186e106421d5c189817118a2486a13ccb61018e298c0708bdd0ac21a9407b831d04f210ac6038631204620a419087d7062605c476f8fa117f910ae07b864f01c22f740638a6316c2257c13388cf17fa0cec89a87e109a109e607b864f018e298c5b0895f0dca127422a89450806027c13c8c07119e43842088bfd197215dc67c8b1a84f32d840638a6301c22f742b086a501ee0c74318922d0dc2096c19d40e184f2300c35180e084f3023476580f681c3300c07b808d16c2031c531831d12be07d40708631180e233c8708bfd06420ce43c48ed50afd03865b080c714c607d42ae80f7011a193c2138271063a256440486e120461e2c3ab8321064a0c9c19f831321c205c4603833b24363f342d2825b0076038448786550e61) (ReplayFast.packedGroup 6 0x37a437490751bae070c3378e4500fa397c07582a104b21bfc04640598072000407c8059087e02aa02cc0f900b204b2035cb4d00bb17ec5a540599a5e016403883b9002a3e54383802b0f3a019c000803908ee015c7298ca7093a0afc3398675083e397c23a8de32666395202cc0670016017201cc00b01f20164088880d0072017602e81388073015c72980f900b2203464980391cae01c41dc8015031a01ac6978f9501ba10b47f4406b80b201ac72d8e57000201c41f48e5508d603e44068c9300ae394c00a81b11bd20394857815b0bad01ae02c806b03c607541e38e5c80d701ac697800b00b202ec07c800100b2203402b84f300e20ff423c806b1a5e06c46f485910b12397205dc0491e0101ae07c800b00b2203402b80711926394c72b8345077200541ea80dd085a063492a85c11986388202ccda91cae016472d806b008601760278c8280b3000403883b9002a3da41f48c931caa01640a890831a5e1e8c6538c831e4201747e04059800201c41f48e5508d63da464980590102015c72984ed1cba11ec05d818d092a11ec40f8059002a03e407281c51ff61c1c3a087ed053203640ef905d1bad02ee000807107d239542358f6901020ee407c80bb0e0e1e74a3c85d71fd6394477c8de91a0e038a035cda9000201c4005806b09d213ac72e8e5508f60fac06684f31f5e130478483b6819b324c2798e5700ae394c000800b002a06341ea8d2f1e4e06ac2608581280e1b4a035cda91cae015c729800100e20ee400a806b07d63954841879f0f461c5479081451bae03340c681a5035637a4697803d01be2452066c01500e20ee400083eb1caa420c3d18f21028a375c00590d080d736a472b80710772002c00a8c9300d602ec383872d028a43446eb40bb992600547ca8ca719063f04697406b80ae394c01c8071077200540c683d51a5e06c40d58de91bae07ec0b44057800201c400583ef00ad01760d5819480af396c76084c08003000472d805700e239642ca92d71bd1015e72c80011cb616546f480571cba12148a340579cb200042c78e5a8003396407c80cd025a00046f4805d0e6207646d081c51ca613cc0388057017601ac69740bb802a52b438887c101da0ee418181911caa375c24281df0b1101ae0fa80151ca652b438786fd01da03e49c1827124220b5c7b88fc11c8651f47224057802a52b438487990e0e1d04396803900ae01c41dc800b023e03e460e8971109242146978049015604e48688427020e375c0a181750d72073c944405d802a0004729800b01f206348428d2f035606d40858520800337a407480011b5204447fa8730800301c41f28e5508ca0fcc02e8c9301da0ee400a81c5199e13b472e81150e1a3e540358d2f0002329c64180bb05323f8a08ac5810a5207140c68747290606046eb40e980e20f9472a846507e6017464980511bd203b41dc800b01f204e48688107022a04446eb81c91b5201f466784ed1cba160429480e90e8e05d40c88d2f217a111485f40e99926005438680bb05323e546978ca71fc6320a066ce5900e20ee4005801501f205cc729805107e60f946498e5501d23be409c8f011cba041c6d484ed019a2212074c81f1cb2324c0748015031a06c469780331f2a1c2438a8093229e109c72b834b14f61a020b9c1731f26324a0b9c203002a06340d8817280e3002c238807083c345244b641cf8f2a0d141d3840906d20d9c37b85a5095646a4169869682e74214697410b8eca459a038c0710016149a038ce5b00162dc2006c0510271002e0b98e5502160d240068e590016396c038858f20be3972085c00d1cb2002c72d81731caa201c08541738016396c0068e59078601c40f086ce80e3002c72d800d1cb205cc1bf81ff07ce073c03883ad0b2a163c6f491471cb901c672d80151a0a497403880d51cba1e842748da8839f3c240e7925d22fd07fe0058e5b002a39540f08ec113d601c445a803683c3139c2758e5d03b335746d441739cb6396440383f7021716542c78de91cba07647c8400b801a396425e80f909b2133c729810b084e002c096cebf1925002e005801501d200e4a5687090e221e643e0869306ce0dac72a8341068a395c04493331f66170472f8e21212e178c70f400b81f20eec1e88e550016324a085c4d91ca6003472c84bd002a05cc1dc810b1caa0d0c09681ff192600e40f094ac83ff03e475f412d89b2394c07c84311a5e1eac02480ab1bd206340d58dd7025a3c0c649412d802a52b438387410b2639746ae905d1b51042e28d83b909b2394c26784bd002a03e41f68c9301d200e4a5687070e121c443a087990f8207fc21884291a5e395c3d580ab1df64b1c9998de9031a06ac096852921ca375c65190810386042a0ffc01513aa0dac7d980370bee397c32d89d282e71364729800d1cb212f400a80f902e639540058f171926395c1e88039295a10a41a281e082e7136472984d7001a39641dd817283c3491c3844173802a03e44dd8525086234bc02494d5015900360f0800d100e073a046ce5507d6324a006c00d099e135c0e782011ef500360f0800d002a03e40448477094a05cc72d8f6907d2146c64982bf1caa095c710808d10664b3c45a8071009e133c07c8d691b5213b472e909906021b0470f8183209502360b98e5b1ed200540f0800d01f211dc25282bf0a36)))) (q (q (ReplayFast.packedGroup 6 0x1265658b5f16324a0c8e64047809a003402c8f5b0afe159c8d98c2f008e04a404c840f009104a600b8efc8093006c37a804900962514454849d0cde4d3c15b93cf08b1012616e8049008625144548677269e0adc51840e38032013400680590afe159c8d986472552026420b854326c9026600d864708aa11740b9804905b9011e026800d00b23d6c2bf85672366036c20b8413032a00bc07180591eb6159c8d9857f001a036c20b8195082600bc02680471eb2140c10990dd244a0c42026c00d00b215fc2b391b30c8e12c401a88d3032a026402681cb185e209c924840f082620b48be80471bba22a47f7867c813301642b391b3001a12c446981951df901367ad85672366003425888d30dea3e3402c857f039639a411791e71e32030c054922722d61162006c0591eb6159c8d986f5001a12c41c28373070e0de40e68195009a209c7348689194a479c18880d71d5501360068379070a3d6c37a8458808f09a49a7400d91e601642bf85672366003420b8099009a37441358ddd05a226fa006c191036600b41c9849d008e1a742db82130252066c006412980b215fc2b38647079615148fe81b0808f06440d9802d07261274023839900b215fc3238567038644ac0e3812923c60f2a0e3c047032201647ad840301ee15fc37a80371b323a344c880c710521ff40e441c39eb61bd46cc839901ee01642bf8567006e3a344c888290ffa070c201819b038e031c0e4d2790baa183a0e3c689006e17bc2f886510cc61a6c8f38b8f0a8e0b7412d8171023e184c91d41c3893a01642bf86470ace04a41e580f50186031433e8b8f105a08542f882d121e506ce02c81950ace46cc6b1853b0ace374402c857f0c8e4f2416883ca832b00a45df419180b2159c8d9838906f606446128bbf1ac906462b391b300b20e246098f2e81c7150c30140479eb603dc02c857f0ace46cc37a864701c63eec779804708b6105c0c892d10a763bf46cc80371d1a264441488150f9e1fdc0ca8f5881c7191c02c819101c506c632384a1260e24f20c8c57f05a223cc05481910337105c20784131c1a426418941918ace37449e4812881c701642bf85672366191c968804d01c630c418b818711e614ec016820f042e433c1c98311093a0af4197821b05fa4c2c09483cb1fde463a071c0e3009b159c02640e39eb61bd40c88d990ace4b4407b835b00b215fc8d98647006e3a344c88829102a20bc40487cf0ffa1fdc3e5878b032a0b7408f805124b214ec0718c25093a066c1908313062205c412d923b230e48b432884030cfa17cc094419b806e095439a8337278d06564c88d9901ee0d6c10e8053194a0c4419080e315963d345af40e3a0a6102c0718bf30c5a4632006c56725a201642bf800d05b906462b392d123663bf20bac21101c105ce323849d265a4d8422e40998c8e159c20b923319e61d9c83f86291872061c34e865f0e3e37742a280991279038613793ab241901660b98567236605d40708195014e02940c8853f00b106560ca81730ace46cc0ba80a50322062405380e10a7e4ba4323849903360a346b28c5305ba209c868833308b1066e0708489093219f20cac1730ace46cc0ba80e11ba2027c13082831cca49ca0c8d0bf293e12e20b9c6470ace1ba420780e1011205cc5b681e528b105ce0b9841301c21504044864703223cc483c4191852e2a8c0528263005d05ce0708413081e00a400b9099180103862b38d8302e6217c07041738ace4b446c18e8b0a92151434e84b702ea0294546802f061e05cc146946916460b5a0b9c5670a92151425b8d8302ea029432392d102e61ba20bac5671ba2191c09492c118963772070c56725a2191c20784131f4203840c38b6d02e6089c9ac4173951a00bc1878221154503862b3841325a2191c18b85471946098c34d869d005e089c05282dd052e2d14070416986c22c4a0b1c6b30af212a427a86a52596131441c882f201e3f0c0e380ed0faa11a415694fb09e1056e06a80c501ae032c4a58a9682a3340c9bd414d8b5a082c111822b2982106c0174145846600020a1c7bb204a191492b8ed906aa1dd2096c2571001045602983910a3653d2085d0770ec2311a083c4ab033503e643b8f38817302e462940eb9f9e4cb2074d1b3223d038e287929281bf4a9c00040dd87ca1caa06cc76120ee040c6238c52819b0c6c16380bb864648a2059c0b304b2095464740b3996e095c71940938192032ca5f8668811b27f45ef812314c901c606182b529650166909858080af14a42124039802e44d4054400180020b6200ac46508620eec0b2400b8272013c16b4001802a03e403883b90002015c729803900b206340058427087e34bc01e808d19263da41f5880d1cb639546d484eb0166024c38b87131f5a10f40a281631cb902ce0388001002a0ee402c818d0016109c01c843f1a5e015c729803d011a324c1f58e551ed2396c07c880d1b5213ac05980df240a37a43d181a51e420652046cf9501ba3fa2005c00100b2002c6f481b31f260532005c001007202346978059031a015c72980710772005405d8e550686002c72d8f6919263e54412870704e21e7486d8e5f0ce6391413a82731c4202d4721400b89e63b0400584c08177079c1f48efb1cb615a42c88e5d23de06ea046c0590002015c729807100923c9c0d881ab08a2) (ReplayFast.packedGroup 6 0x1d543c983c3011e2a2c1e082c3078e0b1ca849352878f046466a92fb078e047c1d081a2878f4d2c8148035221a3d2c1f98c2887872894176806d142d0f06350839f04b64ad21ddc93f1f5e3c321dbc6b50646118c7e18637075b290c0fa8b3a875728dc5778cf916590e9e6868d7087430dcc3028a6684cb00b432185bb04ca0e0a1ccd16d1f4d020e041907524c10e2601b8372870f022439143838c4e40d43154373a45e45c21b8d4c5003d0dae5ea850d13e50d9e4ae87f486c3339c736824d1d0102ce39b8d8f01650d56a338d8f05210d1628b850d16ed06de0db90d707190d062808d6a867718dc2be8fcb0f161bac19f92f90b350cce717824b1c950ca6926823513c50c0e28d896685fb0bf412582551bcd0bf66f0824f1bbd0bae18590df02a504560298fb512ce3dfc86f83ef022a08a411285c508a61b9c34185712782179a16fd1b70a5d0aee0be88770c820c442c5862684473e640e3421582ce1cf20f0c1670a4902de4ba831d136101c61108296808f26a403889c9016e085c0458e2903c23b5c4c188730d52011a038c071138e02dc10b8d891f3208a41118c4e816f01c44e388570c0a272405b85fb138a071c32d85b0816f18144e48071138e02dc2fd89c4825308a4921407185be182c37a82150ca201c432482eb042e1a8c3188653138a40e433c84f313521234925896d28be37dc84889c102520aec4de42eb80e2085432993b3138901c610a865105be1bd442b82eb042e1914979867b0ca62714976876120ee1aec2d58070842b26a417e8649042a085c2d282df0dea0c0c18e896d0eee3d5ca2f89bd137627042558577190d0c0e17e82df0dea186c2a782151352192410b86310d461d1441486e104b60c5c19d817112da4cf4a2f89c085fb085410b82eb8d4626a44c1860b003e25b40f08dfb1149085616f8215130626a40668f99132d08569d98dfd138a1ac416f93e90c8a1bd44bd89a92002182c4b681e104060c7488a8d7705860854980922885bf182c01b89c885b716b441b42d386160b6a06ec6450d6e03741c142cd8aaa1aba05bc65b016d0536a5f814c819b1ad4066428f9b160a3a064c0c91e710afe2b692b0857b536471242b78c764bba15ac517268d0ab62a99088854316dc89542838aa623ea002c6650009064e2a9819284ff4f3496c42758b5a48c2137cd830a7509a618e923e84a708b4942403d903e11b200ac03d002908ae17586951e8d085e593826f15d609a410b800d170e08ac5ba86f51eae28cc4e1821b82461d6210bc21715260c6c129822b14d22484404878b04363f92129c22b16ea157c2a9825316d109be111821712c22a4a115c21715262c9c18d822b15d6088c10d846284572c9c10b8a9300da2e4c4e1826f16d209d41158a3284eb0b1c18d8563011e07bc4a6878b0e9e3df40d1426f80da1d2c5c94217964e09bc575832304ea085c5c9427584de09cc13a8b690dea09bc57583230c922e4413f8a3328be42445c38b75080a4fbc7ec927a84ff09d447b94d504de2bac19192cd19f229a42b2911284eb09bc575800d264228cc8898cf884e7535437a8b8b21c24d7432f844e84df3e64134c06d1725094e0068b8684571af4185859e844715e4367421b9192270a10bc6ef0d9d0856140867b204e1a0a109ccb921c1082e3e287d9020d0806731849d0cc2016c882836d1175070e0e18cc8839b18cc8d240b78b661bd431e80b7039a19ea058c645016107fe1cf9139074107ee1b891d883c70b34625414d829a00c20efd391063636ac3c541d9903e30ca0e7ccb91d0d073675e92ec809b0c7c0264145a54e05120e4c30b0d7a0b7c83441c78dea18f432d94091a5a19ea0e1c6f506f64a3c24e814283674a8452a419b890a0fea0ccc5cd2821059e28d819913d621ac279819b036615b4194813513f200d40b386a313e6264c31c827f063626e20d9c1990a3606cc0e189930c7218d44fc819113f9070e0d9862f0a3606644be819b13d615e42798ecf13f218dc31889d513fa3f5c24e8f3f080627cc4dc84ad03ea1dea0d9c1990a3625f44f5857909e6070c76781b28387066428d897d13d615e443584f3038604dc0d9c9f90d4606ca09bc12f026e4a141d541c38a3606644be8993063e47fc0cd89eb0af200d44f98581131e1a8c4fc943307560644431835925f6012407a8d508337146c0cc89eb0af213cc1bc837f13aa27e431b86a3033625f40d9c77f1371066e26a819b0363315c958419b95c243b41bf84cd070202d48258699062248940cd4199833201b427981b10d523d7440c8ed5036617dc41889e713464dec4da41b393ca26849bd89b28363066403684f30c0a25dc4f289a10af2223c4d9419b8a363f720ccc37f24e906461bf8ea282e7048c0f79302825327044e38405137503d690189fc81c74eec2e540db9c7e19ea054d2ed0cf10266358922880b316bc2e7404d8ac618ec409404993aa51cc4be4047858e3fc2006c00d00b23d6c2bf85672366011c02480db082e104c0ca802f009a26147ce404d809a1a247dd80a9018603d48f38a30809b1bd406d8689128a127433790f708b10126023804d001a01647ad857f0ace46cc37a801901c604a446991fb11322514454849d0cee31a4024804f1cd1012644c8d9901ee00dc746899110121e2c34482dd008a01243038199146d)) (q (ReplayFast.packedGroup 6 0x244388565015a221a099c00310ea001c098807b0606146c101884910f207e40348d1d1f7631ba004c13100061bd443a800710da0b1c03d807f0da221c419190eb03bd001e099800300fa02040038875110e446c05687dd10e2200c0998131000604a4185888b26aa45344484007826604c4001807d0102001c18e88df22361f74401814b11ce438493883211ea6002445b414b810201fc8a6861702962382003c55d026601f4040807b000e237c88d87e10eae067c0f88852800f15740998131000601f4040807f21a607d43a687550fae1e4488d800702520c2c49d9355245a2502003c007067104ce0cc813102661bd443788d10c86231c46a800310ea1574040807b029a0a9c470839706c6168c785821d2589066609981310332434c3a68ed5035d06d6351923c835f190c13386f50c360a9c1cb86b1226a438429e8321237a18a20ccc003026601e4467887b029a222c31b83e70c8604c4040807b0dea186c1f58363086e1ecc0d7888282974ecc1cb4133833204cc09880030296224448685630dea535432485651246434c3a78935035f13d45d1414b82621bd400183e70262020403f814b035e220c43d857929aa192497883eb072e13d45d187c5248233b41ad86b7111506be040807f063a434c3a98757100606d20a5c00307ce18bc31988c710f6240448190d309ea052a0ccc1330262239c46886f50c92231c46a88d9000621d4319864902621bd42b180810af213d4978839727662e8c4708fa3229904ce098856725d104c64768003112a434c3a687d7026210244a341318006225447690d30ea6200c3ab855d063a020403f800d122604c44a986450266258c31981b48267244c3a987b70ede23b40018895063a020403d807f029a16b4458863b04fa4a2c15b41318006225447690d3001a244c3aa855d063a1a8c31b882e8007000c09888b100f204cc4a38157a2961c2c13184b9253104ce00188ed10d207e403e8b81127104c600188ed00fa0204098894710d20b1c88d913f265104c600188ed063601ec03f8869058e4fd43c5876b04f618ec0068912815b0c8c004c07d0102446c7ec93ee800f0c8c4614003837201ec03f80030d7a3d4c1858937065a001c18b80111a6d001e35e830b126e01f4040830f06b2376a001c1b9035e007c03c800702fa04c416c82dd0012000c34c86bb0d8e1b240a98f57015a0bec62e8a2d194a011481040ad86222e3c8b680c8801315b43bb8303095e0304392836f10ee0c445c7919d0785000e09882dd000e06e40cc81af003e000c0049267016a2e3a004c2dd02fa47ac03c80090266226443b8157062241fc8b680ac82af09b47b88ef51d4504ce040807b00fe343c6918d3b02ae0c3c42783231a8d002616e8079026624740df800918f61b9c973413382fa47c44c288991ee2232c15d919d18f5000e09882dd000e05f40dc81af003e01e403d8003113221f409991f1097504ce040807f016a35fa098c00702f606e40cc81af003e047c09a93d90022020403d807f0b0204c40fc8d1b1a4e348c18786211a3e1bac6944131909e0c8c13c4007837206640d7801f00f201f4040807b06264d0418b88f9064245b41368133000e047c095813104f207e46e98d11070e02b213cd175224e213a003cf75000e1b9c372889923ed04ce00f831704da15b409a8ae102660c0c80141b9835e007c03c8279110106660d7801f0372066444088de833306e445b808110a6066446c41b9835e007c04086bd061606e446f82d91abe214c08f88d50a1a32020dcc07900fa020403d8569225e0604196832b1bb6345418b8419158609b431181b90bcd0d6635e807900fa01ec7a9812b0616490c68a91f1130a3dc20dbc08100fe18d40dac6150d0e1b820d7d321081e0fdc0da81af036e001c1ac842118f640cc35e914286b33d4c8ce41b7835e06d4207842d1df601ec1fb90e106b2108c2108357018a120c900933f0862390435d83971d920fd498982d905ba40fc36481b6886301ec03f8d3f1a7a1bac69c442d80fa01ec03f8ae52252099c689440f835e01ec1fb808100fe34ec68b830f1a8e103c90081bf1a4610b429c8d50885b020403d86eb1aa611f42c98d4c881f06bc03d80811a2e01fc69d830f1a8e05ec0da80790b0e3544a6a8b6d0352350469183350aee237a1fbc1af07ee10b468b43f7836a06bc1fb840f06b2108c1ab933f233a0c4c216c1ad29a9103e241892a87ef01ec03f84210eba099c16a8d36836b15a4a6a41af835e029c03e80810dea19246b994d528be06d46fe83f7120e241488d87dd1006453489a890c87ef0fdc3198637226a253a1fbc3f701ee020403d840f12320d8c21b87b10ffa453489a8940881f01f4040807b22361f743db8803086e45341b1913512450fde4708f5307ed09e67a9812b04f1102603e808122350fde03e88c512363dcc49d41af835e53521facd351aae176c6a543eb8ad2159443f43e78aba156c43d43e585f6452a011c02300563a4c3b143d780da3e6406343a58ade0e921eac1f922a90f461338c3922690f2e133864321c244d42c58628826715b409993ae878f2e2c01b4219801a08621e1c2c10d210f062b786412a06117c0518386823318143618119140e2a141e0850900da29ca1e0c78d103a33bc55b41198c76109c51f811919aa0874350882f0dc2) (q (ReplayFast.packedGroup 6 0x3c2928873013900160138195000a16ec501826d08fd00160ca881f0692338404a801728e206d482090191406001482741b5a8e2005c1a485b30b5a10cc64894a523a906561a48ce1036a06dc04a91fb26ca065408d811302fa1a7c16e85c51e6906de50184870692211c1d941b5869206dc40f8ce1036a0c5c0dc82dd22a23b740298ef51922046c292936883730c5c1a4881f00a2044c017822126ee0eca0dbc81f06163d4c09490d91d2646c20dac34919c2207c1318095036a45f442891b10c92484416a93f91b8506d600b834905ba45447b880ad19220e442b58c3a812b207c422802e804f0254015802706a6006c41383b5018a01dca43908f0d7a14941e941a1970a007a04acce1012a1ebc0d081af861614920d0d0571ef2192a0cfcd8b06a906668ce9098829b45b405c414b915e2a0a0a1c1f103ea26c209bce0719d904ce9c78b5882630dc46db40f5898a2c0a077c15512b9039e181923481c34adc20f40c184b23932058c96b21b902b61448ca4806b207c09b837f1d9e00d42c090c305ba089411680130a0a1b9c372941d018e050c0c8897b07d2126c070882b1ce102060bd820680ff060400f85ad0ae901f635290668093012403e89f900fe0204182801e810326e403f899300fa27e4024800d13e615dc4be83731fca1e443f593f309e6039c260407f80fa27e4024800d13e645441148dfd023e332415889e124fa0dcc7b0407d809200344f980f50d4603bc03e899301620a9c4be89fd0c6226e418e898f13d501f607a89b90c721a8c03e831b0dc101260408993009227e44ea807f13c2157c4dc807d063606d2040c0ad0102365c0604081815a01fc4f089d5009227e44be92c513fa26e418e8080815b275403f89e10abe21ac1108227015a27f48708267226a0c8461c817113e62b544f540ad843a02b44be89d5009227e403f89e1167e0c744dc40ad809227e406082a701dd01264ea807f13c2157c024822900624fe44fe80c70ca627849fb835b13d61304702404993aa01fc4f0855f0d4a21ac4c9863b015a27cc098897d00920c7c41784390eaa2724099831702e206240d08253184104ce18f863b04b60e7c12a8dc88263007c95983e5011502b6322886b0a5202b44be801f1b0202d462a40ad80fe27844ea8529132618ec2af818d011e0c7c45c814c80ff2754435807f12fa158c098813306420c44056814b132622e4024863b063e053680889f313d61604607898e829745443f18263249d02b6056813380fe04cc421879312fa26e41b9831d067104c603f897d026226e41b9831d06721e2476a81339fa627aa098c1cb096201fc4358321062606240568eb7286626e41018373008e0c8c4d393e1018e43544f58525048a4722056c3210622275403f897d0ac627e44dc831d036a01f44c98267015903d68ff807f01ed03be2fd80c6818337f44fc80b113aa27f40778321018103be4fe807f13c20c44897825b13e603d494090c48183169403f89e106c618dc060821d08161fe44f584c10f960a7a060c07f13c20b7408f9094816321ac058849d220a016c1a590d9074a0c32058c07f13c203dc93e800d13e640441058cdb0fce43e203fc13500fe04c443580b1018227e203fc86b016227e403f80c18c0e011a03fc86b016215b4876816700fe030405a945d01de1d8c62e88770c7a0e0a098c167068d03be4c980ad063e007c4be40ad93f227f44ea808113c218c4351855b10521f5c4f581e10e0a15e43298fdf018e27cc258856528ba44344dc83b7238604bc40889a68103156c31886a3105e1f2c2be878b097a0d8c59f821d04aa26e416e8eed067e047c190837319420a0c897836a80ff05548768221042901f610f863906360b1c3c9877311de0cda03dd06d0b023aec01b91f88013430c2c08eb4800f18d42d34003800601b400180070012206c03d86090c0a3b3404085ff072e16cc41d878b252e0bb432890e71136229c0c88b7880f7000c004881b19de22fa004c009000601ec040866700f901ee0408003015a087403d8b8500f901ee3b5874f000e01ec03f813101de001a098c31b058e09da077d0d310d902b666a8002810300dc001407d8bfe0e5a03cc6bf24fe03bc0174007800600dc00180070c0a2382004c06d0005001e003887500061b0c03c85ad060a4bdc714808b044a08b44b4892925663152003c0070006002447092f71c52087444b831f0aba01f431a88e70b5a1e9c30488cc80fb000c350807b00fe4b92004c6050005001e46888530006158c28c81f1000e20843f5926511b1001e0018ee900da22da001c07d010201ec0018007001202b444b831f10a604c446a8133040615740f8819f0ea61d343ab88030fae1b840db911b182e304460588e711be14f420b8543117904ce056813111aa001c44b86350c7218ec47388e105b62342098c0ad10a600240038897063e01f403d8561024606843a887c7238e2362056c007015a212c00490d30eae1fbc64f88a2815b002418e807d00f601fc1638131015a09ec36d819f0eaa1e447f2413183ea0022056c76f0f1e3f92004c00310ea001c436807b00fe0b1c05688710646002436d81de815b3e640984009800621d4003886d001221fc35282c7063601ec03f82ed26861e2c31a86390ed622444458277043a3622004c00310ea04c437a81330da2) (ReplayFast.packedGroup 6 0x1f432486a3169a2c1c191811b17de00dc06386f5025e20ec3ec812b259a294ca2f8be31eae40245d582cd179104be5a68b0720a204ae5a68b07064601f432486a30c0a14b496680c728be294a08dc07d0223181413980c680fb044455c807d17d218e43518b4d06363e6458382c7019a4d0c32886070d9e398c2ad8baa822301f4a788be880fb2ae44f3807d018e3634088407d93ce2d3455c831b058e4fd43c887930fd601f43678517056a0f545d5800d17c501f65a6831b1ce6070c5e48bab0c7601f2088cb4d05da0f5c58340ff95c20c0ca2e40c18ae25352054c0c1168e02a42ff8b42818303fc0608b4081ff1bd40548b430c8a3e6456b8a6b046600044d68b3d0af204fc15486e91b6614e457340eb90122e8a060c0a90bf62d0a054c0a9030a02a491a89ad1f322b5c59e8579027e0aa4344919b29e636cc1278251049636e463190251b4d02a65a3806d01522d049fc821d0d6e0d6c5a38e2914fe16ac32286a1006e2e148068a1f251e07fc59740a98c0a2d1a04ec0c119650256054867a80b30ddc02c40038006058a041c0030e4d01ee001877880f3000c7d5407580061c6a030c0030df1009e0018fb88043310c024400f8af21acc2a88b81268a22aa004c0050012008411482170d46003c7cc8075008e080c7fc852500da2cb451b8c6b17320c742ae863110121e2c19f825910e631e2010c06d000a011c0078ff91f322cb451b8a991fca1e443f58005008e327c367400f800a00247cc800f00ea011c0368b2d004e329c16a8061171a149401081f90aee445465a920103aa161a030c027001e002403a8ca705aa431a013cf990116116435f800f243e002465d914b00123e6404584590d7e003c90f8cbb00da00140238061004e094400082d500f247e46bd81591b5a0bc418840798d7e3e64045800f00f1018690f90cd0e5e17ba013cf9901161164013881f18461a7435f800f00c201e63238ee70ade19dc2928fe716e501867cc808b08b21afc007921f00da00148fc800900ea14943fa927d19c5009e7cc808b08b21afc007921f00da00140048075226617b42fa8fe30ce219b433991bf20761aaa007cf990116002422c81a10012207c292820f044e003c09a8366801f002403a845904761afc036881f0a4a0014023916924fa003c16c88f119fa0bd44448cd302b23712007c6bf22d20b5496d8e8e8013490c007800901161162004c0090c92003c16e91df24860014013823f27d21162013c04704063fe46bb400f8012192479180052766085c16e91df2486011c00782031ff235dc27c823922fa3f1c293927d0ebd003e00486491e461afc16e8c23001e00b411c939c801f00249d986bf05ba43b4921927d0a4e2ed43248f23184604ac32c800510a2447c03c925f215201ea004d24305ba477c00486bf001e28c490f8761003e0bfc00bc0171aed003e004881f0d7e0b7416b82ef04724f4c18985b324be3d7c34f854310a20eea004c0090dc60b7492182d7262e207c8ef8a310ec20bfc6bb80171b021162004d24300121a6435f806080130b748ef800914621d8483b881f2486073c07f8d77001e009c9fc801f0741009e007800505ba477c0048a310ec2207c83b81cf0206490c4168ff70e6e191446b80258c0a085a007c0050012362490f82170bf60f5a004c2d727a64c5c004823b25c100269e991bb262d00160048005001e009403a8aac804b003c004800503d60b72007c1af001d005e1b992f70741003e00480051ef20ef47cc85248013002400280250d7e003c00b82f52415005e2d586bf27c20b647da84d3168a207c53d400f804a1afc00282a1002e207c16b800f2372008c8b44017804a009c2928025000a002417a85ef03ee0d3c48b8ccd0ce619bc00b8a30804f1afc18581c91e12207c2668f430d3d00960128917001200147cc8459022201440459007027233341c28769029d0096004802505ba0b6417c82250b8a48e47da8094804b3e6422c401780a603aa007cfb522fa2ed2004c0090d7e005c00790ed0cb23ed41c7400f903e00940288009002e4fe48d8812f09a6209a004c01700124d6c004800f0616149a004c017001e0c2c48b8005199a009c40f82f3010649f422c92f71b124edc21d869d21620b7402892f521a242fc0044083810643b440f869d069e0b74028812f22fa21f48c48eb7069e3cec9ab844b052a0862041d1f30d3e365416e4027802e003c185802706121a64030d3b708b1009e98b800e804b0b7400bc00f0616005c35f8459001e005c35f89170616022c29288730406018402485fd07ad005e00b85c50d3e005c2e28053044a207c2f38917001e0c2c01285c705aa0d6c00291371dea148c93e811b199a112422681bd04060e6c030897300923464a158970804b17140298225103e257434f4017802e003c1858458802f014c00b9069002e00140128053054208ba012c00f002e009416a822103b203bc185852520b100960298025207a08bc2b5864f0105005e1128017103e0f8200bc81f0b8a00142f582251dea3ccc002800f0b8e0c2c48b852324423332007c00f0d7e4c4411c881f05ae0ec40138017192217149b68f08804f08e435f8917000a0ec400b927d0a4641ba00bc3e10045003e00784a70601003e00786bd060e3e5c921400f85ae245c0028e91103e3e5c1eb832d0bae))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec35d90df018101d605b8b59016e01d456282c703862fe431c86a314ba00c49b5813280eb02dc0e18bf90d46250c52e80fb077200c42fd80c7054e2ffc2d2863103920c8419383250622096c02481ef26d604cc48782c90ca21bac32a833b00ea166a0e4c0b703862fe452e85fb018e0a9c5ff86310d464b3207dc0b7004a00240e48a5d16b20c34024806903de3de463780fb05b1073e1918158839300940e186070c0206145fa41538012054a0e1c1c307b6014405b8a5d17aa012409e8be6838702dc0288ac5038600245898b59218625820e1c0b700a24dac52e8ac5006200d45ea86a503821e0c5ac82c7026507063228cc9093a1e9c947837b06ea16b4566871d1ea1036606c8036816f181401b80b7001203640d08b0c816f02dc97b821d0b5a38a43d382f70d4217fc5608a5916aa4e045d940b7834201b458640318062070418e8b530c0a02dc0e0831d16b1070605b8a5d0062181452b40b78dbe07040e18a231f3240e450a84f3016e1ad419181f9149e22aa0e1c31d038248d481c8303037e02da0e0c1c114b20c745aa41c1806207042fd8a56838300c418e85fb16a500c60e08031038507060e48031838208a40188a5b063a2d5a0e0c1c1039e0c740288b58839f07040288a5c83930c7c18e8a828387281418d8a228383182c01b41bf815206e609e8b48836f18cc31886db0dba1e2c3a7806d177a0124530922703de06740918bda836b4384133933b065a00ac96141aba2e61e1431c8a9e83430b8401b863d035633540d08605166a0464870826722da05347d341ab801a0b8401b86c3035506be2dd802904da44440e092ba83570c349aa41a186460684284878d103a3b3430288e88343181487e41958c920c5c61582dd05220a5416781ab00220034055417586c614ca0b4c0350011058ea3394a682b7040463f414fa2ba3c7a09ec12308c104be64f804881ff142495c921a804b002401240478ca23a12012c025030a04f40128aed029e085c594804701fe04bc31b8b6b0ad65352097c13d15da053c10b8b29008e0c8c3518025259a04ba07fc3230d461ad409e8025152a0c6c31c92cd206e28d407f8b88808f03dc09e8aed16520c8c0a782170d461ad40ac8a9502b64b3451a9093008e2e240fc83451159056e09e80250c6209cc5ca41598d4618e47a6415184b6314a0a7c051004904f601280510bf6085a097c777146904ae4b386d48143026c05090e1197244d46c9817d10ed00960958037025e0094095412f825603667148009201a0362095c00902562e34577812f042e04f459683230aee4fbc1d5883b171639a43f987d917320874829835b029e0b7c1568b7a829f100c85491f8827b2bbc09786b5042e1a8c0958b8d153218e4596831b064640da097c12b171a022c2bb83aa825704bc51b812b153200245778b2d05da1e2c3b582c7001a2dbc7d283d8825f04ac54c800915de2cb4176878b0116085c12f800d15624dba095c00d16de00245968aef025628dc18e85090f1615f4816821682570024849411d82d22c7208bc4f3221a1302049c1170d4a19149d98093283a2acc4b085791799024e04586450d4a024a08bc645023a045c07b941d19f6022c9a6411da7664e949478cfb023a18d454c8ab302a22af208ed3b315a218b44b04117822e4ecc966801f1415045e18d86e10f260bb208ad4e5208503764b48c5481b3036437280510116002432286a90eda03747ae88230f26045c9c88fe5064607d43048a0e81bb4bdc1168225103e13cc6aa916322fa400a06cc0d90eda037206cc0dd0c8a03642d694f9012a194408a80cd022f17fc3048a94822b00243548051011627fc2ff8aed143229d428a867e81bb191406c85ad29f202543288051018e0374028808b001201447468099141629e422385088133014416380cd0132286c19081f506263f940b8878b0f121d3c99e8aa526e2003457c40dd80a2037206cc051006e031c06c80dd8c022cb206cc0d9097a03dc35280510116002401b8e8d018e014406e86011531037602882c701ba2054414934310063b548bc8b1c81bb01449d28635001a2c74937896081b3191401b80510116024e004900104060c341b98c6f103e0b6416b910f044a458c8be40519f32024c028876122861bd432280d90ba23a8c0ba831081b3024c02880d9012601443b0914301ba4f0437a92f31a8604546c48e9906260894753924f21a104560498051278241dc3b086450dea3fcca9492f32286350c6c4811d05b2045c09581150d9234140a9412b86f6259a08ec6f5023a110488c412999ba372c0ae8e12822f02d4832801e8127191437a86830cf611f408b915f20721b3436a80930d361a6435e85c9044a0b540a98c8d1a1220b438f82a91481045e32286f50cf63e6408b8683213611f406e8ca702a60fbc751882c81bb037481c405187b61bd4326861b189a1a742d685ab103e08a47cc931b22a2393c09e805121a20c4c094919d018211247fb41298bd24a442a6411b88f6056a088d2d104dd01f6063823315c607d450d405980fa04445f4864d126208a471480c702363b3c02c89671d25046e5e486a513ce2d340888be900fa38a40638129160e0c8c114811b175637f46c48a53263a2fba08dc11117d201f41148e29018e48446648966822301f408d863117de0f5c088411b87ae) (ReplayFast.packedGroup 6 0x7561868373040638020e7c1ab0c0a00340188fd7080600dc0c881a114ce461458241ab893a06aa0e1cecf0a362c9416941ab801a06aa0dfc501259506ae0d58fc9244d06ae0d5837907f63cac7eb41ab86f219049078fc9037e3e3c87281aa837f0de4320920f1f9206fc2678400837f06fc320920f1f9215ac1bc84e51ec606ae0d583fa837f06fc2b583790c824f34907826d00261ab4025859c837f0de42b5864108aa4f3420a826d22f906e62ec8df083570de42b583e91419058e321881f21c2099c1098aa1220d056e81f82dc82b3159c01840d981b2421a0a5d2f70f4a44f2088d3492095038e2f2816281bb0c8c0668e7d0c3d018e2d6863f01c61b9475194f30221017e1288cbc8063017c028806316a600c4034c607004900c602f805100c626c40318b490b0201a402f8f990a02018c2bc803100be2b6c09f91eb1b9e370428d86cb0d9202a47ab8b3325a60d8c6e3406996a6018e031815902962c340348bcf17c24afc95184f51e8e27b2034c05f00d2018c0ac814b161a00c407592a312c22afa034c05f00621ddc031814b179e1a940ac8b0d00d22afc19180dd00be03dc7a6863504462fda034c02500c6052c02f803102b62f3ca6a8ec70ade40ec4f68bb103f201a4248835d19a21b5c639415b80621ddc02f414b80a2017a06ec05f00a20564031805f006227b458683230dea052c32480dd03f206ac19e815b05861d0c8489297179e210428687db0d0506ae0a5806302b22c343c48ed5252e056c3a1414b80be018c5fa8159161a1bd41198031157e449406682ed0e861e343c984350f023d5c2a78f3703561a2c370406380be3e64031805f006206e45c58b11133e1bd49908d7315e64eb457e81f90a1a0d8c0df821d04ae052a0dfc137160506e6031805f0d460564538831b0c72087c47f854f25d24eb20accf9900bd050e133864306222e3c8ce82c124a503ae09a851b057e12d43fa40759fa61ed467640638bf600c402f82e100c603745c5807481bb153ca6a407580ea2fec03186490062017c37a86e92122016406e850113dd01d602f83230d7648d403a80eb05d627c45e981f90d1a2f92075c05f00c6535402f90390d7648d417584f301bb050c01880630c9203ac10e856f01ba273c1b1825703710376318821d01ba095c0ac4143828627620dcc05f0dea05644f18ea1065105660fc814b98424c0a075c0310ade18c4031864900be1bd407580dd20a61fc43fc8ed50fd64a5c97e910081d727644e7813713c50376018856f00c6192402f86f506461a8c0a1836301ba03ac5d3414386461ad45e281f911550376018856f06c62e9c0fc890a80eb037402f406380ea153c02f86f500c600c206ed23520720c0c07b407586461ad40ac898b156a40c40a585011155017e06e803100be01d401b814304e202ec5a98b0d06461bbc5f041438286017c03a803702b72e2c018414381ba017c01b803101762afa06ec60500bd01d6036805f80be037403a8bf9158a087c5db86370d462d645b3937311fd017e06e8bf900ea2edc018814317aa2f641b1805f1b2e0b745ff811f00922f9c47e926309f6131c3e682570e7e05bc0fc8b5880bf03745fc8075176e050c5ea836317b201240ad805f17cd056e10e80dd17f201d45db814317aa0d8c31b87c90f861fdc76a8d33081616845ff4143806215b45708c57057e054a06ec0311bfa037207dc4f51ad50376018801f017716b406e4075806202ec5fc807501ea2b145ac86390d46012448885fb01ee031c5c290ec81eb0e945c54075806201d44a480f5003e02ec07d904911e641240a4839281f7007c32380a703c600b4015801b1c7619dc24c8ddd23a205ec82a815b062503d600f849d220a016c1b68425253e0e9406280b91cd102ee44e80b79bfa007a002c025000a39a203acf57006301d407d80f50d76437c01880b70176077c0e181d501ee050c0dc80f70646056455581f504122ad20a1ca7115b60b1c99c81f5271903d60ef80b700ea03ec0e1803101ea050c55f8b5314922c345e782c7019a1a949a186511cc606aa0a1c1430bf62d520a1c1df028617ec587414381ea02ec0a185610bf62f420a1c323017602dc0ac8d0b156903d601881c30176077c03a80f50d4e03ec34d91dd016e06ac0a181bf161e2d5456082c5039d06fe01881c30176077c03a80f50d4e03ec34d91dd016e06ac2fd814396a627b45fa8b0d17620c8c0f782330c3a1a2c17440f580ea437c07d40bb80ea288c05d8f99142902ee05b8a05149e258205bc07501f600c405b81d903be06fc37a90050446537c6b790390586194427980bb14462854527922a8177050c05d80f5037302a40dc89b081eb0cfc91587890bbe2c0a05dc0f7203a2f149898631024633fc07a860d017625420dfc0b700ea03ec0f08a23136235bc0df41e183be02dc03a80fb0062401473182c30ca207849af8b0e83c317ec0ec41df9f3201d20ecc0750386076205bc075038602dc0ecca571f3207565868b531a162f820e4ca2d204104ce1ff84011a0a0ea41ca40c18036089c51692dd05b902de03a8f9904e628f403a80fb0dea02dc35180310e9220243f394d50ae2146c060848d026601d4018880910761f9c7cc85970392166c99580d083934c3c2bc8a1d160504ce8518a5a8183192434186791fee0b3c8ab40b780ea)) (q (ReplayFast.packedGroup 6 0x7c43f387c50fb2007c1d18235020e00dc1b1820081d3086c024408d83e207bc1898171009202341344037806e03a202ec03700b9075601b81d482d300dc0b4411d806e0472049c037012501f601b807c813300dc04c4035806e00d214fc0371ac1008601b8020809300dc0244291806e0eb20d9c03703650a0e01b8372811b00dc04640c7806e031a13fc03709ed09f601b92aa84f700dc9354279806e3a3213bc0372a0109be01b91c484d700dc861425f806e464a122c037208908fe01b926e847700dc9d24239806e4daa116c0372699089601b8bcc843300dc5854217806e2e9210ac03715f1084e01b8aa6841700dc5d74201806e2f0a0ffc037167507ee01b8a4283ef00dc50541f1806e29920f7c03716c507ae01b8bde83c300dc58e41df806e25920ecc03717e5073e01b8ae2839700dc58041c3806e2aca0dbc037151106ae01b8ad0834300dc53c4191806e28aa0a7c037157903e601b8a5481bb00dc50d40d9806e2932064c037124902d63eb8ed51f7e3dba036c5f90049018e2588030806f1b0c031803700da479403f406d81ba01b406c8063006e1b0c40f863d110239a43b180b506222e3c8ce916d0582032407c92530b76014c24e83c081bb01b41e38062805700ac1298c5c80c701b40a78e2900c617fc44692f7043a00dc2d6863f01b21a8492b81c1032203dc1ad81a1035623fc06e863b15ed037607b8063006e0374176863b0f161e345d087c5103a23720d0c1a114e906ae51381ff166d06864468a09150e2abc191925a829f17fc302806314be15745f489f50af20aaa08cd12f0061018e0d58063029e01b401b8cd50c0a2e140d0811915e9053e031860500da421c01b86c3003a053c884881b0fb23d7c07b8403082e00c49518ec283570a9c01b4063806e4fe47b1865b042206ac06c928f00c60bda0d5c65b20d5033e0678024830b44c40184105859e04120bbcfd51f920a5a009c56b279a004a0b7c64f103e0a9c133821302c6216c21984110cba12642454151882241f20a3c545006102ee651803080ff01fc05d40638c7e3d1455d841904d6018c04a414583ae2eec9ba412f86ee16ac9db82291406415c9cd8bca81d303a45af4117a1c20c6489a40e981d2051453040e9809203a401881f117da003e280800e81d32fb42bc814706462c64190815124d2298418e8311062600240b8812f023e012408b813d253a2f6c163801d01d22b2a097d21b0eae1fbc097415196be05160a2814797da15e47e9884310821e4c3f589f903f214047b5414586420c4c0b8912f006227e40fc8b8117d903a60c08a6101d22c646858bec81d306045de826725564a0c5308189061e061c0b88c0504c609844aa80091d5a05146cc8565039603a45468bed0406031c1b785791832305421492f0828b0c74a69882902f220ec3fe811f22f20b740638227223d04b60e1800880bb43ec327829318a6002400e8d9905860c5c0b88311064204b402e8b5f14c22f6c18e8561066e06dc776412d96c62f7c8e283370f161f640068edf00610176327829318a6002418882b3103e30ac24b82c3052a0874190831700ba1fec096879314560e2419e412d8c6243ec327829318a6002400e8d9906220acc40f8c2b092e0c5c0b8829502ee1fc476a87d70ffa1df406386bf025a09fc22d8ef508060624018855711fa14d2096c7f10fae1fdc2a78567102a00c418e806b9dbe02a202ec64f20a60d6c22f871d08ae159c95289cd0cf101360a581cf135e01445a5804d0e7240e4279805d02a21bd40a3861b144201ac5a7814516621b740c280310aca02a46d08123025a05ba0c2c6f50a5210142bb857125e20164381818482a30514598806b169e051c324814b0dea485c018840500a22d2c84880a9135e0d8c2869334828f017453b801f00d7052c028822300d505160a5814514421bd47aa800d028e02a20a2d321029501760a581d902a205145a5814b0d6a017402c8185009a398c41d865103561bb202ec14500b906ae006930e82a307845408649028a2d2c598863703561a8c0a588130f8e01ac35d92352072077c27982eb135e054405441e1966205145a5814b039e088c35d9235169e0bac054821f167d077e1b1835f0152437c01241d99f322b620e7c14500d506ae0d5855b166106ae323854f22ce052a0a3c031043626ba0a2c051029501360a28a810c921f140268b510dea1aec81c818521be13cc05489af02a20d8c5988fa1028e00c46b38a2082a3144c11a8a2128be00c20a5cb51009b01344d741478b7e181c03582010049051610f85fb028e0162026c6051696013436188db01b201b401b8ad9061a18fc53d81fb028a01620a3cfa30fe6181c302802516a21aec7cc90df044602a45a786310b4a34cc59890051cc619440a88610809b288446d86a10d86051c05485070d524424362881b103220740188ed5035638a45408a77009a36fc598863502962d3a0d5ca210d86051c2839109103602a43e285130d521b140188b4b06c600345984147828e036600480d8828f181401b81911695028e00e800881031a8c80b401d9ade00340e7813506f2051c24f856b279a06ac2718d6d0d3a12d40408013003a029c00f88cb2222162c4ad401da79a247495688cb04da0072040c56b06f2051c24f80a313a202040de41cf801a16040d581cf2186) (q (ReplayFast.packedGroup 6 0x220c4c063020a137a0c3c16700d22c520c0c3b906d105fe1dc8236804b0f14012417587ba00920b7c3cd004905b61e4802482cf18040124165879e00920b1c3bf0049055e1ce802482a314a42b840318a9200c20a4c54b0061051620b80308287061c0184133883600c2094c4130061048e0c48030822f060401841078ad200c2082c5650061030627a80c081eb126c08340f1903e0e8a070c47701c102d627a80b481df014404540cf8c92078a01ace730069030636c81928007156400140b58ab23812055c4f516f902962aa8ea48143084c3c581ff05223f9204fc1230091026e0b48e68801b08e4006822c810f0014870404b895a045c05a82791051011e0fb81f5036d00e63528b15158e2d6c5dc831b064622ca019c04305b9008e84d86f500461274095402381fa1bd436a8ebf1de63dfc34d84e1207201444b380c11e05008641a8024802f3f247cf909b08ad004681080ce800b01741ed80050022003400e819500120524615831703160c34011401180ba00441ed8037000a00cc190827d0042207c0aa81950012088407780171a9e0afa00bc6a3011a005c14185fb018e204435f8f3d1c8200c42c0826b008d008602e801107b600dc04680050c92207c734808705be055c18b821d06b600c4135817120a614cc3f88fed041500460028f63018e192401c881f065a0044819875d059e2db48c88163057a1c7c2dc8629257a10641358e708023001402e809b00720c5c195832d103e02845ce8cab051a012c008818907a2468c10781d1194d004602e8005013600e440f80a1014a0b440628b9d00962c846558317065a3d8c063803304ca09ac00881b5251a008434c880b1d6205b4372900304ea059c14181b9025100e6002805d013646748b68039014a454c1e5809f083902969718b9c813f3d8c36091f08073001432480388137192400e885b013605bc1e580f5002600e60f18b8e802706bc04480a5088a00bc00981130071026e32482cf21c5017602e80f7000a0c8440f8195062e08741148171006e027c0ab80310136050c0468ad5006209ac10581750449026e00281950442207c1138317013e05f40178229006e30ac01986490656002475692d5020a32e41d4809b069a0fe204dc8110135027e0028195044e0c5c02e80330c92021c04f8f15251a0b64405804901563cb4290838c815701247d3829301e2310204fc195045200dc1108227103e3cf488f809a810f314c1cc405d800a1924006881f032a30ac18b8229010e3c540c58ed105b2202c02e8293013e02ac0998cb9061904ce8ce8009244a466c7a440ab800a192402e8293013e30ac0068087103e1c7c3148da50cf901760068c2b062e0654043818b0c920a346c2815100b9021e8e883a518a5011e2028e14802f07fc96681fa800b099c0238cbb05ae001442e82dd1faa00cc00b400584ce011c65d82dd05ae3f5416782630572021c0028e69183e0cb465c82f307523ed43df40478156011c0128267061e0ae4019864900120cbc8ce81e50ed205940188145000a0a1c09941658d061b942a492c90a8d051604685290aee108475c81ff042a33e40fd40ab808e0c3c15c803320aa00340188009065e07942bb81d480ab02a496680d8808f01546fe8037008e026e2fd80c6808f00cc187805501360ae404380ab008d026e324809b094604ce93681ba815703543308196808f0c84133808d00aa37f401b830f010e096c0198cb91cd20a1c62d81bb008e20fa02ac267011a0c3c15c808704b60c843248133015600dc0a284a31672126c65c868900aa031c0b2865118b620fa0b2ce85145e09ac0ea40558d6201520a2c67d04b6194429b85730d061b940a285490a8e0d5c85041458aee00c2055c6492766393c8a884c91e76463c0554133826608a46644133801a00c424e808d006e19f432885770a6d041e330867881e71df40634033a74e00cc10181d70c9203cc1979341034e078a079d19f03ae19241958009040e480425180f3028a0a4c16a830f24da4eba04bc1011d5a022c10240338066080a038c23d026500ce08381d702fe081c90080f3206602343248071031a467c8b6800905b2025c0ab83b9235600c42c3842104d63a5c74d8cc51a8a101c202803302c905fe0eb9460820f075c7e240bf82fe00c2046c08d020e0f6c04681ab0402007401281ef001a00c411f855103d607c40fa81d90d6612b427e80be83d706ac1008107029202320f0cdeb006106ae0ec80370c6e1a8c0d581f104de158c0efc8090fce06c664f8048835702342b681070362156c0f78025001213f424881e1064635aa083c01f03e2041c0f5808c820f041c00f81f10356080410d8872820f007c0f881ef0356077c100856303ea041c012821b811a07bc01a8037058e0f7a0efc08d003a007c0ef81f083d700740efc1eb03de33e4006823e820f07bc18d808d18b212443518867006e0c8c0b481e0811b041c018808d03be003411d41eb801207820efc1eb011a18bc0f781df03e207d410d822922a248449d98177262e080c6bb421b811a041c018800d04f907ae046810700620034816827c811b07ac352821b04de09ec370875703de07c496683210119086e0ef81ab020e00c40f586a503de03dc89783211e99077e083803103be055a083c1eb03de077c2948553047e012410d82771a02) (ReplayFast.packedGroup 6 0x1760238005047609142d6925706b602843e2805c808f011c01b8639000a01ae0e18049829e01fc02481f6808f18bc035808d0c6a01ec03e8009205a06840e1814f036e011c104407d86f63c740e0407b81de15bc28f82a3093a25147e49180809304f4024406f828a16b40ac85cf02fa117403f936080d7130c28e927d00d62274261860b00121a2480680c71c6201bc733823300fa068410c811d039e2d9444f406f8986002444e85ad0c5e1b740ab814f0296086404c89610ca215dc0a2862480d716b4317914080bb085c07b846f249a082a01dc203050637fa017c16f004a3302002c05d010e00ec02a80050626050c091817106220984131825b006e023418a8649014e0034035807b023e0b7410e82871976089c017806f012e0c743a2850b04fd025e054804d026e07fa03dc0370b4a18c4351800d032e05e402685070d6615e4254813d123e131443287c3125e255c3e786fb03d207cc32a865709e20b8c086807a80d7023401b80a7000a0c4c31886a300d60122037c1591bba04a422d406b81f215e485a80d9032200340fc8ee503b61484101868d24460cc408f8c611f7a37d202ac03b00c6017401b8087011a18c400283150d46029c00683110626098c0b8812300aa047c024828300d61b843ab819d037e03e2035c0a7050601240aa802f001a026c035831d0af20634280859901ba1f9c3f288271f463b54079406b814e026c1418049023e18c40c88c9f0a021f9c3f487e51f461cec76a816b22f204fc06390e9039d0156002831104c600ec189812302aa0414031808709c60b746b18cbb013a4d8ca79403b8076029405180968077029400280970622096c053800d00ba00dc043808d0c6204bc0b880c10e8a195c351882f0fd61b843ab88290fae109c138806b00de0364064819700aa3f340fa83270076325c783406f814a001404b831104b6029c006805d006e021c0468631025e05c406087450d4601bc37582831f950306004801d0182064407480a881830c7406c857702f50296002831104b6017401b8087011a1694053800d014a06bc18e80c103f50296002831104b604bc0b8805d006e021c04680a5006e1a8c31880a7001a20a43eb897f0415025e0978171010e0234002805d006e0c4412d8097022a02940d581fe814b18c405241ab800a0c4412d80370c62029476d8214822b025c002831104b604bc0b8805d006e021c04685a5014e04540d581af801a07fc060c1cd100a1f7c569809a812f04bc0b8805d006e021c0468631014e025c08a81ab032206bc05480c1013506be00e809b102e0a0c29841ab801a0c8c56a809a822b037418e81ce812f017401b86a3025e05c4053800d010e023431880050622096c2d2913b022a1a3c256852b012d065e06c81790151004e133864326ba438461580c322860b047d390330c521054009409b809a0c7407c405d903e026c8a8805d205a0c4c00481131e21026e114809a830707dc28481b682fb05640a2845482c305147af402980523cc41088c2b2901051e4888048822b15dc58f4097812e0862044c0890291038e359875b268a4f2a03fc0a7003e01fc08a80a7003e3d8c1368b851ebe207c60f925f06a2038a099d1b70ada045c03181492222442c0998cae81e30a2c8d040a7814e045c09740a7825e05f40b880a70aa203c40ff8577028e08540b0821702f74fb43ec87e71a0201220b0c2bf0011051e1918ad5041503c60788087011903c60788037000a16940a387dd10063b4c0e64147880a446a097c005062500c608b8107006103ae0899480819f25e496689b4814f37dc053856f0dea0014067881f21c20dc462b870b062638ec0bd8ddc81cf039c707816f18ed039e012817518e901a603480eb0d76039c7bf409d820a051a04bd367009901a6075881f00d20fbc1c0836f07c6126c251812f012e0274110802f000a060a04ec6491e760b7414b84db20e9025e075806907c6025c40f816105420274269858d05b90276075809700d20fbc1c083e3025e3cec00e8ef3032e40a42f7867312de30a4653809d03660b54273866b0bc232d20cbc0eb00d20f8c40f809702c20a847344161870247847e840e39ebe3d8c31e88b501c6481a097c81f0e7a43b40b082a10b1901a604b8069006d025e0759421070a41cc3b493f91de6207c04b81ab025e17bc339819683570e141c580eb103e083c4998dd4832f022c1419114822b061c06340eb81d6031c08a837f030f17ec01b411582ce031a075c0eb0dea4e840c383ef022a065c0d58d0b031a05842fd8978835715e40b085fb034f080c17089b501a2140409f8d9f1ab6386a0cbc115032b17ec02c411581d61bd49d0818700a204544f289b31a1625dc0b0c135054904560c383ef1d8203ac37a93a1093a0fc402882e1091a0d6c0c9804d00b22ea419181f9022a0414335861b14fa04d47ff8ab7040605845284193827e0b84280818d16b608cc34482a91b6106362808579064608aa0c3c0eb0dea01440b3806900b215e45ad8d0b12c2297c6b98ac681d73e6437a93a100a203ac2c28187031606341f78ec1032a064c8048202832b17ec4d041938a0207e470885d50bb2387414e8dee831b17ec56e418b8bf62c12075c48d0316014458a8059030e127457b86370ab62b7c35189a30a02020441c8a7501d621520c5cf830a36)))) (q (q (ReplayFast.packedGroup 6 0x14c200408580f216441b04083a36a53ca028c003050201446524079811a080c9009147022e15dc1b0404585ba022c0318f05204a01146f6824f1be5011600182dd207e030c022902501160c440008079010602143658f9f010e02c2041d03f018a4094782808b006a47ac279859129e6380c7368e8100ca373203cc08903f20214035c50d0151018e01a916d213a022c000806300d60b540a6903f011a30fc03c81e503ba0d842bb8579208e319c1288dd880f3018c00082d5006a022c8b6903f029a30fc084909d011a07148f583a7065e0a6404783610af215ec041807901ca32c2047c035033102366f68c77049a37ca035c035011645b419082dd1d7e01ac518873303ca450a045c0350d11022600180010d963e7c81f9025008a42ec06190dd010f0a2434140859cd609441278ce5204a39fa03fc24b04ae095464d8fd5066501f671e824b1cd501ee71b8fd504aa39ea035c00105aa3e4c035806f998e095c71b406b806a45b41654065806a0b9419a899480c700d48b6868923d636bc03182dd017240fc6da824d18bd018e00082d51d7e368c1248c5e8017035406280d708f6002a02fc0030a36002202ec133003d01562218002809f000c0008303000901262b68063022e07840a483170902451c078401d806a0074001804d0a3639cc00080492072012c2fd81931365012e0268579034d01260018e7315ba146c81c85fb15bd00760248003040615740fa831d0a360014739801d0dea437c81c869b09be186c08f80af0dd218bc206899906fa1a8c60d850116090126001851b19f215cc2bb80bb031205c408f80fe805f02a401780351a16000c2bc80f701520c744cd8501193e4a743f282c3058e3b545368fe10c921bd49bf402f81ee00bc01b8bc6806b3e64001402f800600bc7cc86f5015207d4351831d15f6118c85685770c6e2e6c0ac861a805f02a40fa831d15524ce4452400b9e1e011a000c0031f32000c91a80510dea0004017916d065e0b5c16c8b8f0172013ca5280ad01b500060178035048600040058048805f000c00480d3005e0b5c16c88f90246013c08b81390a363b02024c2310496093c0328e35204a39d201ad235000500be2bb80d301ae30dc0058e89294600041598e7901860b5c81f824d198900862bc80588017000c190831306220b5c16c80090226084401a851b001606b401094d51e9d0086004881f191a3a8c05b40098006259c16c91df0006002402589670d76037c02480210d12017c653802f020602e2025c0490096054c16c404b80060b543b8404982a60b5a010c153004100ee2de93ab0bba0a1433c4029834a080a010c00305ae0b6402780090d12207c01086bb076a031439080b9194d008684787a9075e4e6c06a8b831c71004e17e903f2229001600186e50256000c37386e5000a1a0c366869b1e523cb401040058006001402886e50daa23d40a9849b0946004c7898c5d0052451408583108053000c37286cd0d7a1aec3738a6b1461004e00186e50daa054c47a856d000a014408283fd0702136c16e8029045d0016001856d0dca1b3435e86bb0d361b54373800509b6054c16e825d0042126c0099351105a3a12010c0030dca1b3435d86e70cf20ffc2438d04800b13747c684e123d2001401080032072008c3dc81050dce04b40a982d5033e437c7d883fd0d3219cc8318625040635dc05989b701a100de0288002800b13740028020806b3b04001402180061b9436a4005800a0b5427040058006137437286e709c21b3435d800502ee1002002d1df0041000e002807f000600d40b4830d10e600ea006c08501110016024800d000a0912006c00500fe00dc3518279001a20243f3804b029e06c40fb404b809600dc351827900d5012e002807f006e01240ff82790322003431b804d0d46077a024c003009215dc547807f003a00240ea4049800600742b5806300aa0024734868918ba04449a486c1194a0c445c7919d1d5500ee292803a808f018c04e400781a63d9a001c005010e011c07b800703861a94404878b0006068403f818280070b8403f81f7029e170c001400780f6021c0038049011a03dc023804b0d4a366402e81cb001201fc0e0405d819a0c8c049825e80972024414883b0ffa23fc8bc821d043e031c9fc8036809303dc003807b010e01240e1804b0d0a1a2c6cc889d09860024141900d0396031c19188ea8097011c0a3404981ee01ec04380470d4a20a43eb80491ebe100c93d81448093012406380f7008e01ec04386a510121e2c0038187113a0172003c07b010e191c02381b701521a94025803701ee20bc41487df0ffa01f435b80c70d62001c04685ad134a01ba003d18b1eee001a03ec6a5010e20bc3e5835b06f647b4926814a809702a4352807b010e011c03f807d001a064402685a30b4a170c2bc8003018e02340258160810f01fc13c407d81521a94023807f001a064402686b30952170c2bc800310123b8c2838fc30fa20b8c278407b80fe09e4023807b038602a406c829f058e01ac0fa84cb0b061d84613407b80fe011c03d81ff036e06440478191001a09e4352882f0eaa0a0c04f81a280f709e4352804900d70034404878b00bb0a0c7f24047800a011c31d806a808f011c10b805d00fe03a40fd405d808e001411d82450b5a228402e810701164edc12980bf0419) (q (ReplayFast.packedGroup 6 0x40fc8069032a0c8c031809918fa31c43318012807b00dc00c804f007a07e401a8001264a2c1402dc787019a4a5c55b8843013a1e4c2848a50807b00dc02786a5003201dc0fc8081006a00040ca8063013231f4331866100b60c740098c7106620c8c6368a6f14260b3c01e4013806a45b419781dd0116004c66b8d7680b700d4036805b161218dc96f406d806a1d1412d8b8e80b700245848bad26be0b0c042404f8032011e01b801b806a006a00cc03700ee006402e80470099006601b807700320154024803b0bf60102024c0370bf6279200cc03700ee002c00c8059008f00ec021c0350001006601b8077006a000400c803b13c9006604c8077006e00d40008071007626744f483230d6a18c441f92cd04b625cc00c8316807700243598579016a02ac7f0835b091a20f41fd87d309fd002e01b807700160104025804301321acc2bc804700da169401a800100761bb45be87ff019a20ec2468403009e1f6402d809d1fbe012200dc00109650016002801a808b0014022402f800a00ba014c0050051019603280f480f700140e44077800a03da039c0650dd101c6002917680df00147d7406d800a402a035c0650d0501a60028afa80bf0014554405d800a02a2011c0050045015e0028a44809f00144c3404b800a2772024c0051395011e00289de808700144eb4041800a276a01dc005133500e60028afe80670014536402da3e2015a00cc171022e3b7c2bb87df10821bca008c0051462090400c802d072a0042015c03522da056a012c00500d5007e1138032803b00140548aff031a2f1a006c117020e06ea005c043000b019400280830011001600e80050016003400f851101fa3bcc42c84a4801b0014006802500560342012c005003a0ed40058039004a383c0b681631c2e3e7c70540258072059401289171c1100ae036803714cd0076002800b018a01da002c00b003e01bc00284dd003a0314039401d801601bc002801f09be3f5403291c3003a3a0c864882c801b007c2b6800d00de3db2006c00b0ada0102005c0090016007c032806f000a01f426e91c309be01ec1b7800d1a0a032c06a919d005603ac037806500fa01ec8ce8312801b01bc002801f00d21372005c01f00ca0414006800b0176011c09181432666002403783fd07020dbc1ff80e110ee53e4756400b807600e4a7984850016122402480e71b4203440ab80551d6605d466f404980de497201dc0652122012402e403984060194804401f80ca1a6c02f807c803b01bc002806507e2466403e4001801e0154010803b0c8e192400e89f500722f5c02f800100b1007601d86e70042003c02a86a30012016400f805f01121a6c26f8135003a012c0c68978803f015402c86490c7a18bc038804f22da28a4a89801f228a0344009407180aa0c8c00f89b50152289c44685c2809f015402c86490c7a18bc00f808d01a2080c6cd80ce8037192432381c9003631740388675048d00ee3288055004200ec032867b012a0abc629403b8076019407b80090dd2023c043867b0cf2016462982cf091a126c65d8c4705ba047c0278321068243ba027c313007a05440a1403b80ca013c37440218ca200ea007c0550ca2003c01d8b14801f015432886a30012021c01d8af70c6e2b7c02c89a30042156c28081f90efe23940078185143100ee004808b00ca01fc04980970bde48242db85b50cfa00ec6294055806a015432880a680ab194c02a80370bf62c5a053c63d00ca19e433d81030145015600480550ca600dc05385fb16b9029e03282e10ca218f433c867b0946028e047810b18a5015605186530ca20bb43c68781252a1a2c19187891daa17ec0b3808726f600dc5f5928700aa153c7a640a38bf600dc329865100ca028c564863d0cf619e404a8103228a0abc18840a380ca00dc17086530ca2192433d82cf017201943248679091a0b8419186e90a9e24b44fb834117d500060c98000811b0aa4000406380c63f140eb92010406040401e4063800201fc0319267011a1c0414d8035014502967e48f9328c2074c0de40a3811601fc1019267011a00040318079003e2e3c37485b30c3217b2046c203006a4d040d4808c814315dc4c0409f8d661e1a04ec1070119026e189811902e22e02011c02f1495000e01180028133088c00140979dfe000a049c1c70005023e1398002811b53540014089a1be000a043ce6300050216802800281071c0c001407fa072000a03ec6cd000501ee35e800280f31aec001406f8a36000a032c6f50005018e365800280a7000c81c8d0480a30b540004045805e2842021c02f12e100ae46581308053018c0158043008a000c00082d501160c4c518802900fa1ccc365811b29e501160008fd505aa022c03f8333049e388a021c063006a01148f5808b062600a40288ebf1fb63f5402180c521a2045c2bb8c371b9a39b470c8e8102be0192028c0510116000416a8c8880a3022c00082d500fd011600082d500c601bc00082d500f500ae00180630012207c18882dd008a020c03c82811976014437a802b0c7a088c029877480f3000c01a91eb05ba0c4c045800116fe1b240428d0d00f1021618882110626022c01a8927010a0134191899c810b022c40f80090af2038c1b0812329e63bd40cd40838012018c18882dd008a13cc04383130116020c042408780a2) (ReplayFast.packedGroup 5 0x1401b89a0800b00dc001800b001e12cc58240038002003400a818d002201640028649000601ac00f8f2c802b00dc005804d002212cc02a8b5a801b00dc4d9803700121ad40058077064600342e9807f09e6026443089e513ee15e4472937b01f63b1443280ed03da20ec41e81410f8a3e8c3e9924d09de00fc09d834308ca1e7c7db879900c2009c0c085a90cae10ba006c03700020c8c35a800b001a015494b80cd11ea00a47e489e5046620f44c6828f09ea15e46858865016a1f4c277811f002a00ac698400d806e27d2005c037006a002c00e8040801700642e9807f001600d402e800d005e01140c68056801b00dc01a8019004201fc279807700ba174c005808103f20034034805f0d6a1e1c04e400d806e00d4010805d0ba601fc00581f909e61acc3c3800c801713cc005805c803300642fd804a803300640ca400d80023f2408380a50019006602e81f9006a01dc3598501003606344728055008a0c843c38118800f019c000c007006a009403b807f09e6008c00c8031000202040fc803900660114034809f0139000600480310032001c01a802500ee018c0008047010207e401c88c114de1924032808b1aee30b490e4039803200c40fc802300020c8c94b88430f26096419e403180320174023804c8033001c03f84f300310096003807f09e60064008c037006a007401a8023006e4c9403f84f3008e013458281f900b5001e003801100b2011c00d4023806e010a00dc50100ee017401181f911ca0c8404d4011800e016402584f50031001e01b800700aa17ec02089e500ee13d401d4007806e00d400385fb0316011c01c400780aa000403b800700ba009401d804c800f08cc02a9297064620f442182590f021e4c173815d0679001601b823300aa4a5c19180cd107a17ec3c08ab7027e0b9a000c009006e0004279807f006a001400d80850022362c0038926803700d48b6909d233a0004279807f14520014a7991150b2232d2002c037001200d400084f300fe363c002916d233a0acc0a68f650146014c16e849d00f6048403780310aee1cd2002c005000f00dc01a800109e601fc00380bd0bf6004a003c5010a1a00941918068800b0004279807f006a363c64a80050a02143402c823300d1001600084f300fe00d46c7800518e2499c21582030e02028404e4005806e002400084f300fe001401a8d8f192a092c642807300a231142c885951996331c29c8007151e4bb4632809d031e07f2009c035136a0c8c4d14001806e0064000805d00360132000c037003200f40fc8077006a000400e808100261acc0c68787008a02740194013806e006401e8035003a))) (q (ReplayFast.packedGroup 3 0x347e480770016011c02c8035002201340fc80050046000c040809915e22eb454e86b5252e18c43c3883b21e2027451d400d8002000c005800f009a008c00680b51f920d8c00889aa801f000401a800300463f240068099001e26744f486b50646033441f898904b6192496a829480230004004807f07e6026403c88f50c8e251400b8065005a0562007c00111ea00a401180050006002c03b86b30af212a47f080b51d5220ec41e884106ca1f143e987eb123e043c27793f3024d00360008fc9000a000c005807700b2004c03a88e510ca274c0f380d1023e2472002c00b09e6143427a807f00920162001c0350006) (q (ReplayFast.packedGroup 1 0x1c00480050006002c03b800d008e016402688f51f92018c03f808103f200a41f983ed001e0d8c249848f02e64c0c7048d21024a02440bf400f8002) (ReplayFast.packedGroup 0 0x217ec00140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35483 : (runProg 6 (evenMask 217) (s35483,get4 s35483 0) p35483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h48 h52 h63 h64 h76 h84 h90 h93 h94 h96 h107 h112 h116 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35483 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z4925,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1870 u116 116),Z5853,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z7450 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5238 u96 96) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z7724,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4515,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1388 u89 89),Z5471,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u48 Z2249 48),Z6894,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333⟩,⟨⟨(R u93 Z635 93),(R (R Z4771 u76 76) u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1753,(R Z5675 u107 107),Z1753,Z1753⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7124,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z895 90),(R (R Z4982 u96 96) u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1921,Z6689,Z1921,Z1921⟩,⟨Z2761,(R Z7491 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z290,Z4212,Z290,Z290⟩,⟨(R u7 Z1139 7),Z5262,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2072 120),Z6817,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7788,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z441,Z4574,Z441,Z441⟩,⟨Z1553,(R Z5588 u96 96),Z1553,Z1553⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6938,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3386⟩,⟨⟨Z677,(R Z4807 u76 76),Z677,Z677⟩,⟨Z1788,Z5712,Z1788,Z1788⟩,⟨Z2507,Z7199,Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5007,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,Z6737,Z1955,Z1955⟩,⟨(R u126 Z2806 126),Z7563,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4336 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5287,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,(R Z6843 u28 28),Z2157,Z2157⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z509,Z4635,Z509,Z509⟩,⟨Z1659,(R Z5611 u96 96),Z1659,Z1659⟩,⟨Z2336,Z6986,Z2336,Z2336⟩,Z3441⟩,⟨⟨Z705,(R Z4841 u76 76),Z705,Z705⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨(R u52 Z2576 52),(R Z7254 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4025 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1051 93),Z5045,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,Z6760,Z1977,Z1977⟩,⟨(R u120 Z2857 120),Z7602,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4447 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5439 u96 96),Z1341,Z1341⟩,⟨(R Z2186 u122 122),Z6869,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z555,Z4714,Z555,Z555⟩,⟨Z1726,(R Z5645 u96 96),Z1726,Z1726⟩,⟨(R u62 Z2367 62),Z7048,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3503⟩,⟨⟨(R u71 Z748 71),(R Z4866 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1840,(R Z5790 u107 107),Z1840,Z1840⟩,⟨Z2655,Z7400,Z2655,Z2655⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4932,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1893,Z5969,Z1893,Z1893⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7461,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4098,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R Z5245 u96 96),Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z6801,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),(R Z7738 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4532,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u89 89),(R Z5477 u107 107),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u48 Z2253 48),Z6898,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3352⟩,⟨⟨(R u93 Z644 93),(R (R Z4775 u76 76) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1757,Z5682,Z1757,Z1757⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7153,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z908 90),(R Z4987 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1925,Z6718,Z1925,Z1925⟩,⟨(R Z2769 u125 125),Z7500,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z294,Z4232,Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5268 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6830,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7804,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z462,(R Z4590 u107 107),Z462,Z462⟩,⟨(R Z1574 u29 29),(R Z5593 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2295,Z6945,Z2295,Z2295⟩,Z3413⟩,⟨⟨Z682,(R (R Z4826 u76 76) u96 96),Z682,Z682⟩,⟨Z1792,(R Z5719 u107 107),Z1792,Z1792⟩,⟨(R u57 Z2525 57),(R Z7217 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3975 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),Z5015,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1961,Z6742,Z1961,Z1961⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7581,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4364,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1199 20),Z5299,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2162,Z6852,Z2162,Z2162⟩,Z3107⟩,⟨⟨Z519,Z4644,Z519,Z519⟩,⟨(R u65 Z1689 65),(R (R Z5617 u96 96) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u125 125),Z7012,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R Z4847 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1826 52),(R Z5756 u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7273,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4043 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1060 93),Z5210,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),Z6779,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u127 127),Z7615,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4461 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R Z5445 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,Z6878,Z2196,Z2196⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z564,(R Z4736 u76 76),Z564,Z564⟩,⟨Z1735,Z5657,Z1735,Z1735⟩,⟨(R u126 Z2384 126),Z7069,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3527⟩,⟨⟨(R u48 Z762 48),(R (R Z4872 u76 76) u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1849,(R Z5802 u107 107),Z1849,Z1849⟩,⟨Z2659,(R Z7413 u28 28),Z2659,Z2659⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4956,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,Z6233,Z1900,Z1900⟩,⟨(R Z2741 u61 61),Z7470,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z268,Z4107,Z268,Z268⟩,⟨(R Z1124 u94 94),Z5250,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2041 48),Z6807,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2941 57),(R Z7749 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4546,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5484,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2257,Z6917,Z2257,Z2257⟩,Z3359⟩,⟨⟨Z654,(R Z4780 u76 76),Z654,Z654⟩,⟨Z1761,Z5694,Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z7167,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨Z917,(R Z4993 u107 107),Z917,Z917⟩,⟨Z1937,Z6724,Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z7518,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,Z4247,Z298,Z298⟩,⟨(R u71 Z1161 71),Z5273,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6834,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7824,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4604 u107 107),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1608,(R (R Z5599 u96 96) u107 107),Z1608,Z1608⟩,⟨(R Z2318 u61 61),Z6962,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3425⟩,⟨⟨Z689,(R (R Z4830 u76 76) u96 96),Z689,Z689⟩,⟨Z1814,Z5726,Z1814,Z1814⟩,⟨(R u121 Z2542 121),Z7223,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3998 u76 76) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5023 u107 107),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1966,Z6749,Z1966,Z1966⟩,⟨Z2825,(R Z7588 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4427 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5308,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2169,Z6858,Z2169,Z2169⟩,(R Z3120 u122 122)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4686,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R (R Z5623 u96 96) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7024,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3454⟩,⟨⟨(R u7 Z723 7),(R Z4853 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z5763,Z1831,Z1831⟩,⟨(R (R Z2612 u116 116) u122 122),Z7294,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3718⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4063,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6784,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2913 120),Z7631,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4478 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z5455 u107 107),Z1373,Z1373⟩,⟨Z2212,Z6886,Z2212,Z2212⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z599,(R Z4741 u76 76),Z599,Z599⟩,⟨Z1741,(R Z5663 u107 107),Z1741,Z1741⟩,⟨(R Z2396 u112 112),Z7077,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3533⟩,⟨⟨(R u48 Z771 48),(R Z4879 u76 76),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1857,(R Z5809 u107 107),Z1857,Z1857⟩,⟨(R Z2663 u116 116),Z7420,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4961,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z6329,Z1911,Z1911⟩,⟨Z2749,Z7480,Z2749,Z2749⟩⟩,⟨⟨Z286,Z4206,Z286,Z286⟩,⟨Z1129,Z5256,Z1129,Z1129⟩,⟨(R u120 Z2059 120),Z6811,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2955 121),(R Z7759 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4559,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5497,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u48 Z2261 48),Z6928,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3380⟩,⟨⟨Z663,(R Z4802 u76 76),Z663,Z663⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7192 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5002,Z958,Z958⟩,⟨Z1950,Z6731,Z1950,Z1950⟩,⟨(R u62 Z2790 62),Z7535,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4322,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5280 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z6839 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7834,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4615 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5604 u96 96),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2325,Z6973,Z2325,Z2325⟩,Z3433⟩,⟨⟨(R Z701 u94 94),(R (R Z4836 u76 76) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨(R u121 Z2550 121),Z7245,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5031,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1973,(R Z6754 u28 28),Z1973,Z1973⟩,⟨(R Z2848 u56 56),(R Z7592 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4435 u96 96) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5434 u96 96) u107 107),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2177,Z6864,Z2177,Z2177⟩,(R u62 Z3190 62)⟩,⟨⟨Z548,Z4701,Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z5630 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7038,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3469⟩,⟨⟨(R u71 Z740 71),(R Z4860 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u52 Z1835 52),Z5775,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2623 52),Z7327,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3735⟩⟩,⟨⟨⟨Z194,Z4075,Z194,Z194⟩,⟨Z1098,Z5220,Z1098,Z1098⟩,⟨(R u71 Z2010 71),Z6789,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7694 u28 28),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4495,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1377,Z5462,Z1377,Z1377⟩,⟨Z2245,Z6890,Z2245,Z2245⟩,Z3319⟩,⟨⟨Z626,(R Z4746 u76 76),Z626,Z626⟩,⟨Z1749,Z5668,Z1749,Z1749⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7097 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3550⟩,⟨⟨(R u48 Z777 48),(R Z4892 u76 76),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1866,Z5826,Z1866,Z1866⟩,⟨(R u52 Z2669 52),(R Z7445 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z4926,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨(R u52 Z2680 52),Z7456,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5239 u96 96),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6796 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R Z2930 u116 116) 120),Z7727,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4519 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1389 u89 89),(R Z5473 u107 107),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2250,Z6895,Z2250,Z2250⟩,Z3337⟩,⟨⟨(R u93 Z637 93),(R Z4772 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1754,(R Z5676 u107 107),Z1754,Z1754⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7130 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R Z4983 u96 96),Z897,Z897⟩,⟨Z1922,Z6713,Z1922,Z1922⟩,⟨Z2764,Z7496,Z2764,Z2764⟩⟩,⟨⟨Z291,(R Z4219 u107 107),Z291,Z291⟩,⟨(R u7 Z1141 7),Z5263,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2075 120),(R Z6819 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7791,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z453,Z4575,Z453,Z453⟩,⟨(R u63 Z1560 63),(R (R Z5589 u96 96) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6940,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3388⟩,⟨⟨Z678,(R Z4808 u76 76),Z678,Z678⟩,⟨Z1789,Z5713,Z1789,Z1789⟩,⟨(R u57 Z2509 57),Z7210,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z5010,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,(R Z6738 u28 28),Z1956,Z1956⟩,⟨(R u126 Z2807 126),(R Z7568 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4339,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨Z2159,(R Z6844 u28 28),Z2159,Z2159⟩,Z3071⟩,⟨⟨Z514,Z4641,Z514,Z514⟩,⟨(R u1 Z1663 1),(R Z5612 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,(R Z6997 u28 28),Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u7 Z707 7),(R Z4843 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z5748,Z1823,Z1823⟩,⟨Z2585,Z7261,Z2585,Z2585⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),Z5049,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),Z6761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2858 120),Z7605,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4450 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1353,(R Z5441 u96 96),Z1353,Z1353⟩,⟨(R Z2187 u122 122),Z6870,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨Z557,Z4715,Z557,Z557⟩,⟨Z1729,(R Z5648 u96 96),Z1729,Z1729⟩,⟨(R u62 Z2368 62),Z7049,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩,⟨⟨(R u71 Z749 71),(R (R Z4868 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1845,(R Z5791 u107 107),Z1845,Z1845⟩,⟨Z2656,Z7407,Z2656,Z2656⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z6041,Z1894,Z1894⟩,⟨Z2719,Z7463,Z2719,Z2719⟩⟩,⟨⟨Z247,Z4099,Z247,Z247⟩,⟨Z1112,Z5247,Z1112,Z1112⟩,⟨Z2024,Z6802,Z2024,Z2024⟩,⟨(R u57 Z2937 57),(R Z7741 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4535,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R Z5479 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2254 48),Z6900,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3353⟩,⟨⟨Z647,(R Z4776 u76 76),Z647,Z647⟩,⟨Z1758,Z5683,Z1758,Z1758⟩,⟨(R (R Z2453 u107 107) u127 127),Z7154,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z4989 u96 96),Z909,Z909⟩,⟨Z1928,Z6720,Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R Z7512 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z295,Z4235,Z295,Z295⟩,⟨(R u7 Z1148 7),Z5269,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6831,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z7808,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4598 u107 107),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u93 Z1590 93),(R Z5594 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2306,Z6955,Z2306,Z2306⟩,Z3415⟩,⟨⟨Z683,(R (R Z4827 u76 76) u96 96),Z683,Z683⟩,⟨Z1794,(R Z5720 u107 107),Z1794,Z1794⟩,⟨(R u121 Z2535 121),Z7220,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z5016,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1962,Z6743,Z1962,Z1962⟩,⟨(R u126 Z2815 126),Z7583,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4422 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),Z5301,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2163,Z6853,Z2163,Z2163⟩,Z3116⟩,⟨⟨Z531,Z4674,Z531,Z531⟩,⟨(R u65 Z1692 65),(R (R Z5619 u96 96) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u125 125),Z7019,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z719 7),(R Z4849 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,(R Z5757 u107 107),Z1827,Z1827⟩,⟨(R (R Z2608 u116 116) u122 122),Z7275,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨Z163,(R Z4044 u76 76),Z163,Z163⟩,⟨(R u93 Z1064 93),Z5211,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1990 7),Z6780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2907 120),Z7623,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4462 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5448,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,Z6880,Z2198,Z2198⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z569 u28 28),(R (R Z4738 u76 76) u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1738,Z5658,Z1738,Z1738⟩,⟨(R u126 Z2391 126),Z7071,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨(R u48 Z765 48),(R (R Z4874 u76 76) u107 107),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1851,(R Z5803 u107 107),Z1851,Z1851⟩,⟨(R Z2660 u116 116),Z7416,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4957 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6305,Z1902,Z1902⟩,⟨(R Z2743 u61 61),Z7471,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z269,Z4114,Z269,Z269⟩,⟨(R Z1126 u94 94),Z5252,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2045 48),(R Z6808 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2945 57),(R Z7750 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4547,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5486,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2258,Z6920,Z2258,Z2258⟩,Z3372⟩,⟨⟨Z655,(R Z4782 u76 76),Z655,Z655⟩,⟨Z1762,Z5696,Z1762,Z1762⟩,⟨(R u48 Z2463 48),Z7175,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z926 20),Z4996,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1946,Z6725,Z1946,Z1946⟩,⟨(R u62 Z2780 62),Z7521,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4248,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6835,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7826,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z484,(R Z4606 u107 107),Z484,Z484⟩,⟨Z1609,(R Z5600 u96 96),Z1609,Z1609⟩,⟨(R Z2319 u61 61),Z6964,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3427⟩,⟨⟨Z691,(R (R Z4832 u76 76) u96 96),Z691,Z691⟩,⟨(R Z1815 u107 107),Z5727,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2544 121),Z7224,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3999 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z982 20),(R Z5024 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1969,Z6750,Z1969,Z1969⟩,⟨(R u63 Z2836 63),(R Z7589 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4430 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),(R Z5431 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,Z6859,Z2171,Z2171⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4687,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),(R Z5626 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2354 62),Z7026,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3455⟩,⟨⟨(R u71 Z733 71),(R Z4854 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1832 52),Z5764,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2613,Z7301,Z2613,Z2613⟩,Z3719⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4070 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6785,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2914 120),Z7663,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4482,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,Z5456,Z1374,Z1374⟩,⟨Z2242,Z6887,Z2242,Z2242⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z620 u29 29),(R (R Z4742 u76 76) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1743,Z5664,Z1743,Z1743⟩,⟨Z2401,Z7078,Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u48 Z773 48),(R Z4881 u76 76),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1859,(R Z5812 u107 107),Z1859,Z1859⟩,⟨(R Z2664 u116 116),Z7439,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u89 89),Z4964,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1914,Z6333,Z1914,Z1914⟩,⟨Z2755,Z7483,Z2755,Z2755⟩⟩,⟨⟨Z287,Z4207,Z287,Z287⟩,⟨(R u7 Z1132 7),Z5258,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2062 120),Z6813,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2956 121),(R Z7760 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),Z5501,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2282,Z6934,Z2282,Z2282⟩,Z3382⟩,⟨⟨Z664,(R Z4803 u76 76),Z664,Z664⟩,⟨Z1770,(R Z5708 u107 107),Z1770,Z1770⟩,⟨(R (R u48 Z2478 48) u64 64),Z7193,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R Z5003 u107 107),Z961,Z961⟩,⟨Z1951,Z6732,Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z7553,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4330,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5281 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),(R Z6840 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),Z7837,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4627,Z493,Z493⟩,⟨(R Z1630 u64 64),(R Z5606 u96 96),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2328,Z6976,Z2328,Z2328⟩,Z3434⟩,⟨⟨(R Z702 u94 94),(R Z4838 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1819,Z5739,Z1819,Z1819⟩,⟨(R u121 Z2551 121),(R Z7248 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5032,Z1023,Z1023⟩,⟨Z1974,Z6756,Z1974,Z1974⟩,⟨(R u120 Z2852 120),(R Z7593 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z334,(R (R Z4436 u96 96) u107 107),Z334,Z334⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5435 u96 96),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2180,Z6865,Z2180,Z2180⟩,(R u62 Z3191 62)⟩,⟨⟨Z550,Z4702,Z550,Z550⟩,⟨Z1712,(R Z5638 u96 96),Z1712,Z1712⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7042,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3471⟩,⟨⟨(R u71 Z742 71),(R Z4862 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨Z2632,(R Z7356 u28 28),Z2632,Z2632⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4079,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,(R Z5235 u96 96),Z1100,Z1100⟩,⟨(R u71 Z2012 71),Z6790,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7700,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4498,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,(R Z5464 u107 107),Z1384,Z1384⟩,⟨Z2246,(R Z6891 u28 28),Z2246,Z2246⟩,Z3321⟩,⟨⟨(R u93 Z628 93),(R Z4747 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1750,Z5670,Z1750,Z1750⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7101,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3551⟩,⟨⟨(R u48 Z778 48),(R Z4896 u76 76),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1867 u116 116),Z5828,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z7446 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z4929,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1879,Z5858,Z1879,Z1879⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7457,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4090,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R Z5241 u96 96),Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z6797,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2933 57),Z7729,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z386,Z4523,Z386,Z386⟩,⟨(R Z1390 u89 89),(R Z5475 u107 107),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2251,Z6896,Z2251,Z2251⟩,Z3341⟩,⟨⟨Z638,(R Z4773 u76 76),Z638,Z638⟩,⟨Z1755,(R Z5678 u107 107),Z1755,Z1755⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7134 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z899 90),(R Z4985 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1923,Z6714,Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z7497,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z292,Z4222,Z292,Z292⟩,⟨(R u7 Z1143 7),Z5264,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u112 112),Z6822,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7798,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z455,Z4581,Z455,Z455⟩,⟨(R u63 Z1562 63),(R Z5590 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6942,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3390⟩,⟨⟨Z679,(R Z4809 u76 76),Z679,Z679⟩,⟨Z1790,Z5715,Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z7211,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3923 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5012 u107 107),Z969,Z969⟩,⟨Z1957,Z6739,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7578 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4347,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),Z5290,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2160,(R Z6845 u28 28),Z2160,Z2160⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z515,Z4642,Z515,Z515⟩,⟨(R u1 Z1666 1),(R Z5613 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),(R Z6998 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3445⟩,⟨⟨(R u7 Z710 7),(R Z4844 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1824 52),(R Z5753 u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2596,Z7268,Z2596,Z2596⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4031 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,Z5052,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z6770,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z7613,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z339 7),(R Z4451 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨(R Z2188 u122 122),Z6874,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨Z559,Z4716,Z559,Z559⟩,⟨Z1732,Z5653,Z1732,Z1732⟩,⟨(R u126 Z2380 126),Z7050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨(R u71 Z751 71),(R (R Z4870 u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1846,(R Z5792 u107 107),Z1846,Z1846⟩,⟨Z2657,Z7408,Z2657,Z2657⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4953 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z6057,Z1897,Z1897⟩,⟨Z2735,Z7464,Z2735,Z2735⟩⟩,⟨⟨Z265,Z4102,Z265,Z265⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨Z2030,Z6803,Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z7743 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4539,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5482,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u48 Z2255 48),Z6902,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3355⟩,⟨⟨Z652,(R Z4778 u76 76),Z652,Z652⟩,⟨Z1759,Z5685,Z1759,Z1759⟩,⟨(R u48 Z2458 48),Z7158,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z910 90),Z4991,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,(R Z6721 u28 28),Z1931,Z1931⟩,⟨(R Z2771 u125 125),Z7513,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z296,Z4240,Z296,Z296⟩,⟨(R u7 Z1149 7),Z5271,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z7812,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R Z4602 u107 107),Z473,Z473⟩,⟨(R u93 Z1591 93),(R Z5596 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2310,Z6960,Z2310,Z2310⟩,Z3422⟩,⟨⟨Z685,(R (R Z4828 u76 76) u96 96),Z685,Z685⟩,⟨Z1797,(R Z5721 u107 107),Z1797,Z1797⟩,⟨(R u121 Z2538 121),Z7221,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z976 20),Z5019,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1963,Z6744,Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z7584,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4423 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),Z5303,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2164,Z6856,Z2164,Z2164⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R Z540 u76 76),Z4675,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5620 u96 96) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),Z7022,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3451⟩,⟨⟨(R u7 Z720 7),(R (R Z4850 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1828 52),(R Z5759 u107 107),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7284,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3715⟩⟩,⟨⟨⟨Z180,Z4055,Z180,Z180⟩,⟨(R u93 Z1067 93),Z5212,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1992 7),Z6782,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2908 120),Z7624,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4463 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),Z5449,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2207,Z6884,Z2207,Z2207⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z571 u28 28),(R Z4739 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1739,Z5659,Z1739,Z1739⟩,⟨(R u126 Z2393 126),(R Z7072 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨(R u48 Z768 48),(R Z4877 u76 76),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1853,(R Z5805 u107 107),Z1853,Z1853⟩,⟨(R Z2661 u116 116),Z7418,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z6317,Z1903,Z1903⟩,⟨(R Z2744 u61 61),Z7476,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z270,Z4115,Z270,Z270⟩,⟨(R Z1127 u94 94),Z5253,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u56 56),Z6809,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2947 57),(R Z7753 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4554 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5494,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u48 Z2259 48),(R Z6922 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3373⟩,⟨⟨Z657,(R (R Z4800 u76 76) u96 96),Z657,Z657⟩,⟨Z1763,Z5698,Z1763,Z1763⟩,⟨(R u48 Z2472 48),Z7189,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,Z4997,Z928,Z928⟩,⟨Z1948,Z6726,Z1948,Z1948⟩,⟨(R u62 Z2781 62),(R Z7522 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4318 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z5277 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6836,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7827,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4607 u107 107),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1614,(R Z5602 u96 96),Z1614,Z1614⟩,⟨(R Z2320 u61 61),Z6968,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3428⟩,⟨⟨Z696,(R (R Z4833 u76 76) u96 96),Z696,Z696⟩,⟨(R Z1816 u107 107),Z5728,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2547 121),Z7243,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3674⟩⟩,⟨⟨⟨Z88,(R Z4002 u76 76),Z88,Z88⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5027 u107 107),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1971,Z6751,Z1971,Z1971⟩,⟨(R u63 Z2839 63),(R Z7590 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4431 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1328 90),(R Z5432 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2173,Z6862,Z2173,Z2173⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R Z545 u107 107),Z4688,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1701 65),(R Z5627 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2356 62),Z7031,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3456⟩,⟨⟨(R u71 Z736 71),(R Z4857 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1833,Z5766,Z1833,Z1833⟩,⟨(R u52 Z2619 52),Z7303,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4071 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,Z5217,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6786,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2920 120),(R Z7688 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4490,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5458,Z1375,Z1375⟩,⟨(R u48 Z2243 48),Z6888,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z621,(R Z4743 u76 76),Z621,Z621⟩,⟨Z1744,Z5666,Z1744,Z1744⟩,⟨(R u48 Z2402 48),Z7079,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3545⟩,⟨⟨(R u48 Z774 48),(R Z4889 u76 76),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1862,Z5823,Z1862,Z1862⟩,⟨Z2665,Z7440,Z2665,Z2665⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z4979 u96 96),Z864,Z864⟩,⟨Z1919,(R Z6409 u28 28),Z1919,Z1919⟩,⟨Z2757,Z7485,Z2757,Z2757⟩⟩,⟨⟨Z288,Z4208,Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5259 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2068 120),Z6814,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2961 121),(R Z7763 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z436 u89 89),Z4570,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u62 Z1516 62),Z5504,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6936 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3384⟩,⟨⟨Z675,(R (R Z4804 u76 76) u107 107),Z675,Z675⟩,⟨Z1773,Z5709,Z1773,Z1773⟩,⟨(R (R u48 Z2479 48) u64 64),Z7197,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z5004,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1952,Z6733,Z1952,Z1952⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7557,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4334 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5283 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z6841 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z7843,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z500,Z4631,Z500,Z500⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5608 u96 96) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2330,Z6979,Z2330,Z2330⟩,Z3437⟩,⟨⟨(R Z703 u94 94),(R Z4839 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨Z2556,(R Z7250 u28 28),Z2556,Z2556⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),Z5034,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1975,Z6757,Z1975,Z1975⟩,⟨(R u120 Z2854 120),(R Z7594 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4438 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5437 u96 96),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z6866,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨Z551,Z4703,Z551,Z551⟩,⟨Z1723,(R Z5639 u96 96),Z1723,Z1723⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7043 u28 28),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3500⟩,⟨⟨(R u71 Z745 71),(R Z4863 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1837 52),Z5781,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2651,Z7392,Z2651,Z2651⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,(R Z5236 u96 96),Z1101,Z1101⟩,⟨(R u71 Z2013 71),Z6792,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z7714,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4506,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1385,Z5465,Z1385,Z1385⟩,⟨(R u48 Z2247 48),Z6892,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3326⟩,⟨⟨(R u93 Z631 93),(R Z4749 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1751,(R Z5672 u107 107),Z1751,Z1751⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7103,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3572⟩,⟨⟨Z779,(R Z4899 u76 76),Z779,Z779⟩,⟨(R Z1868 u116 116),Z5830,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2674 52),(R Z7448 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z4931,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1885,Z5864,Z1885,Z1885⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7458,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4091,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5242 u96 96),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),(R Z7734 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z387,Z4531,Z387,Z387⟩,⟨(R Z1391 u89 89),(R Z5476 u107 107),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2252,Z6897,Z2252,Z2252⟩,Z3351⟩,⟨⟨(R u93 Z641 93),(R Z4774 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1756,Z5681,Z1756,Z1756⟩,⟨(R (R Z2451 u112 112) u127 127),Z7148,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z907 90),(R Z4986 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨(R Z2767 u125 125),Z7498,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z293,Z4231,Z293,Z293⟩,⟨(R u7 Z1145 7),Z5266,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z6829 u28 28),Z2083,Z2083⟩,⟨Z3018,Z7799,Z3018,Z3018⟩⟩,⟨⟨(R Z461 u26 26),Z4582,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u63 Z1563 63),(R Z5592 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6943,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3412⟩,⟨⟨Z680,(R Z4811 u76 76),Z680,Z680⟩,⟨Z1791,(R Z5717 u107 107),Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z7212,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z971 20),Z5013,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1960,Z6741,Z1960,Z1960⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7579,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),Z5298,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2161,Z6851,Z2161,Z2161⟩,Z3104⟩,⟨⟨Z518,Z4643,Z518,Z518⟩,⟨(R u1 Z1672 1),(R Z5615 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),Z7003,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z713 7),(R Z4845 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z5755 u107 107),Z1825,Z1825⟩,⟨Z2605,Z7269,Z2605,Z2605⟩,Z3710⟩⟩,⟨⟨⟨Z141,(R Z4042 u76 76),Z141,Z141⟩,⟨(R u93 Z1058 93),(R Z5209 u96 96),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),Z6774,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z7614,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R Z4455 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),Z5444,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2194,Z6875,Z2194,Z2194⟩,(R u126 Z3207 126)⟩,⟨⟨Z561,(R Z4734 u76 76),Z561,Z561⟩,⟨Z1734,Z5655,Z1734,Z1734⟩,⟨(R u126 Z2382 126),Z7064,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨Z758,(R (R Z4871 u76 76) u107 107),Z758,Z758⟩,⟨Z1848,(R Z5794 u107 107),Z1848,Z1848⟩,⟨Z2658,Z7412,Z2658,Z2658⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4954,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z6089,Z1899,Z1899⟩,⟨(R Z2740 u61 61),Z7469,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z267,Z4103,Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z5249 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2032 48),Z6805,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2940 57),(R Z7744 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4540,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1487 93),Z5483,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2256,Z6911,Z2256,Z2256⟩,Z3357⟩,⟨⟨Z653,(R Z4779 u76 76),Z653,Z653⟩,⟨Z1760,Z5693,Z1760,Z1760⟩,⟨(R u48 Z2459 48),Z7163,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),Z4992,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1936,Z6723,Z1936,Z1936⟩,⟨Z2772,Z7517,Z2772,Z2772⟩⟩,⟨⟨Z297,Z4246,Z297,Z297⟩,⟨(R u71 Z1158 71),Z5272,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z6833,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),Z7823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4603 u107 107),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5598 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2316 u61 61),(R Z6961 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3424⟩,⟨⟨Z687,(R (R (R Z4829 u76 76) u96 96) u107 107),Z687,Z687⟩,⟨(R Z1813 u107 107),(R Z5723 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2541 121),Z7222,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3991 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5021 u107 107),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1965,Z6745,Z1965,Z1965⟩,⟨(R u126 Z2818 126),Z7585,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4426 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),Z5305,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2166,Z6857,Z2166,Z2166⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4679,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1695 65),(R (R Z5621 u96 96) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,Z7023,Z2348,Z2348⟩,Z3452⟩,⟨⟨(R u7 Z722 7),(R Z4851 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1830 52),Z5762,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2611 u122 122),Z7287,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4062,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1072,(R Z5213 u107 107),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z6783 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2912 120),Z7627,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4474,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5452,Z1372,Z1372⟩,⟨Z2210,Z6885,Z2210,Z2210⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z572 u28 28),(R Z4740 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1740,Z5661,Z1740,Z1740⟩,⟨(R u126 Z2394 126),Z7075,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨Z770,(R Z4878 u76 76),Z770,Z770⟩,⟨Z1855,(R Z5807 u107 107),Z1855,Z1855⟩,⟨(R Z2662 u116 116),Z7419,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z6325,Z1905,Z1905⟩,⟨(R Z2745 u61 61),Z7479,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z285,(R Z4203 u96 96),Z285,Z285⟩,⟨(R Z1128 u94 94),Z5254,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2057,Z6810,Z2057,Z2057⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7756 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4558,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5495,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2260 48),Z6926,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3375⟩,⟨⟨Z658,(R Z4801 u76 76),Z658,Z658⟩,⟨Z1764,Z5700,Z1764,Z1764⟩,⟨(R (R u48 Z2475 48) u64 64),Z7191,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5000,Z943,Z943⟩,⟨Z1949,Z6727,Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z7534,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4319 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),(R Z5279 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4614 u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5603 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2321 u61 61),(R Z6972 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3430⟩,⟨⟨(R Z699 u94 94),(R (R Z4834 u76 76) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1817 u107 107),Z5730,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2548 121),Z7244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4004 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5030,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1972,Z6753,Z1972,Z1972⟩,⟨(R u63 Z2840 63),(R Z7591 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4434 u96 96) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5433 u96 96),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2175,Z6863,Z2175,Z2175⟩,(R u62 Z3188 62)⟩,⟨⟨Z547,Z4695,Z547,Z547⟩,⟨(R u65 Z1703 65),(R Z5628 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2358 62),Z7035,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3458⟩,⟨⟨(R u71 Z739 71),(R (R Z4859 u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 Z1834 52),Z5774,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2620 52),(R Z7322 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4074,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1097,Z5218,Z1097,Z1097⟩,⟨(R u71 Z2007 71),Z6788,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2924 120),(R Z7693 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4494,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,Z5459,Z1376,Z1376⟩,⟨Z2244,Z6889,Z2244,Z2244⟩,Z3317⟩,⟨⟨(R Z625 u29 29),(R Z4745 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1746,Z5667,Z1746,Z1746⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7096,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3547⟩,⟨⟨(R u48 Z776 48),(R Z4890 u76 76),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R Z1865 u116 116),Z5824,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2668 52),(R Z7444 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z877 20),(R Z4981 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1920,Z6661,Z1920,Z1920⟩,⟨Z2758,Z7490,Z2758,Z2758⟩⟩,⟨⟨Z289,Z4210,Z289,Z289⟩,⟨(R u7 Z1137 7),Z5260,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,Z6815,Z2069,Z2069⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7787,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,Z4571,Z440,Z440⟩,⟨(R u62 Z1520 62),(R Z5587 u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6937,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3385⟩,⟨⟨Z676,(R Z4805 u76 76),Z676,Z676⟩,⟨Z1787,Z5711,Z1787,Z1787⟩,⟨(R (R u48 Z2480 48) u64 64),Z7198,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z5006,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z6735,Z1954,Z1954⟩,⟨(R u126 Z2803 126),Z7561,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4335 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z6842 u28 28),Z2151,Z2151⟩,(R u121 Z3059 121)⟩,⟨⟨Z503,Z4634,Z503,Z503⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5609 u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2334,Z6981,Z2334,Z2334⟩,Z3439⟩,⟨⟨(R Z704 u94 94),(R (R Z4840 u76 76) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u52 Z1821 52),Z5743,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2560,(R Z7253 u28 28),Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u29 29),Z5042,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1976,Z6759,Z1976,Z1976⟩,⟨(R u120 Z2855 120),(R Z7596 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4439 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5438 u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),Z6868,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨Z553,Z4704,Z553,Z553⟩,⟨Z1724,(R Z5641 u96 96),Z1724,Z1724⟩,⟨(R u62 Z2365 62),Z7046,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3501⟩,⟨⟨(R u71 Z746 71),(R Z4864 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1838 52),Z5784,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2652,Z7398,Z2652,Z2652⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4083,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,(R Z5237 u96 96),Z1102,Z1102⟩,⟨(R u71 Z2016 71),Z6793,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2928 120),Z7723,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4514,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,Z5467,Z1387,Z1387⟩,⟨(R u48 Z2248 48),Z6893,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328⟩,⟨⟨Z632,(R Z4769 u76 76),Z632,Z632⟩,⟨Z1752,(R Z5674 u107 107),Z1752,Z1752⟩,⟨(R u63 Z2413 63),Z7112,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3574⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4922,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1869 u116 116),Z5833,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z7449 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35483 ok35483)
