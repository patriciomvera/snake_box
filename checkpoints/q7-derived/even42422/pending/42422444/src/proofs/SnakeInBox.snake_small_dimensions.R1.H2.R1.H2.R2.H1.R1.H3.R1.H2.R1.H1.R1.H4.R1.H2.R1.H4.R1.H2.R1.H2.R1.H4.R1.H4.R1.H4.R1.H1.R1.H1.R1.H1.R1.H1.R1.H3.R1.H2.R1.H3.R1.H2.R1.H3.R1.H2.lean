import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s27466 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223064116) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 125358553464872) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 9150620998433449492552) (lf 48933166964805) (lf 48933166964805)) (node (lf 1121531563521802424) (lf 7231916385199915925512) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731907717) (lf 1144024265575612488) (lf 9731907717) (lf 9731907717)) (node (lf 94569476931722) (lf 1026943871886327852) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 1103469879031496716) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 909804097522712588) (lf 3211559) (lf 3211559))) (node (node (lf 10403094675) (lf 1144008873822109740) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 900819985864540214) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859683) (lf 1103500666968145956) (lf 1859683) (lf 1859683)) (node (lf 3211615) (lf 882793494874718240) (lf 3211615) (lf 3211615))) (node (node (lf 10671579283) (lf 1035953269090599012) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 15033253946) (lf 1581121) (lf 1581121)) (node (lf 1941677) (lf 7231790284410349322248) (lf 1941677) (lf 1941677)) (node (lf 10470121530) (lf 7969786166841337839658) (lf 10470121530) (lf 10470121530)))) (node (node (node (lf 1597573) (lf 900819990092513334) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 126450951569448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 1035953272848695396) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204243140798) (lf 8191210127429340741640) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 95118293082253) (lf 136348770959446) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 123157516566580) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470487) (lf 1103473178103300116) (lf 52232641470487) (lf 52232641470487)) (node (lf 3522861) (lf 891794097059708948) (lf 3522861) (lf 3522861))) (node (node (lf 10537312389) (lf 100066027814966) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 8412616117599299239990) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603338648727339076) (lf 134701583761450) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539303) (lf 7969759141945038684196) (lf 3539303) (lf 3539303))) (node (node (lf 2214846491) (lf 94565113888808) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 116561118150720) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040960177) (lf 8191029983444245594120) (lf 16040960177) (lf 16040960177)) (node (lf 126454307315814) (lf 104465953521726) (lf 126454307315814) (lf 126454307315814)))) (node (node (node (lf 1409392645) (lf 125351036928011) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 819749695953223724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 182523896823820) (lf 1117018066946818148) (lf 182523896823820) (lf 182523896823820)) (node (lf 3326217) (lf 972852293282758664) (lf 3326217) (lf 3326217))) (node (node (lf 1695889) (lf 1117018059967332363) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 116561654906932) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 1103490770423824406) (lf 16711885013) (lf 16711885013)) (node (lf 3359035) (lf 7231916392896497319958) (lf 3359035) (lf 3359035))) (node (node (lf 10805764245) (lf 105563585953856) (lf 10805764245) (lf 10805764245)) (node (lf 136352328261814) (lf 1117015865104990262) (lf 136352328261814) (lf 136352328261814)) (node (lf 56631493189671) (lf 1103490773510832196) (lf 56631493189671) (lf 56631493189671)) (node (lf 3252619) (lf 6494019617145101828134) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 116560446799912) (lf 14966579355) (lf 14966579355)) (node (lf 6778593349) (lf 1144037463540351040) (lf 6778593349) (lf 6778593349)) (node (lf 1859795) (lf 720650714149552136) (lf 1859795) (lf 1859795)) (node (lf 14228185128) (lf 7969885257028256448574) (lf 14228185128) (lf 14228185128)))) (node (node (node (lf 7231862348606289805445) (lf 1035933476740448320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 864785693569187884) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 1103464381204840456) (lf 16040714439) (lf 16040714439)) (node (lf 3211543) (lf 7969732107153134878732) (lf 3211543) (lf 3211543))) (node (node (lf 11879456909) (lf 94568469332008) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 126450683002932) (lf 11879686289) (lf 11879686289)) (node (lf 1576312102153994270) (lf 1103473178908606496) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227975) (lf 6272631660065350516762) (lf 3227975) (lf 3227975))) (node (node (lf 12416458889) (lf 125358553923684) (lf 12416458889) (lf 12416458889)) (node (lf 69823350956091) (lf 1035937872303685690) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498665) (lf 134706147213416) (lf 57731273498665) (lf 57731273498665)) (node (lf 10470121479) (lf 7305766428382346068006) (lf 10470121479) (lf 10470121479))) (node (node (lf 15100813469) (lf 105558888153128) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 123158724788296) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798647) (lf 7305658325498614562824) (lf 7986798647) (lf 7986798647)) (lf 139647305891880)))) (node (node (node (node (lf 548871) (lf 9060401204) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 15033090088) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 9372062992111659581512) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007229) (lf 792708308187611144) (lf 2007229) (lf 2007229))) (node (node (lf 106507) (lf 15034122379) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8486529189186280128556) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 134702523580428) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326247) (lf 7231862348601457147924) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 14228357172) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1035927976698921014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778806307) (lf 1103475378334548006) (lf 6778806307) (lf 6778806307)) (node (lf 3342687) (lf 6272640672762163413028) (lf 3342687) (lf 3342687))) (node (node (lf 103914654638235) (lf 139648446742634) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926222913568) (lf 1117018059967332410) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076833871) (lf 666607518621007880) (lf 61030076833871) (lf 61030076833871)) (node (lf 109961632899144) (lf 972870984980430890) (lf 109961632899144) (lf 109961632899144)))) (node (node (node (lf 1597575) (lf 1026920777309929483) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 1144050653250650152) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270277) (lf 1144040763417411686) (lf 14564270277) (lf 14564270277)) (node (lf 3227907) (lf 7453367386077380771848) (lf 3227907) (lf 3227907))) (node (node (lf 774698310208405636) (lf 126458870415371) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 109955995090996) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 1103489670777962516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260721) (lf 8191048005539336503318) (lf 3260721) (lf 3260721))) (node (node (lf 954848892909928580) (lf 100066027978806) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 123159530881078) (lf 135802505322647) (lf 135802505322647)) (node (lf 1603338648727093284) (lf 134701986414640) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3441003) (lf 7305703376888051138596) (lf 3441003) (lf 3441003))) (node (node (lf 2080595991) (lf 105557411659816) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 116561118314560) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 6125012661583527231496) (lf 974947) (lf 974947)) (node (lf 136349911933048) (lf 972886383511928902) (lf 136349911933048) (lf 136349911933048)))) (node (node (node (lf 4630683653) (lf 7114014731) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 900814488306401324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 136354475212906) (lf 7449731147) (lf 7449731147)) (node (lf 3293453) (lf 6051207673089068548108) (lf 3293453) (lf 3293453))) (node (node (lf 1695879) (lf 126452897759334) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 1035937872303685684) (lf 7449600047) (lf 7449600047)) (node (lf 16711885001) (lf 134700241584150) (lf 16711885001) (lf 16711885001)) (node (lf 3522875) (lf 999900282413105174) (lf 3522875) (lf 3522875))) (node (node (lf 10805764233) (lf 105563586117696) (lf 10805764233) (lf 10805764233)) (node (lf 1414164371814629418) (lf 9371981917422762115126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 108203214755541699262988326) (lf 134703328591940) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 1144014369366392872) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 9371972915721065496640) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040053) (lf 828752500516749320) (lf 2040053) (lf 2040053)) (node (lf 15032713227) (lf 972881980096708670) (lf 15032713227) (lf 15032713227)))) (node (node (node (lf 319495) (lf 116561655423048) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 1008916279237083180) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1843407) (lf 1103473177297993736) (lf 1843407) (lf 1843407)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231))) (node (node (lf 1187977) (lf 14228357160) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 15033253940) (lf 3691421747) (lf 3691421747)) (node (lf 17114603743) (lf 1103489671583268896) (lf 17114603743) (lf 17114603743)) (node (lf 3457353) (lf 6494019610548032061466) (lf 3457353) (lf 3457353))) (node (node (lf 828750302433935496) (lf 139652205084798) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705591) (lf 14227783738) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738633) (lf 6124949611188743929864) (lf 66527500738633) (lf 66527500738633)) (node (lf 136348770959367) (lf 7305793449980110340134) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 12953329809) (lf 105560230330408) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 1117002666804428872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130743) (lf 747672311913824264) (lf 16712130743) (lf 16712130743)) (lf 123156846141484)))) (node (node (node (node (lf 286739) (lf 125353654517812) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 126458870415400) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 14227947606) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438225983) (lf 972878683709308936) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1155211) (lf 126458065109003) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 1035922479409578028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9002984002601856041108) (lf 1103492968776024076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162411) (lf 7969741118750436147220) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 126454307012660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 864791189785149494) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789603) (lf 1103492970520854566) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 7305658340891777351716) (lf 3424613) (lf 3424613))) (node (node (lf 88521223348365) (lf 94561892663336) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 1144050653250650170) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826438291535) (lf 6124994647185017716744) (lf 69826438291535) (lf 69826438291535)) (node (lf 14228357259) (lf 7969885249331675054128) (lf 14228357259) (lf 14228357259)))) (node (node (node (lf 1335443) (lf 1116992772475125814) (lf 1335443) (lf 1335443)) (node (lf 125355869642884) (lf 900814488306352172) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 126458870415446) (lf 1663051) (lf 1663051)) (node (lf 3449251) (lf 7453376393276635529224) (lf 3449251) (lf 3449251))) (node (node (lf 385041) (lf 136354475212811) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 125351036928052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 189121973370952) (lf 1103466581167652886) (lf 189121973370952) (lf 189121973370952)) (node (lf 3424565) (lf 6272631657866327261206) (lf 3424565) (lf 3424565))) (node (node (lf 10256777031044682629126) (lf 109961632350266) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 1144030865799495734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1099004218327990436) (lf 134703731900490) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244399) (lf 882806693040783396) (lf 3244399) (lf 3244399))) (node (node (lf 6375596055) (lf 125351036878888) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1026926274868330560) (lf 13624713411) (lf 13624713411)) (node (lf 1666396739890462770) (lf 7305604282303086018568) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3489988619) (lf 111063023288394) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 11074084997) (lf 139646432919563) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1035922479140782124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695947) (lf 1117018059967381604) (lf 1695947) (lf 1695947)) (node (lf 3260687) (lf 6051225687487578062860) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 1117019160754192486) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 14227783732) (lf 35737416605737) (lf 35737416605737)) (node (lf 14161633435) (lf 1103473178505953306) (lf 14161633435) (lf 14161633435)) (node (lf 3408193) (lf 882787997316579350) (lf 3408193) (lf 3408193))) (node (node (lf 14563860617) (lf 109961632464968) (lf 14563860617) (lf 14563860617)) (node (lf 12953559213) (lf 105558888153146) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720846534) (lf 134703462809670) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075))) (node (node (lf 10805829789) (lf 15032860712) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 9372062987713613070400) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523817079) (lf 7453223270889304653832) (lf 8523817079) (lf 8523817079)) (node (lf 126450682626055) (lf 999906876395864132) (lf 126450682626055) (lf 126450682626055)))) (node (node (node (lf 1368199) (lf 123158725189704) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 9371846803936382615596) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 1103489669972656136) (lf 1843345) (lf 1843345)) (node (lf 3277083) (lf 765688909446594572) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 10469851176) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 125351439925300) (lf 12282388643) (lf 12282388643)) (node (lf 17114587343) (lf 134700912672800) (lf 17114587343) (lf 17114587343)) (node (lf 3260747) (lf 7305649331493499338784) (lf 3260747) (lf 3260747))) (node (node (lf 972878685320429704) (lf 10469851222) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 140200686117047) (lf 14227947578) (lf 140200686117047) (lf 140200686117047)) (node (lf 13282128667113555558440) (lf 7231754255613330292744) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 94568469331979) (lf 891803992664358950) (lf 94568469331979) (lf 94568469331979))) (node (node (lf 8265006124671624773776) (lf 123158724673576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007083520195) (lf 123158724952136) (lf 127007083520195) (lf 127007083520195)) (node (lf 2039929) (lf 7010528434717234380808) (lf 2039929) (lf 2039929)) (lf 1026915279751708683)))) (node (node (node (node (lf 1106053) (lf 9329000500) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 1035953265466703912) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101532535098123534344) (lf 126458871316582) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 140204310388959) (lf 7231979435594699227144) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1155085) (lf 15033491542) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 9372062976718496792620) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106587159) (lf 1103512759985618956) (lf 48934106587159) (lf 48934106587159)) (node (lf 3375405) (lf 7305793440084505690132) (lf 3375405) (lf 3375405))) (node (node (lf 1243022085866012676) (lf 100066027585590) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107859607) (lf 864791191127326774) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 134702523826218) (lf 1876069) (lf 1876069)) (node (lf 3359079) (lf 828755800930730020) (lf 3359079) (lf 3359079))) (node (node (lf 846764701413228684) (lf 94563771711528) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288670369) (lf 8412616123096857378880) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114718439) (lf 7231799291609604079624) (lf 17114718439) (lf 17114718439)) (node (lf 125354795368459) (lf 882809992917844030) (lf 125354795368459) (lf 125354795368459)))) (node (node (node (lf 872488965) (lf 14227554315) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 1035922479140732972) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263322349706) (lf 1117019159478976598) (lf 113263322349706) (lf 113263322349706)) (node (lf 3211529) (lf 8781541966586139164680) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590002182) (lf 1035953265466703879) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 123158187737140) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930389) (lf 1103475377260806166) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408183) (lf 828753600967917590) (lf 3408183) (lf 3408183))) (node (node (lf 12282159251) (lf 136349911810106) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1144014369366655030) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616135) (lf 134706147819630) (lf 61029942616135) (lf 61029942616135)) (node (lf 3482023) (lf 7969885242734605287460) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 139646432870440) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1144019866924793920) (lf 14161600707) (lf 14161600707)) (node (lf 2007219) (lf 7305631303900850290696) (lf 2007219) (lf 2007219)) (node (lf 9328607272) (lf 130854232637544) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 13221601413) (lf 105562176667712) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 864785692227010604) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 9372063008604333998182) (lf 13893198023) (lf 13893198023)) (node (lf 3195157) (lf 828752500785184780) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 136348770959466) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 14227947572) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14094516378) (lf 1103489671180615706) (lf 14094516378) (lf 14094516378)) (node (lf 3178821) (lf 8191327228716233981974) (lf 3178821) (lf 3178821))) (node (node (lf 14563942549) (lf 1117002669220626504) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 116561654906938) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 1103512764146368586) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))) (node (node (lf 15100813471) (lf 136347495383080) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 1035944475950366792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523800679) (lf 6494001586253917896712) (lf 8523800679) (lf 8523800679)) (node (lf 136348502523944) (lf 999907975907491910) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 9740061023700435124228) (lf 1035937872303685643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 1117009267364134956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151123) (lf 1103503963624030216) (lf 5839151123) (lf 5839151123)) (node (lf 3277089) (lf 855785093665898508) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 116559776546860) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 1117019159478976564) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025179297) (lf 1103486373316771876) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178841) (lf 7305703374689027883040) (lf 3178841) (lf 3178841))) (node (node (lf 1270046982769172490) (lf 126458870857830) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 139650863194294) (lf 125351037157434) (lf 139650863194294) (lf 139650863194294)) (node (lf 1630363545429098538) (lf 630578721601978376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 100066028216374) (lf 828759099868315690) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 1026930673317609544) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 206716307161176) (lf 8191120055436793167880) (lf 206716307161176) (lf 206716307161176)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 155653) (lf 109955995041803) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 126458065109032) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 9371981927318366765128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1121531563521802424) (lf 7305703361494888349704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13490069641) (lf 14228185174) (lf 13490069641) (lf 13490069641)) (node (lf 11476942986) (lf 123156845903916) (lf 11476942986) (lf 11476942986)) (node (lf 1728707) (lf 1103472078054785036) (lf 1728707) (lf 1728707)) (node (lf 3227943) (lf 972854492306014220) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 10469457972) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 116560446832694) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 1103503965503078436) (lf 6913040483) (lf 6913040483)) (node (lf 3244383) (lf 7969885240535582031904) (lf 3244383) (lf 3244383))) (node (node (lf 711654513434574986) (lf 1117018062383415396) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 136354475212858) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 7305577260705321746440) (lf 15906676909) (lf 15906676909)) (node (lf 105563585773579) (lf 792726999885283370) (lf 105563585773579) (lf 105563585773579)))) (node (node (node (lf 1138823) (lf 116560446799883) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 1117019159478976552) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 1117018066141511780) (lf 14564270279) (lf 14564270279)) (node (lf 140203706269886) (lf 855758702970912776) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 95118293049477) (lf 139647037456470) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 1026920777309929524) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834326425623) (lf 1103475377126588436) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178801) (lf 972858890352525332) (lf 3178801) (lf 3178801))) (node (node (lf 14295474325) (lf 123157517402166) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 8486403093894271664182) (lf 100617327796375) (lf 100617327796375)) (node (lf 1603338648727339044) (lf 1103512761998884906) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342697) (lf 765702103586127908) (lf 3342697) (lf 3342697))) (node (node (lf 2214846487) (lf 1116987273641295912) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 123159530963008) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1958065) (lf 675614717875765256) (lf 1958065) (lf 1958065)) (node (lf 10469851143) (lf 891820490707484740) (lf 10469851143) (lf 10469851143)))) (node (node (node (lf 2483134469) (lf 125353654517818) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1008906383632285740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1144039664711090276) (lf 1695823) (lf 1695823)) (node (lf 3178765) (lf 8781623031379431981064) (lf 3178765) (lf 3178765))) (node (node (lf 1302667) (lf 1117018061242564708) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 109956934729780) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930377) (lf 1103492969447112726) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391803) (lf 891813891356016662) (lf 3391803) (lf 3391803))) (node (node (lf 10134659209) (lf 123158188490816) (lf 10134659209) (lf 10134659209)) (node (lf 34638576115755) (lf 1144037462869262390) (lf 34638576115755) (lf 34638576115755)) (node (lf 61029808136231) (lf 1103492972534120516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 828755801064947750) (lf 3375481) (lf 3375481))) (node (node (lf 12819095703) (lf 123157516566568) (lf 12819095703) (lf 12819095703)) (node (lf 11953940559313576148996) (lf 8486529200181396406336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859763) (lf 6125057697579801018376) (lf 1859763) (lf 1859763)) (node (lf 5771689991) (lf 8191246185913173721150) (lf 5771689991) (lf 5771689991)))) (node (node (node (lf 1105927) (lf 1116998268757737483) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 9150449846254446313516) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 1103466580228128776) (lf 16040845519) (lf 16040845519)) (node (lf 3227927) (lf 738667311682322444) (lf 3227927) (lf 3227927))) (node (node (lf 1187981) (lf 10469408808) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 7114244148) (lf 12953460881) (lf 12953460881)) (node (lf 12913288357382309134366) (lf 1103475377931894816) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260743) (lf 6493992588950267789338) (lf 3260743) (lf 3260743))) (node (node (lf 14563942537) (lf 126458065551462) (lf 14563942537) (lf 14563942537)) (node (lf 35738356211743) (lf 109958276907066) (lf 35738356211743) (lf 35738356211743)) (node (lf 66527500755017) (lf 5534653800828964536328) (lf 66527500755017) (lf 66527500755017)) (node (lf 14228185099) (lf 7453340380972290916390) (lf 14228185099) (lf 14228185099))) (node (node (lf 106113677893777) (lf 123158187737128) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 1026930672914841672) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575)) (lf 94561490010123)))) (node (node (node (node (lf 155659) (lf 15033491508) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 125351037157416) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 15034122326) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941693) (lf 882806691161735176) (lf 1941693) (lf 1941693))) (node (node (lf 221195) (lf 125358553751652) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1026915280154820652) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1103486371706159116) (lf 119311307415701) (lf 119311307415701)) (node (lf 3408169) (lf 738671709728833556) (lf 3408169) (lf 3408169))) (node (node (lf 14161207443) (lf 10469687348) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 100062672142390) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 134702523793446) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1144050655263965304) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 1144039658134208570) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076833839) (lf 5682272789415183171592) (lf 61030076833839) (lf 61030076833839)) (node (lf 14228357127) (lf 891813893100847152) (lf 14228357127) (lf 14228357127)))) (node (node (node (lf 1204363) (lf 1035927976698888203) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 819749693805723692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 136353669906538) (lf 13490495625) (lf 13490495625)) (node (lf 3260675) (lf 7969876220142187741192) (lf 3260675) (lf 3260675))) (node (node (lf 774704907479523466) (lf 15033491562) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 6936768500368374268044) (lf 14227554356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511405016791359471638) (lf 1103500665894404116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309873) (lf 7305631311597431685142) (lf 3309873) (lf 3309873))) (node (node (lf 1237015) (lf 1116992773615976502) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 1026937275487649846) (lf 135801968320663) (lf 135801968320663)) (node (lf 125909316706469) (lf 134702926594110) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 7969786163542802956324) (lf 3457387) (lf 3457387))) (node (node (lf 4228112411) (lf 109955995041832) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 1117009268706312256) (lf 5570601027) (lf 5570601027)) (node (lf 974899) (lf 6272586614173472079880) (lf 974899) (lf 974899)) (node (lf 136349911965816) (lf 999907981276201030) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 4630814725) (lf 9329000506) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 116559775744044) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1035953265735155812) (lf 6375989319) (lf 6375989319)) (node (lf 3162383) (lf 6272568601973985820684) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 126450951569419) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 109958276907060) (lf 1450033) (lf 1450033)) (node (lf 1117015867454554312) (lf 1103512760656707606) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211583) (lf 101165136936982) (lf 3211583) (lf 3211583))) (node (node (lf 12416458903) (lf 1116998271174115392) (lf 12416458903) (lf 12416458903)) (node (lf 1414164371814629402) (lf 1144014369366818870) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143526567) (lf 1103512763743715396) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473785) (lf 7969786164642314584102) (lf 3473785) (lf 3473785))) (node (node (lf 1297071879269629968) (lf 105557411708968) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125908377215173) (lf 1035933474525855808) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007269) (lf 7010501413119470108680) (lf 2007269) (lf 2007269)) (node (lf 125351036780551) (lf 7969885260326791331908) (lf 125351036780551) (lf 125351036780551)))) (node (node (node (lf 581639) (lf 116561655455816) (lf 581639) (lf 581639)) (node (lf 10920940892388331929636) (lf 8412616112101741101100) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1843401) (lf 1103475376321282056) (lf 1843401) (lf 1843401)) (node (lf 3162395) (lf 6494019602851450667020) (lf 3162395) (lf 3162395))) (node (node (lf 11879587985) (lf 15033663528) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 136354475212852) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 1103490771094913056) (lf 15101321375) (lf 15101321375)) (node (lf 3490121) (lf 8191210137324945391642) (lf 3490121) (lf 3490121))) (node (node (lf 972865490509791368) (lf 15033663574) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216672799) (lf 15034122298) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500738601) (lf 6272523563778688778248) (lf 66527500738601) (lf 66527500738601)) (node (lf 10470088744) (lf 7453376409769309945894) (lf 10470088744) (lf 10470088744))) (node (node (lf 15100813457) (lf 1144019866924613672) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 1144024264971305032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114783975) (lf 8781397851398063046664) (lf 17114783975) (lf 17114783975)) (lf 123156845395979)))) (node (node (node (node (lf 548883) (lf 126450682724363) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 15033253928) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 136353669906518) (lf 57730333745161) (lf 57730333745161)) (node (lf 1720444884563640414) (lf 999900281473581064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269899) (lf 14227947531) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 9150620983040286703660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1098995421161226388) (lf 1103500665357533196) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195179) (lf 7305703368091958116372) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 10469851188) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1008911881861595190) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007363) (lf 1103500667102363686) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 7969741127546529169444) (lf 3457381) (lf 3457381))) (node (node (lf 103914654638221) (lf 864785690750451752) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 954873085050814528) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438291503) (lf 6272568599774962565128) (lf 69826438291503) (lf 69826438291503)) (node (lf 10470088790) (lf 891809490222497840) (lf 10470088790) (lf 10470088790)))) (node (node (node (lf 1597587) (lf 1144014369366392843) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 116559775694892) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 139653010145366) (lf 7181295691) (lf 7181295691)) (node (lf 3547567) (lf 7969885227341442498568) (lf 3547567) (lf 3547567))) (node (node (lf 647185) (lf 136354475368568) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 900825483422728244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549304248486510664) (lf 1103469879702585366) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3473717) (lf 6493992586751244533782) (lf 3473717) (lf 3473717))) (node (node (lf 10256777044239291965446) (lf 14228357178) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 123157516828726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003074083391570215076) (lf 134704671424600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3285391) (lf 101166076461092) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 126450682724392) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1035933474257289280) (lf 14161584323) (lf 14161584323)) (node (lf 2023669) (lf 7453178234893030866952) (lf 2023669) (lf 2023669)) (node (lf 9328558120) (lf 999917876880851032) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 13221568645) (lf 900825487650652224) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375686) (lf 94565114003500) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695943) (lf 1144039658134257764) (lf 1695943) (lf 1695943)) (node (lf 3293455) (lf 6272586616372495335436) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 1144040757645852683) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 15034122292) (lf 35737416605713) (lf 35737416605713)) (node (lf 14899888330) (lf 1103475377529241626) (lf 14899888330) (lf 14899888330)) (node (lf 3440961) (lf 7969885235038023893014) (lf 3440961) (lf 3440961))) (node (node (lf 14564139159) (lf 123158725361736) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 123158187737146) (lf 12953559197) (lf 12953559197)) (node (lf 1108016365720846502) (lf 1103512763877933126) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847))) (node (node (lf 106113677910173) (lf 125351036928040) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276696404162) (lf 116561655021640) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121147495) (lf 7969732104954111623176) (lf 8121147495) (lf 8121147495)) (node (lf 126452897726504) (lf 8781560015069509140550) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1630343) (lf 1026930675263766600) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 116559775973420) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159128375440) (lf 1103490769484300296) (lf 123159128375440) (lf 123159128375440)) (node (lf 3178785) (lf 828759097855049740) (lf 3178785) (lf 3178785))) (node (node (lf 1543675923) (lf 136349911810088) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1117018059967332404) (lf 12282388627) (lf 12282388627)) (node (lf 17114587295) (lf 1103473179177041956) (lf 17114587295) (lf 17114587295)) (node (lf 3391821) (lf 738678306798600224) (lf 3391821) (lf 3391821))) (node (node (lf 972878685320413320) (lf 136349911810134) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 140200686117023) (lf 136353669906490) (lf 140200686117023) (lf 140200686117023)) (node (lf 61030076801067) (lf 7305541231908302716936) (lf 61030076801067) (lf 61030076801067)) (node (lf 94568470110252) (lf 8781559997477323096102) (lf 94568470110252) (lf 94568470110252))) (node (node (lf 1335331) (lf 1026930672914726952) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1117015866312949832) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528440295513) (lf 7305676339897124077576) (lf 66528440295513) (lf 66528440295513)) (lf 1026915282369413164)))) (node (node (node (node (lf 1138821) (lf 136347495333899) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 125351439925288) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532535098123517960) (lf 15034122346) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140203773386943) (lf 7305766411889671651336) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3020038157) (lf 125351037157387) (lf 3020038157) (lf 3020038157)) (node (lf 95119232770189) (lf 900819985864507444) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 1103466581033435156) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391789) (lf 882786897804951572) (lf 3391789) (lf 3391789))) (node (node (lf 10537312403) (lf 864791194482769974) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 954873084379725878) (lf 135802102669479) (lf 135802102669479)) (node (lf 57731139264549) (lf 1103489672254357546) (lf 57731139264549) (lf 57731139264549)) (node (lf 3408231) (lf 7010528450110397169700) (lf 3408231) (lf 3408231))) (node (node (lf 846763051944411276) (lf 123156845396008) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 8486403099391829803072) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911055) (lf 7305586267904576503816) (lf 16040911055) (lf 16040911055)) (node (lf 125354795688036) (lf 891817192172601406) (lf 125354795688036) (lf 125354795688036)))) (node (node (node (lf 1409359877) (lf 15033491514) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 94565113954348) (lf 56628540153895) (lf 56628540153895)) (node (lf 5033730061) (lf 1144040757645852758) (lf 5033730061) (lf 5033730061)) (node (lf 3227913) (lf 7969903241739952013320) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 1035953265466703883) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 1026926274868150324) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 134702523662358) (lf 15101272277) (lf 15101272277)) (node (lf 3424567) (lf 7010510428015306260502) (lf 3424567) (lf 3424567))) (node (node (lf 12282224791) (lf 139648446742586) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 1026943872557416502) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029942616103) (lf 1103489673596534846) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359091) (lf 891802893152731172) (lf 3359091) (lf 3359091))) (node (node (lf 14966595743) (lf 100059450884136) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1026943873228505152) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 7453205256490795139080) (lf 2023651) (lf 2023651)) (node (lf 105562444922920) (lf 7305793463174249873470) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 11074183301) (lf 123158188318784) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 1008911881190506540) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 1144050653250650218) (lf 14966972619) (lf 14966972619)) (node (lf 3227925) (lf 7010501415318493364236) (lf 3227925) (lf 3227925))) (node (node (lf 3288604689) (lf 139646433312779) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 136353669906484) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122059885199514) (lf 1103500666297057306) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195205) (lf 972859989864153110) (lf 3195205) (lf 3195205))) (node (node (lf 12416360585) (lf 1144024266984898632) (lf 12416360585) (lf 12416360585)) (node (lf 35738356244535) (lf 109956934729786) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 134704670769240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408255) (lf 101166210678822) (lf 3408255) (lf 3408255))) (node (node (lf 123708011454623) (lf 139646432919592) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 116561655185480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523800663) (lf 828753600028393480) (lf 8523800663) (lf 8523800663)) (node (lf 136347495235595) (lf 1071965570348154950) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 9740205138888510980100) (lf 1035937874786959432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1144030865128407084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1522263958621798418) (lf 134699302060040) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3195173) (lf 101164465848332) (lf 3195173) (lf 3195173))) (node (node (lf 5570224147) (lf 123156846313516) (lf 5570224147) (lf 5570224147)) (node (lf 1387137825643986964) (lf 136347495776308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321377) (lf 1103489671851704356) (lf 15101321377) (lf 15101321377)) (node (lf 3227993) (lf 891813892027105312) (lf 3227993) (lf 3227993))) (node (node (lf 10404224882845061103626) (lf 15033663594) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139650863194270) (lf 126450683002938) (lf 139650863194270) (lf 139650863194270)) (node (lf 1630361895557480490) (lf 5534689829625983565832) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 100066027552779) (lf 7010555475006696325162) (lf 100066027552779) (lf 100066027552779))) (node (node (lf 11208532131) (lf 1144024264971190312) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 9150611991234194735176) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 206716307046488) (lf 765686710423339016) (lf 206716307046488) (lf 206716307046488)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286725) (lf 14227505159) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 136353669906472) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1117002666804592712) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905573990584) (lf 7453277314084833198088) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 900799099506311300) (lf 14227783691) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 1117015864433901612) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1103473177566429196) (lf 1728659) (lf 1728659)) (node (lf 3260711) (lf 7305586274501646270484) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 105563585773620) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 123157516599350) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7181475939) (lf 134701181108260) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 891800694129475616) (lf 3277151) (lf 3277151))) (node (node (lf 88521223397525) (lf 1144039660147687524) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 139653010145338) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999)) (node (lf 105563586388032) (lf 891806191687614506) (lf 105563586388032) (lf 105563586388032)))) (node (node (node (lf 1204359) (lf 100064618528822) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 136347495776296) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 1144039663905783908) (lf 13490512009) (lf 13490512009)) (node (lf 3187075) (lf 8781505937789120135176) (lf 3187075) (lf 3187075))) (node (node (lf 6346382602072256233604) (lf 125359359058020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 100062672109620) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 134702523645972) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211569) (lf 999880488116797460) (lf 3211569) (lf 3211569))) (node (node (lf 14295408773) (lf 1026920781068402742) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 900819988146356278) (lf 105015642742935) (lf 105015642742935)) (node (lf 13134550210374361710628) (lf 134702523875376) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359083) (lf 828759099465662500) (lf 3359083) (lf 3359083))) (node (node (lf 4228128799) (lf 1144008871808172072) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1026937276158738496) (lf 1597507) (lf 1597507)) (node (lf 1941681) (lf 8781325793804024987656) (lf 1941681) (lf 1941681)) (node (lf 10469851147) (lf 999906881764573252) (lf 10469851147) (lf 10469851147)))) (node (node (node (lf 4630618117) (lf 126450682773515) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 8412535047308448284716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1117019166458445926) (lf 5302214727) (lf 5302214727)) (node (lf 3195149) (lf 999873891047030792) (lf 3195149) (lf 3195149))) (node (node (lf 1695883) (lf 1144039658134208523) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 123158724673588) (lf 4228243495) (lf 4228243495)) (node (lf 15101272265) (lf 1103500666028621846) (lf 15101272265) (lf 15101272265)) (node (lf 3440955) (lf 909828289865531414) (lf 3440955) (lf 3440955))) (node (node (lf 12416376981) (lf 1026926278626541632) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798918) (lf 1103500669115629636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408249) (lf 7010528451209908797478) (lf 3408249) (lf 3408249))) (node (node (lf 14966579351) (lf 1026920777309929512) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 1026926275271098432) (lf 117111478853827) (lf 117111478853827)) (node (lf 1728691) (lf 6272631650169745866760) (lf 1728691) (lf 1728691)) (node (lf 9060401192) (lf 891817186803892286) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 73735) (lf 1116998270033264704) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 954873083708637228) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101190345) (lf 1103469878763061256) (lf 15101190345) (lf 15101190345)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079))) (node (node (lf 10805715081) (lf 100066027552808) (lf 10805715081) (lf 10805715081)) (node (lf 105564995944592) (lf 125359358771252) (lf 105564995944592) (lf 105564995944592)) (node (lf 12913288357382309134366) (lf 134702523744288) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511))) (node (node (lf 14564139169) (lf 14228357226) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956087) (lf 1117002666804314170) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500754985) (lf 5682227753418909384712) (lf 66527500754985) (lf 66527500754985)) (node (lf 15033491467) (lf 8191210143922015158310) (lf 15033491467) (lf 15033491467))) (node (node (lf 123705863938193) (lf 1026926274868150312) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 1035937872303800392) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114800375) (lf 7969741112153366380552) (lf 17114800375) (lf 17114800375)) (lf 900814492534374444)))) (node (node (node (node (lf 286731) (lf 15033524276) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 126450683002920) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 125358553464918) (lf 57730333745221) (lf 57730333745221)) (node (lf 16376496316) (lf 891813890416492552) (lf 16376496316) (lf 16376496316))) (node (node (lf 352267) (lf 125358553464843) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109380) (lf 1103489670241091596) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3457321) (lf 828753600833699860) (lf 3457321) (lf 3457321))) (node (node (lf 12013756563) (lf 15033663540) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 1116992771199549494) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 828753601907441700) (lf 3375461) (lf 3375461))) (node (node (lf 103914386186389) (lf 94561490010152) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 1117019159478976570) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438324303) (lf 5903633718300100444168) (lf 69826438324303) (lf 69826438324303)) (node (lf 14228357255) (lf 972878686393663536) (lf 14228357255) (lf 14228357255)))) (node (node (node (lf 1335435) (lf 1035927979182309430) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 94561892728876) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270217) (lf 1144050659022061688) (lf 14564270217) (lf 14564270217)) (node (lf 3285391) (lf 8191237149027105013768) (lf 3285391) (lf 3285391))) (node (node (lf 139275) (lf 15033253899) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 5771837492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 1103503964429336596) (lf 1777753) (lf 1777753)) (node (lf 3375413) (lf 720658410730946582) (lf 3375413) (lf 3375413))) (node (node (lf 47832447049751) (lf 1144014371380248630) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1035944474742407222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1099008066820260036) (lf 134703329247300) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539307) (lf 792723701350400036) (lf 3539307) (lf 3539307))) (node (node (lf 6375596059) (lf 14227505192) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1144030866470584384) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 6493947543058389352456) (lf 811059) (lf 811059)) (node (lf 139648446742539) (lf 108864000032838) (lf 139648446742539) (lf 139648446742539)))) (node (node (node (lf 9463472261) (lf 136347495383051) (lf 9463472261) (lf 9463472261)) (node (lf 100066766635142) (lf 123156845510700) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 3211535) (lf 6493929530858903093260) (lf 3211535) (lf 3211535))) (node (node (lf 927828394321723526) (lf 126453166194790) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35737416622125) (lf 1117002666804314164) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967005339) (lf 1103469879971020826) (lf 14967005339) (lf 14967005339)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))) (node (node (lf 14563942551) (lf 1144019868938387520) (lf 14563942551) (lf 14563942551)) (node (lf 1414164371814563866) (lf 900825483422728250) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135805726941351) (lf 1103500669249847366) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506553) (lf 792724800862027814) (lf 3506553) (lf 3506553))) (node (node (lf 158331889238032) (lf 109955995090984) (lf 158331889238032) (lf 158331889238032)) (node (lf 117111478853765) (lf 9150620994035402981440) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007253) (lf 7231862342004387381256) (lf 2007253) (lf 2007253)) (node (lf 125351036780555) (lf 891820485338775620) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1122439) (lf 109960223178824) (lf 1122439) (lf 1122439)) (node (lf 10920940888539839889416) (lf 8486403088396713525292) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15101141137) (lf 134702523547656) (lf 15101141137) (lf 15101141137)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 1319057) (lf 125354795368488) (lf 1319057) (lf 1319057)) (node (lf 3557187619) (lf 139653010145332) (lf 3557187619) (lf 3557187619)) (node (lf 140202833862863) (lf 1103500666699710496) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162443) (lf 6272631663363885400096) (lf 3162443) (lf 3162443))) (node (node (lf 972878685320429716) (lf 125354795368534) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 96114251522628260181950494) (lf 125358553464890) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139051561) (lf 6493884492663606050824) (lf 57731139051561) (lf 57731139051561)) (node (lf 10469310475) (lf 7969885243834116915238) (lf 10469310475) (lf 10469310475))) (node (node (lf 15101075617) (lf 116561654906920) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 1026943873765376072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114783927) (lf 6494019600652427411464) (lf 17114783927) (lf 17114783927)) (lf 123156846174252)))) (node (node (node (node (lf 548899) (lf 126453166161972) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 136354475212840) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101532526851584983048) (lf 139652204838998) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1720444884563640382) (lf 101164197412872) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1400971) (lf 136353669906443) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 9371981911925203976236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1098997070629994644) (lf 1103503963892465676) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3309867) (lf 7969786154746709934100) (lf 3309867) (lf 3309867))) (node (node (lf 1243022085866012676) (lf 136349911810100) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 134701315325990) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 747687705076613156) (lf 3506533) (lf 3506533))) (node (node (lf 720662262378037388) (lf 900814488306286632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557171377) (lf 900825484362317888) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503516619794991923246) (lf 6493929528659879837704) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 15033663623) (lf 972874283515314224) (lf 15033663623) (lf 15033663623)))) (node (node (node (lf 1597603) (lf 105557411708939) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 123156845461548) (lf 30239321546787) (lf 30239321546787)) (node (lf 7181262915) (lf 1035953265466703958) (lf 7181262915) (lf 7181262915)) (node (lf 3383707) (lf 8191246156226359771144) (lf 3383707) (lf 3383707))) (node (node (lf 385055) (lf 139653010219134) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 116561117970484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549304248486510664) (lf 1103472078725873686) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3522869) (lf 7231862349700968775702) (lf 3522869) (lf 3522869))) (node (node (lf 84023517546408279781031942) (lf 15033663546) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1026920777310191670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1099008066820014244) (lf 134705074077790) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309935) (lf 7305766427282834440228) (lf 3309935) (lf 3309935))) (node (node (lf 10805829787) (lf 7113965608) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 105560230510656) (lf 15235326147) (lf 15235326147)) (node (lf 2007267) (lf 8191047997842755108872) (lf 2007267) (lf 2007267)) (node (lf 100064618266664) (lf 118759604682840) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 10000375941) (lf 116561117970439) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 1116987273641410604) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827023) (lf 9372063007504822370404) (lf 1827023) (lf 1827023)) (node (lf 3326223) (lf 7305631306099873546252) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 1144040758518464614) (lf 3288473613) (lf 3288473613)) (node (lf 35737416572945) (lf 125358553464884) (lf 35737416572945) (lf 35737416572945)) (node (lf 14899888282) (lf 134702523695130) (lf 14899888282) (lf 14899888282)) (node (lf 3522881) (lf 8191246163922941165590) (lf 3522881) (lf 3522881))) (node (node (lf 10805747849) (lf 1026930676673052744) (lf 10805747849) (lf 10805747849)) (node (lf 12684992669) (lf 1026926274868150330) (lf 12684992669) (lf 12684992669)) (node (lf 1071983720075411622) (lf 1103500669518282826) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3416479) (lf 909828290939273254) (lf 3416479) (lf 3416479))) (node (node (lf 123705863954589) (lf 126450682773544) (lf 123705863954589) (lf 123705863954589)) (node (lf 954873085387358340) (lf 123159531028552) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121147479) (lf 738665112659066888) (lf 8121147479) (lf 8121147479)) (node (lf 126450682626059) (lf 972886378143219782) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 1122313) (lf 1026930672914726923) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 123159530799148) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1103492968507588616) (lf 1728595) (lf 1728595)) (node (lf 3211553) (lf 7969786150348663422988) (lf 3211553) (lf 3211553))) (node (node (lf 1812111379) (lf 139648446742568) (lf 1812111379) (lf 1812111379)) (node (lf 100067571941522) (lf 1144039658134208564) (lf 100067571941522) (lf 100067571941522)) (node (lf 1144037465621381278) (lf 1103475378200330276) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277139) (lf 828753601639006240) (lf 3277139) (lf 3277139))) (node (node (lf 1269787) (lf 139648446742614) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 139652204838970) (lf 140200551833759) (lf 140200551833759)) (node (lf 61030076604459) (lf 7453115184498247565320) (lf 61030076604459) (lf 61030076604459)) (node (lf 10469408779) (lf 8191327237512327004198) (lf 10469408779) (lf 10469408779))) (node (node (lf 2617548835) (lf 1035937872303685672) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 1144037464077221960) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1693419988264484952) (lf 7453250292487068925960) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1035922479140667403)))) (node (node (node (node (lf 1204357) (lf 136348770959412) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 1117018059967332392) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512069) (lf 136354475966584) (lf 13490512069) (lf 13490512069)) (node (lf 140204243271902) (lf 7453340364479616499720) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3020005381) (lf 126452897726550) (lf 3020005381) (lf 3020005381)) (node (lf 103915460059277) (lf 116560446799924) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775720983) (lf 1103469879568367636) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440941) (lf 7969885233938512265236) (lf 3440941) (lf 3440941))) (node (node (lf 14295408787) (lf 900819991501799478) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 900819986804178998) (lf 135802102669463) (lf 135802102669463)) (node (lf 55531981545509) (lf 1103490771766001706) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424615) (lf 7305676355290286866468) (lf 3424615) (lf 3424615))) (node (node (lf 846764701413179532) (lf 1026915279751708712) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 869299194305118368) (lf 9150485886046581620800) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 17114718415) (lf 7453160220494521352200) (lf 17114718415) (lf 17114718415)) (node (lf 126454307283046) (lf 909831590682116158) (lf 126454307283046) (lf 126454307283046)))) (node (node (node (lf 2483101701) (lf 15032860683) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 1116987273641361452) (lf 56628540137507) (lf 56628540137507)) (node (lf 614413) (lf 1035953273654001764) (lf 614413) (lf 614413)) (node (lf 3260681) (lf 8191264170624869285896) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 1035953267949748324) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 1035933474257109044) (lf 7449485359) (lf 7449485359)) (node (lf 136903762026697) (lf 1103486372377247766) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473719) (lf 8191102048734865047574) (lf 3473719) (lf 3473719))) (node (node (lf 100615985488019) (lf 900825489059938368) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 1035951071812173878) (lf 16711622839) (lf 16711622839)) (node (lf 57731273252903) (lf 1103500668712976446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391859) (lf 972867686445547556) (lf 3391859) (lf 3391859))) (node (node (lf 10671579287) (lf 864791188308672552) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1035951072483262528) (lf 15235375299) (lf 15235375299)) (node (lf 2023635) (lf 7969714090555602108424) (lf 2023635) (lf 2023635)) (node (lf 109960223064104) (lf 7969876249829001691198) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 13221666949) (lf 1026926277485690944) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 8412580083304722071596) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 1103458883646619656) (lf 16040714443) (lf 16040714443)) (node (lf 3277077) (lf 7231862344203410636812) (lf 3277077) (lf 3277077))) (node (node (lf 9731940489) (lf 139647305891946) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 139652204838964) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 134700510019610) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 999881587628425238) (lf 3162439) (lf 3162439))) (node (node (lf 14563844233) (lf 14228357206) (lf 14563844233) (lf 14563844233)) (node (lf 35738356244527) (lf 123158724673594) (lf 35738356244527) (lf 35738356244527)) (node (lf 66527500755045) (lf 1103512765085892696) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441023) (lf 1071957877524906022) (lf 3441023) (lf 3441023))) (node (node (lf 10805813393) (lf 900825483422728232) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276696404100) (lf 1117009269243183176) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523800631) (lf 7010510420318724866056) (lf 8523800631) (lf 8523800631)) (node (lf 136348770959400) (lf 999917871512141912) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 79791760605864921497911300) (lf 1117002667811340360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 1026915279752052780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1745107) (lf 1103512759717183496) (lf 1745107) (lf 1745107)) (node (lf 3260709) (lf 882782499758440460) (lf 3260709) (lf 3260709))) (node (node (lf 3422773267) (lf 1026915283510263852) (lf 3422773267) (lf 3422773267)) (node (lf 169328347742228) (lf 139646433312820) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101272225) (lf 1103490771363348516) (lf 15101272225) (lf 15101272225)) (node (lf 3277145) (lf 101165808025632) (lf 3277145) (lf 3277145))) (node (node (lf 10671595675) (lf 136354475507832) (lf 10671595675) (lf 10671595675)) (node (lf 1144019871287656606) (lf 125359358771258) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13355938164155175485482) (lf 5903624711100845686792) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 100066028249142) (lf 7305703380186586021930) (lf 100066028249142) (lf 100066028249142))) (node (node (lf 11476967587) (lf 14227783720) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 9371972920119112007752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905708437720) (lf 828759097586614280) (lf 136905708437720) (lf 136905708437720)) (lf 105557411659787))))) (node (node (node (node (node (lf 548869) (lf 14227505163) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 139652204838952) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1144024264971468872) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007277) (lf 7969786148149640167432) (lf 2007277) (lf 2007277))) (node (node (lf 1138699) (lf 15034122375) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 1144037462198173740) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1103475376589717516) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309863) (lf 7969669061156398088212) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 109961632350260) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1026920777309962294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778806339) (lf 1103512761596231716) (lf 6778806339) (lf 6778806339)) (node (lf 3318163) (lf 972865487422292000) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 1117019161895043174) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 1035953265466703930) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438324327) (lf 8191020976244990836744) (lf 69826438324327) (lf 69826438324327)) (node (lf 109961632866376) (lf 909820590197129258) (lf 109961632866376) (lf 109961632866376)))) (node (node (node (lf 1335431) (lf 123157517230134) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 139646433312808) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 1117019165653139558) (lf 119310502125705) (lf 119310502125705)) (node (lf 3195139) (lf 7305793433487435923464) (lf 3195139) (lf 3195139))) (node (node (lf 702640716170477700) (lf 126458870685798) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460010125) (lf 1144014369366392884) (lf 103915460010125) (lf 103915460010125)) (node (lf 65427317907479) (lf 1103486372243030036) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244337) (lf 7010456384819777716246) (lf 3244337) (lf 3244337))) (node (node (lf 117108525670533) (lf 1035927980323160118) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 9371846809433940754486) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603336999258325028) (lf 1103489672657010736) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 7010555471708161441828) (lf 3391851) (lf 3391851))) (node (node (lf 6375612447) (lf 100059182432296) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1035944475413495872) (lf 4765294659) (lf 4765294659)) (node (lf 15973843120) (lf 6051225685288554807304) (lf 15973843120) (lf 15973843120)) (node (lf 10470121578) (lf 107764488405060) (lf 10470121578) (lf 10470121578)))) (node (node (node (lf 2483200005) (lf 126453166161978) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 8486322023603420708908) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1144040764222718054) (lf 6375989323) (lf 6375989323)) (node (lf 3244301) (lf 1071931485487693832) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 1144039659006836836) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1026930672914726964) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 1103503964563554326) (lf 16711950553) (lf 16711950553)) (node (lf 3473723) (lf 972878684648833046) (lf 3473723) (lf 3473723))) (node (node (lf 14563860629) (lf 1035933477881299008) (lf 14563860629) (lf 14563860629)) (node (lf 32439015923739) (lf 9371972910223507357750) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118798886) (lf 1103503967650562116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424633) (lf 828759099599880230) (lf 3424633) (lf 3424633))) (node (node (lf 14966841503) (lf 1035927976698888232) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 9150611986836148224064) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108019663920054450) (lf 6493992579054663139336) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 15033491496) (lf 8191327250706466537534) (lf 15033491496) (lf 15033491496)))) (node (node (node (lf 188423) (lf 116561654906887) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 900814489246040108) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695945) (lf 1103472077786349576) (lf 1695945) (lf 1695945)) (node (lf 3293463) (lf 7010510422517748121612) (lf 3293463) (lf 3293463))) (node (node (lf 11879456905) (lf 109961632350248) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 126458870415412) (lf 1466419) (lf 1466419)) (node (lf 15101321423) (lf 1103486373048336416) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 7010510430214329516058) (lf 3342663) (lf 3342663))) (node (node (lf 14564139145) (lf 136353670201464) (lf 14564139145) (lf 14564139145)) (node (lf 69823350956079) (lf 1144024264971190330) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273269289) (lf 6051162634893771505672) (lf 57731273269289) (lf 57731273269289)) (node (lf 126452897726475) (lf 855775195645329446) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 123708011454621) (lf 1035933474257109032) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 109958277021768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130791) (lf 8191102041038283653128) (lf 16712130791) (lf 16712130791)) (lf 94567060389932)))) (node (node (node (node (lf 548875) (lf 125351036878859) (lf 548875) (lf 548875)) (node (lf 29139809902627) (lf 125359358771240) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166948361) (lf 126458065109078) (lf 48933166948361) (lf 48933166948361)) (node (lf 2089087) (lf 909828288926007304) (lf 2089087) (lf 2089087))) (node (node (lf 614411) (lf 125358553784420) (lf 614411) (lf 614411)) (node (lf 11068262641749675245580) (lf 9371972904725949218860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098997070630109332) (lf 1103490769752735756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3522857) (lf 7305658332095684329492) (lf 3522857) (lf 3522857))) (node (node (lf 14161240211) (lf 125354795368500) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 954868686333149238) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789635) (lf 1103490771497566246) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 7010510435711887654948) (lf 3391845) (lf 3391845))) (node (node (lf 103914386186381) (lf 819749693805658152) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 1144040757645852730) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438324271) (lf 6051207670890045292552) (lf 69826438324271) (lf 69826438324271)) (node (lf 14228357131) (lf 101166881767472) (lf 14228357131) (lf 14228357131)))) (node (node (node (lf 1597579) (lf 100064887128118) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 125359358771286) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3318163) (lf 882780300735184904) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 136354475335800) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 15032860724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882121) (lf 134700107366420) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391797) (lf 6125057705276382412822) (lf 3391797) (lf 3391797))) (node (node (lf 10256632915856606773254) (lf 105563585773626) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 116560447225910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099008066820260004) (lf 134703463465030) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162479) (lf 855785095276511268) (lf 3162479) (lf 3162479))) (node (node (lf 4228112407) (lf 15032811560) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 123158187917376) (lf 13356277955) (lf 13356277955)) (node (lf 679987) (lf 7010456377123196321800) (lf 679987) (lf 679987)) (node (lf 94567328481320) (lf 1071965575314260038) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 10000343173) (lf 136348770959418) (lf 10000343173) (lf 10000343173)) (node (lf 126455045701766) (lf 1026915279751823404) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 9371981942711529554020) (lf 7449862223) (lf 7449862223)) (node (lf 3244303) (lf 7231799293808627335180) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 1117019159478976523) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 1144024264971190324) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966939803) (lf 1103472078994309146) (lf 14966939803) (lf 14966939803)) (node (lf 3375425) (lf 855766399552307222) (lf 3375425) (lf 3375425))) (node (node (lf 12416376969) (lf 116561655595080) (lf 12416376969) (lf 12416376969)) (node (lf 1414162721943142426) (lf 116561117970490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143297191) (lf 1103503967784779846) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539321) (lf 855785095410728998) (lf 3539321) (lf 3539321))) (node (node (lf 1297071879269629968) (lf 14227554344) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125907571875973) (lf 9371981922920320254016) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023543) (lf 7305649318299359805448) (lf 2023543) (lf 2023543)) (node (lf 125353654517800) (lf 972885278631592004) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1237127) (lf 109960491614280) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 9150485875051465343020) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1646737) (lf 1103486371437723656) (lf 1646737) (lf 1646737)) (node (lf 3244315) (lf 7969759128750899150860) (lf 3244315) (lf 3244315))) (node (node (lf 1450129) (lf 126454307012648) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 1035953265466703924) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862815) (lf 1103503965234642976) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195211) (lf 7231862355198526914592) (lf 3195211) (lf 3195211))) (node (node (lf 972878684649324680) (lf 126454307012694) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691372703) (lf 126458065109050) (lf 106115691372703) (lf 106115691372703)) (node (lf 66527500509225) (lf 7010393326728413020168) (lf 66527500509225) (lf 66527500509225)) (node (lf 10470121512) (lf 8191246172719034187814) (lf 10470121512) (lf 10470121512))) (node (node (lf 123708011454609) (lf 109956934729768) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 1035951073020133448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781943) (lf 828755799051681800) (lf 16577781943) (lf 16577781943)) (lf 1026915279751708679)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060565044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 139653010145320) (lf 55528894308389) (lf 55528894308389)) (node (lf 99135754527523827993837576) (lf 125359359688804) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1720444884563509310) (lf 1071957875511640072) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1663115) (lf 136353670062200) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 1116987273641803820) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587207) (lf 134699570495500) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326251) (lf 101165002719252) (lf 3326251) (lf 3326251))) (node (node (lf 151734014066692) (lf 139648446742580) (lf 151734014066692) (lf 151734014066692)) (node (lf 105015777091735) (lf 8486367065097252634678) (lf 105015777091735) (lf 105015777091735)) (node (lf 1035953273856082082) (lf 1103512761730449446) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539301) (lf 6494019616045590200356) (lf 3539301) (lf 3539301))) (node (node (lf 846764701413228692) (lf 116559775629352) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557105825) (lf 1008916280579260480) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503584176538181550126) (lf 7010438362724686807048) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 15033663499) (lf 1071953475720249392) (lf 15033663499) (lf 15033663499)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064122) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1026915279751774252) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 126450951569494) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3178761) (lf 891787499989942280) (lf 3178761) (lf 3178761))) (node (node (lf 647199) (lf 139653010145291) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 105558888153140) (lf 3288719403) (lf 3288719403)) (node (lf 123709622493385) (lf 1103473178237517846) (lf 123709622493385) (lf 123709622493385)) (node (lf 3359031) (lf 738672809240461334) (lf 3359031) (lf 3359031))) (node (node (lf 10671546515) (lf 125354795368506) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1035927976699150390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 16443179112) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 882795693897973796) (lf 3342703) (lf 3342703))) (node (node (lf 10805829783) (lf 136347495333928) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1116998268757917760) (lf 13624729795) (lf 13624729795)) (node (lf 2007251) (lf 7231844327605877866504) (lf 2007251) (lf 2007251)) (node (lf 100064886702120) (lf 122058139566174) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 11074117765) (lf 116561117970443) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 954868685662060588) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 1117019159479009382) (lf 1958095) (lf 1958095)) (node (lf 3178773) (lf 6272631652368769122316) (lf 3178773) (lf 3178773))) (node (node (lf 2214731785) (lf 136347495776267) (lf 2214731785) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 126458065109044) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14899822746) (lf 1103486372645683226) (lf 14899822746) (lf 14899822746)) (node (lf 3547567) (lf 891795196571336726) (lf 3547567) (lf 3547567))) (node (node (lf 12416458901) (lf 1035937875927810120) (lf 12416458901) (lf 12416458901)) (node (lf 105565801250972) (lf 1035933474257109050) (lf 105565801250972) (lf 105565801250972)) (node (lf 1108012517094375590) (lf 134703731245130) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359103) (lf 972878685722574886) (lf 3359103) (lf 3359103))) (node (node (lf 12953329823) (lf 7114014760) (lf 12953329823) (lf 12953329823)) (node (lf 1026930679425286276) (lf 1026937276695609416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447)) (node (lf 126453166161960) (lf 8781623065464292442182) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 40134926016521) (lf 1035937874518523976) (lf 40134926016521) (lf 40134926016521)) (node (lf 58827831861283) (lf 1026937274816561196) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839151171) (lf 1103500665089097736) (lf 5839151171) (lf 5839151171)) (node (lf 3244321) (lf 792710507210866700) (lf 3244321) (lf 3244321))) (node (node (lf 5570207763) (lf 94568469397548) (lf 5570207763) (lf 5570207763)) (node (lf 169328347856932) (lf 126450951569460) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321433) (lf 134702523777060) (lf 15101321433) (lf 15101321433)) (node (lf 3359063) (lf 7305658338692754096160) (lf 3359063) (lf 3359063))) (node (node (lf 1270031589404983306) (lf 125359359230052) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105565935550622) (lf 15033090106) (lf 105565935550622) (lf 105565935550622)) (node (lf 1630363545429098570) (lf 7969624018563054534664) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 10470121524) (lf 972868785957175334) (lf 10470121524) (lf 10470121524))) (node (node (lf 2885984291) (lf 109958276907048) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 8486529204579442917448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 206716307161192) (lf 7969759126551875895304) (lf 206716307161192) (lf 206716307161192)) (lf 94565113888779)))) (node (node (node (node (lf 1335429) (lf 139646432870411) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1144039658134208552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502125765) (lf 139653010849918) (lf 119310502125765) (lf 119310502125765)) (node (lf 140204243271870) (lf 7969849198544423469064) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 9887652990688889487364) (lf 126450683002891) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 100061329932340) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106488855) (lf 1103472078591655956) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 8191246162823429537812) (lf 3457325) (lf 3457325))) (node (node (lf 117108525670547) (lf 116560447635510) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 1008916279908171830) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731139018789) (lf 1103500667370799146) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457383) (lf 7453250307880231714852) (lf 3457383) (lf 3457383))) (node (node (lf 1302559) (lf 1035922479140667432) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 9371846814931498893376) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139654017630414) (lf 7969669054559328321544) (lf 139654017630414) (lf 139654017630414)) (node (lf 126454307012619) (lf 972881985465417790) (lf 126454307012619) (lf 126454307012619)))) (node (node (node (lf 4630585349) (lf 15033524282) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 1144008871808237612) (lf 56628540203047) (lf 56628540203047)) (node (lf 565261) (lf 125359358820452) (lf 565261) (lf 565261)) (node (lf 3293449) (lf 8191327221019652587528) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 125351439925259) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 105560230330420) (lf 3154468903) (lf 3154468903)) (node (lf 14564368585) (lf 1103489670912180246) (lf 14564368585) (lf 14564368585)) (node (lf 3522871) (lf 6494019608349008805910) (lf 3522871) (lf 3522871))) (node (node (lf 819742003734659206) (lf 116561118724160) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 123157516992566) (lf 16711688377) (lf 16711688377)) (node (lf 61029808365607) (lf 134702925938750) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424627) (lf 1071946878650482724) (lf 3424627) (lf 3424627))) (node (node (lf 12819095707) (lf 900819985864507432) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 123158188081216) (lf 1613893) (lf 1613893)) (node (lf 2023603) (lf 8191075019440519381000) (lf 2023603) (lf 2023603)) (node (lf 109960491499560) (lf 882809987549134910) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 13221798021) (lf 1035933474257109003) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 8486367059599694495788) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 1103463281693196296) (lf 14966972615) (lf 14966972615)) (node (lf 3162391) (lf 7305649320498383061004) (lf 3162391) (lf 3162391))) (node (node (lf 10805715085) (lf 1144050654123114616) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 15033090100) (lf 12953460909) (lf 12953460909)) (node (lf 69825364418639) (lf 1103472079396962336) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211591) (lf 1071939182069088278) (lf 3211591) (lf 3211591))) (node (node (lf 14564139157) (lf 15034122396) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244511) (lf 1026930672914726970) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731273498697) (lf 134705073422430) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539327) (lf 7231979452087373643814) (lf 3539327) (lf 3539327))) (node (node (lf 12953329821) (lf 116561117970472) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 1144030867007455304) (lf 1630279) (lf 1630279)) (node (lf 7986798679) (lf 7231871349203642138632) (lf 7986798679) (lf 7986798679)) (node (lf 139646432772107) (lf 1071975465952804952) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 9740205152082650513412) (lf 1117002668079775816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11544125578) (lf 1035922479141011500) (lf 11544125578) (lf 11544125578)) (node (lf 14295916739) (lf 1103463281961631756) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 891789699013197836) (lf 3162407) (lf 3162407))) (node (node (lf 10134659219) (lf 1116987276057837612) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1144050653250650164) (lf 1499191) (lf 1499191)) (node (lf 123709958062240) (lf 1103492970386636836) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342681) (lf 855771897110446112) (lf 3342681) (lf 3342681))) (node (node (lf 10537361555) (lf 139653010391166) (lf 10537361555) (lf 10537361555)) (node (lf 139650796011678) (lf 126458870415418) (lf 139650796011678) (lf 139650796011678)) (node (lf 1941733) (lf 828743704423596040) (lf 1941733) (lf 1941733)) (node (lf 10469457931) (lf 7453277332776530870314) (lf 10469457931) (lf 10469457931))) (node (node (lf 12013838499) (lf 15034122280) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1035937872572366920) (lf 1646665) (lf 1646665)) (node (lf 136905708437688) (lf 7010555456314998652936) (lf 136905708437688) (lf 136905708437688)) (lf 105562444922932))))))
set_option maxRecDepth 524288 in
private def p27466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ee3a986da8c571d4c33d45b18e7616c223dc6f508f5005e31580168c5318a400b46278c4e005a866c0d700ca433282fc06920bd41fe07c806720fd180e2e486029fef01cc7fb452f8b9614ba126c071049910e604b843884a301c4128424f80e2093a129c07104a50a0e04a828285030254140448f8b9a123a1fbc07307ed04fe037813e81570244055452d8b9614b229ac5cb0a6914c62e585308a67172c29944958b9a1252248c5cd092112362e6848c89271734249408580da02122ffc5c90bfd18062e486008307024c0c143f980e60fe21fdc07307f544362f39026a0170edc805500180a24002866d0cd00f1442e359869f8e721a7a84ac0d9212944261a882aca19306ac034830321910ff603983fc9d8b3d541818ec48cd71d443354043811203541468043013d441e079812ea20b00cc1ed51038126070487a51018066007421583d8a1ff085c7f950fd836e033287dc03507b543e60fd822c987314e424f8a0d186a15ac61c465180da014404240b98ca202e287bc0ef08a6033287ac0ef21e71154066491992320d94497465d8e661972878c1df074543be1c181caa1db1b7431b50eb8cda1b7a874c5d12119417e15f905e8ddf1d4c37750e7812a0332872c2e101991aae05c86ab0261438e03880cc8c7f0c0c31f464f8172193c851807ca1c313f423950df884611ca32ac6550171192e32580b8846308c4121473d8eaa1cf42d850dd86c226ea86dc3af09160f5286cc06504ae00f403c50d785be0e7a847c0d704b60ae431f506d80ca00fc208807a85b70e0c16d46878c22165a31fc0650c7e1c1c343824100220014836463f80ca18fc333908e8c7718ec3a08677039943561c0828505c941d600b80b920ea189a869c1fd05611b9e36686e6a1a307f4113464d8c9a02e2332c0950cc9433e85e8388a19b42940e550cb80ca034404f807b2146191a864c0f9025d09e61a28278a0b301c482c50c7811a09e2357c7550d5d43161688388a1870d841c250c18eb61b0e3aa86c28d2b06fc1bd43f580e6114c1d783f48c931a543838648a17f038415082e4814b024407082a1014942f63a386d2a1771acc346c7390d1942e62e885f6a07316142d346c1a0721b023a3c7490e8d194e32980b8a16f0bac17c4635870a18d436050b583ce0e7a859c2eb05ed42c60df837ea15f15747f950ad85de0da41a547578eb21d5c82546598cb21d4c31c50ab88ae167a854c45701991a4e13d80b920ea1a4a348c7510d21429e0fc854304911a0e3a08682a14b19dc851c7410c754256034825b212942863ac86c0a13f0bdc846d0490bed02a604880a88c8b4234322509d8d26423684682d6a12b00ec03c46af8d5e0bda831c7530c89417682e82d68d0316c4831870c814b015c052467f8d0218be3a986928c4b01a484a40078cfe1a1c312862f0c6e1b94003509b8c9e02e2003c00700f9426605c83e90c9e1b863a086e0a12f1a1c38386e4a12b07e41215093875a12941f750918aea0eb421b508f80f2000c097508d8ea61a92845c09721131144066462d8c5a02e2331c7410cc51aae33187410c9d18b6316865085b302e432982d90c5e1aaa003c00707d1197e3a8865ea10f019c01e80d7210b01e482dc0b920b618da841c071062a0932338c7330ce1420604880e30151199610182828c5b18b4332812e814f02440535069a0d219fa83fc1a9025d41f61c0837aa0f71d4433f5071a0e2197a83bc0f920ed19b63a9866ca0f302540fe82828dbb1d4436e507782ee02e433690758ea619321c9c39306f541ce05c864b20e3189433981cca0df19943998684a0db04bc03c906b8cbe41a63a88636a0cf1d4c32c5065862a0dfa831c7590e7509fe04a827ea0c318bc34347278eaa1c9a118c687017218bc32942298452007c118505f83f2090282ec0b90d46416e3a8864aa0b307ec126505780e60ebc1fc5055804240be01a82269ff7014c7fd4ff18ba23fc235fc5990c3d18ce31986be840f40bc3604205840a081c2e350538bca41462e4833f0bfd413e26085c9067e18022fec5c9097a17f2826c5cd0c19412e2e88616a05340a436050498e8a411e3aa86ae8c631d1c31886d3070941162f490438b920cf42ff44a98bbe0f8c25450418b920cf4300503f8bd2172419d8600a07b403401b46358c6a1b3a81dc5dd0c2d40e631a86cf070d40de36786b78eb21ada81ac4c9204d40ce0ee8123032d1ac635883870c621b4a818c757205f1d64356502d85d208ec183473f8e7e16c2815c5e50c3d40a63ac8742a04f17242fe50258c621aec18446f78eb21bda28bc5170b8d408e3a486b0a0430b8c0664517806200cc28b501f86a6183280ec5cb0919406e2ee8365060d406600e803307a9405e1a8860ca02b01cc1fa50138dc640463998664a01f03140648036a01b07fc10085c6a01701cc22c83f4a01301cc2fe85e707f9401e23180cc8c07179c3015005806604a2302c4c30c09400e2e48604a00301b407380849fff114c7fec073083a0ebc1fb4ffb80da03a421580849ff301b4229842507ed3fde229842507e93fd61aa860c9fe717dc291870f8e8a11b63aa870e88cb119423680cc9fe317dc7f7c6151fdb1d0c7f5c7590ead3fa62e085bd049a155a7f3c5d70bf13f9623f8481006d3f8e177835b06913f865d784af172d2c7e59984af163d) (q (ReplayFast.packedGroup 6 0x150c1f651c7811e111c32551c584ce3d6a8e1c0e1053202a28e0c5d90c2946fe07591bd837203328ddc1bb019946e623083fa868f0d1c39e47578eae1d0a8dbc70f0bed46d62828526861b1bfc3204305860a16ac18651b3835203e40bd51b18092045a8d7c40f00f6196632c8116a35b160405446ab80ce1aaa8d5c05f006d46a628991a78bde171a8d2c44d0a720fa28d1c0c1049e007c04251a1837a041c09f519f837e0dda8ced0230da5466e1b48fe71fda185a8b7d0f50745233e26390029197140c29148bb8e121c32422c4c709fd1e7e080818283cb07943cf48138b8214b23fac47d091907960f2808b011e0224046860b06aa1fd4409884505d60d3c363869f0e460a4c106821b117614bc46585010af50f7625c87d483cb079446785c90c1a16042bf916f0fea22ec39686a107b946663858728a32f15fc30651958b92463e1aa91758b0218321eec089011a45d21e9c3d300420f728bec3b107a9234e81385bb0a5d21e60e484fe8fab11f424741e5a2fa1d140f288d3217221e43ea88baa2fb21e445d872722da232a8bbc47d092522461b0834c90f321e43a286c322f921e68c7887922ee22448c9c3cb092945de0f288d30ba245da44fc2e906ca0c2243cc1e511a6174443c889f0bf146462e0852f0a5a017c1d983d4913f12bc44f518fa31e22423eac56b0fa9463e091879ea2fb2114045808d22f946360f3839ca3170efc246501d879640728c4c5d10bf1461e3a285f8a30b14442878036915311f426947678b7a134a0f2c8a909d207942de861d0b3a1d9c0438483230a10e426b51858b7a18742ce8621037e45c20f2c1e5112145fe2ce917083cb07943cf485f8baa17e4415d0bd070d079645484e910be18742ce862106b21d9c04381d509fe12e423888cf019a45fc1ba9185105507560f281d50199217e2f288cf0bda20ac42f879ea2ef12b42fc485f8b9a0224046918510be18342bf858122de22ec8bb87f490bf0d4c8bf885f06b621128c2c6c50e8e3f9c25691838246123a8c0c15f032d45fe045808d069a21128bec81322f70bac1a7517983fa0a028b6c08f011a45b28bbc72d0d4245d614982150fa945ce22a917188e203328b7c08f011a15fc45d88cb22db14142bd400d80d21b94370906121360034121516b811e112432551698122037c0665167803a089a775c3af083e4052754c059014d0db61a2836c9d4f016c11641b3836606a48b341b383663a9c0d88eea836706bc0d581b31d51459e0d681ab1d9901f61f490ed00f945960dd80ed21e5458e03384a50e72404c09a46438082019c069809f0e66197c32151618b9608b28afc03f01b2099c208807ca2bb00fc20283e921da01ea8adc1bd020e060a897c09f225e0732324c2bf03f21922087c183021e134a8acc059015116862d0860ca2af115427a515584ae417a864c2a30c193e762f6861c87770eec1dc85c684830c0c864906f0481138e37a84e29d8b3b147ce5153876a0f528a8c3970c19453e15280a8a29b167430e506983ea43648348240a297442c148514980de070c0665147872a18328a2c055015143f603790fca287140c29351418b4a183289fc1c706ed44f602a80a6a273038402b9138a2770d542c082b2a1eb071c87a5139854202a289bc1c7200d44d61d383e6a26703fc09f5131838601bc854512fa0c619d2896c3290642171a895c45f07f544a68338116a24f0ebc892c45f2029448e32d8116a24300e403c511f85d60d2288ed0b3040e0d2286dc05d21b5446e2299014a2330bdc82391178da20e1288ac1312022005a154c45308e50a9e15482a70c19444e30d859ea2230ebc80a510f806a0f5a883c5c90c1943de08b90cb8cba005a853c027044d427602b80a6a12f403411750938b621ab2157c04d014d0aae157860b0555424630d837ca11f015c07180a6a10f027c32390a300f141ae1d783d88c93027c324827aa013064c30643b5876a0ecc2e3500580f21d66835907e8eab1adc3564753856e0a1c0fb909d04f51b2e07684728c8b191404f46858c5e1b2a19ad05f0d0a404483f432d865a16fc19a4751a12e0fa2343c44f0d0d08c603482308e930174802400780d6001a3a0c1a3210d09e6046827885b70aec16d473f811e424239dc06b214d1ce622390928e6f022486547358b924022399c1a3220d1cbe03990f68e57068c847472580b6089a302c5c90c0901f6032807c80f3019403c407f80ca01fa03dc06500f50906034824084f7023413d4177811605da0bdc08b02f50fae03583ea87d301ac1f4409f8112027a1f3c06b07cd0fbe03583ee87db01ac1f64179811605e2122c069048909260348248848701a4121424780d2091a09ac067026904c603381308267019c099412f80ce04ba13ec08d04f910de04784368e3b1d2439f47118e921c7235dc7490d751c2e3a487108de71d54379469b8eaa1a6a314c7410c511bee3a086fa8cb71d0432d464b8ea2192a376c7510e5d1b5e3a886ec8dab1b5c36a46c98dae1b2235ac6d70d691a8636b86a08d1f1b5c34746eb8e161baa391c7390e551c7e39c871e8dd31ce437447138e721c4a2d8c7590b611c663ac87248e131d6438c46cd8d9a1cda383c6cd0e451c1636687088dff1b3437f46fd8e0e1cd223dc73308f51bd639987048db71ccc37e46798e6619e2313c7530c4d) (ReplayFast.packedGroup 6 0x382e0ab84fe9aff496c2ac806d1afe13dc0af8e129b0f0f843f3488b8782222a6bfd25b0ab235fc202807309ee361a6bfd25b0ab213dc6bf47ed8fda42da6c3c15f1f5535fe1ff84bb1afe057c7d24d7f805200641ea4d7b9c2a100c70545599af601b40398d831d3e03240638ea108263a7427b8301115e158c2ac88a69af70ffc06480bd1af6102c2048ea31d4a13dc2394d7d8052006425d83d49af701b46c3806f1af635fc92f8d7d02ca361424f84fb1131497e0368d8700de072492ec16b09ee496e1ff923480171b8c37090112136002c09852598a1a14ba923d2471bd11d36375874ca4af45ac31b52558a0614822acd15d09e915562ac85bb0aa9494e929841308123eb2929cfa908163ed2928d251082210147d652519f46102c7d3524f80e601c47a9825f1f59465e2e59196a47b1744309523b805200642bf83d6a2bb17ac91e504b86c2412a88cc0c9005210e2849c0c707160df27ecc6af0e891dce10b90b280fb1dcc2fd4005802a001403e4f758afe14b27b7c67b0c713d961a882df07453d262f4833b867617fa788c22d1db3160c3064ecd85d24462764c5e724713af61d3915c9c8701cc038806d1bc23c441308f488c03424c17b4301860248ec300482584aa095c70348098ec20bda300c601204d1ed6039806d1c86150c71946018192031c92843018c020cfc91d882500e23dd40378ed90602202430080c7067a3af43da830310b23f1a75ec25f1fb9209691d8301104a01bc0398ed500e23af44048edd0a7a097c88687d29147209c453823b0f8d2096300833f00e201cc180849f1ede48ec4048601018e0cf441287b506063f0c42cd21b06f9209603880731ede097c7ec480980e601bc0368e3f1b42127c71a43018c02031c7648f6506020cfc19e837d249e2092180d23b0c023b247b2830106761f14412823b221a2272180c06f1d92228c30080c710b20c0419e837d104a0d94766430190b218047648f65067a1f14412880904b6095c181830122313d9645180c700e20cfc19e885906fa20941b28f649d9348ec90d4601a4761804037807300e23ecc7d58ec91eb2127c81385e70bd22274412823b0f89180606480c70c0249462f284f4a49f01bc0368da10606388291dd23b018e494419f833d0f8e0df441388b500da216c4058365249d4946063923b019213d492885ff0bce226492983e3114d494e26084c910d149460398faaa49f0ba42ee903b0eb61d7482386bb05ee0c1c12b82591c4549361b2903b24970e14924c6d50ebd491e12a8e08a48b09746e3524386b240aa91fc25b04ae3c9291dc5e50bfe13242f2807300e20cf43e3923f2476229c44c887100e601c42b383e31ee149062c18534a47f1f1c91e88a70476209a91ec07300e248ee2cc8558a47301cc03892378a1a155a7c5c07300da383412d8f8aa46b032405e8472a3cb18248f24243857208c2003c007048548ce1d3840107cd48c60fa922f858e090a916c021005200bc01a8fe50921444e0609112a45717b430f5229857a035484d5227840a093209ac1a901f204d2912c0670362194a124c2bf0491042e085813ea4470374042469784f61a5c3668594a44311741de8438a43f1c64356521d8e8a11b4290521b8bca409a90cc5990bd6187290bc5d30be9485623f83d6a427141429052118bda0dc4310520f878215a429050b58c1642d2906c1b921cd482e2e885f4a28b45140cb52098a1a14b28bec52f0a5a017c8be5207878e0f3c01b5105803a4412902c21505a20a52901c365070d480625d87d4a3ff376c7a884051ea547ce38b868f04d547c67a18f550aea3d728f7c23b1eb547ae26086009dc702440498ee2a3c70d6435fc5eb0d7d39b61468e6c9e4f08542944f1f8bca17fa78dc5e70bfd3c261d690749ddb00b41264ee9898e180272dc1ed07451dce3a29047216d026e04d87729caf0be43f6c6b50e9e17e23b9c4350ee60e443f64e538122025415882ab0b06476a728c4b709191e9e29187618e261aca21ac3510122025416f91e288670ba417c409b81361e0441f839186a6024404991ee871f408c859409d86d23fc204dd1e7013647ac1c883991ca1026e8f391eb050a006c0168227071e396c72991f1005a093404b8091010e02548f9857f0f4e47f478b8f1f1cae3c247768eb105721df43b0876f086610d404d809d034603e411a9074871f396c8f8802d049a02541c791f30afe47f478d877c9dc31d1482390b29ca747c472d8285012202540498cd31ca647a4770828d22823ba272dc38b072a3946142801b005a089c1268091012a1df43b787770426394478d83451cb60a2479351fda3fa084c10d87cea3fb1ecc10a8810a3f7141429151f9a3d647de8f68790a3eb025c04984e909ad47ce306801b005a458404a87770ede1e9c109827319e947c613987a6a3df079c0cc4f1b9e363ac41818f08a3db025c04991ec9dc7077c0ca4e51812202540498e511dc20a2477151ed88fa13628f5c3530122024c0ef8198a3d3006c0168226a3cf030c015813ea3cb458415951e38b020ac28f0c273069e15e48efc7230d8d477615991db803600b41165025a04a1d728ecc1df0739475e048809303c206628eac71d0eb9474e101824ea3a31044132851f13e5473e50083c113d90826104820b0b8d47360fd824ea39742041aa80a6a393))) (q (q (ReplayFast.packedGroup 6 0x1c477b8e112129384e07981a3039a448c33b4e1180761962705c3610f3935ee005811300de01b40b447e78fce068c0378073034e3b54005806d022649723f3c3ff019202f423980151af619dc3f390a300e601c47058d0f24c5382e06b90d924c6360e0398019004e458467e47e78016044c037806d0fce06740b584bb0f191f9e00a800b01ae00ec33b90a300f219d483180730c1618246c1809f050a493c6dc8e090fce390c86c8f289c1300648534db9817a451c1724d8380e601c4734825f1cfd35ee00a888381ae073200ac07300da002c0378c731c1a366c0798015110636e40d181310cc619dc6c180d31af5360e036807300de366c6c0c1a3039935ee9318d729aef02340fc8626910701cc036888302ca38ca441c113095a1f5444147b58faa0f5200ad25b00da01cc639800b02260ffc06480290032005425d83d524c6389c6b98439087638c200ac015048701b4037816a802b01b4039806f1b3613ec27e8e35093a38ca007c5a30aa9003629e825d0572036c00683ef001e0054121400b9aee1ed4039806d001635ec706400b9aee002c039806d1b02057c6c14e038afe222a6c0c7b51aee36040054d8980de01b46cc84031b4536066c4806d080636026c4c06d02be36226c0c15f1b0118ee31d80789aef38242088e031c1635dc0398ea09c171ed403992509c13380c3da800b00e63e8c0af8e989c0f15fc904470589c21c143344e03881610143da800b00e649440af8e9a9bf701bc03681a7036236326c2c0bd228e43241724d7f830e029a6bbc15f00151f161398fe28f6b002c31fc3ff1afa496a2acc4fd2469002e00584dd00de18fc6bf925b1aee10242ac8e0b1d0d15660058d77094a156431f8d7f24b610246c287b50f8a3a526c2c4dd00e2382c7484d77801635fc92d84dd00e601c46bb8e0b1d1d35de0058d7f24b61374039806f1aee382c7424d77801615646bf925b09ba01cc6bb8e0b1d2535de31f825b001635fc92d84dd1aee36126fbc5f720920be26c2c0731c163a726bfc63f00e61564005807100de35fc7d48ec71eae3e3425287c584b61f126bfc073001601c403784091d863d4c7c58d77893a1f1231fc07300da35dc92d800b0f6a18fa44ec407081a389a3dac4dd1c1518fe039806d0f691566039806d0ab218fc3dacd831b0a101c6c4463f8ab218fc20584091d4518fe0398e9d08263a822acc00b00e6156431f92528ab31374039806f00da35fc0ab84ff0b46156403880730aaa01bc0368df71b3e37943da84a5113937de24d88989aff01cc0368d779c1a38442038e148fb31f647e584131f991f6620784111fa91de63928d4d081e3502392c405081610247e7463f89ba0ffc0ab84ff246915667198d9b093a2262005c55924b635fc00587790c7e0ffc20284091aee102c7e7923b0c1a37dc03880270e4a3cf47838f77007a095c06b80790c6e41ec2d18fdf0a8648c2395c1f9046118fe2ac925b1afe002c3bc84090fb237dc20580c700e601c403792531e0e3ddc76d8f9501ae068c395825b057218fc17f8fc907160dda6fbc4fb02ae3eca6dec7610a511f661ff840508121f646bbce9f1a891f66204840b080a0ffc306923b1f9d1de62ac925b1afe002c3ec83ff018e01cc038806f09f61de47d48ed31eda3c0c6a680d703463f54208825f1f9648ec3068d771f220ae4395863f05fe3f041c590910b4d35de03980270e4a3ce401e807300e23db412f80790c6e41ec2d18fd70a7648c2312c2bf0c491c9614f87248ef3496c2ac8d7f0fb213ec037806d02e2002c209840f24b615646bf87d909f60ffc039802900323c147e68d511aee48ec30683d502461de46de8fc48ef301bc0398ed700e23dc418187789b7b0e2c849921b068135de03780731dae035c0388f7105fe1cac7c982ff00e635440388f71017a0ce417285a322820a7c7ed8f3b058e35c612b90688fcf0b2c12d8e428fb301cc7058faa8f3b1d5c85c400b8ab2496c6bf8e1300de01b427d817124b615646bf8e1307fe01cc038806d005200646bb800b080e10346f08e2707aa0f5c91d87d90b46155471c853b02461e723ecc06d00e631cc30680711bc2380c12e87d9004e1c941aa876a8fb314bc46987d90a1a158c3e9400b9aee0ffc039806d00161f9c92f92631ae610046b847e780da3a7c9318d78801701c40368de91aee01cc0368dbd1c6e0ffc74f923b0c1a022427d806f00da018c6d18dc1093e068c06987e70b46391c163844d0a86002a3f3c06d00de368c24f8e091bee381c6fd82890fcd381e01382809bef01b40378da3093e0d543c94dbd80e601b46c3ce37080238ba005c6ab0016004c1f74d77819201b40148c7724c635dc6c38e2b087210ec71d4d8780da0ffc63b92631aee00a400c83d71c824994305806d00e2379463b80731c6614f46c3901706aa1e7491c910d0bde0d026c3c06d24ca182c27d8dbd18ee02f46c38e0705ca380a6c3c07100da37940398e3301a602240378d9f0346009c15c825d1b0e0a241408df69b0f018c6c3905ca4cb01b463b80731c660ffc3068e412476100c7155263817a00648e59175a2ea4202930c3771c35497e039806d18ee31cc2008c709f4b09541214e0380e601b47014e0780e601b430683951c07382470184071c0d3a9684684329d3f00a400c85cd0b960f62709c06d1c26) (ReplayFast.packedGroup 6 0x42563b082fc9edb3db47f350938bca1872848c2cb0b4d130e26190269f3b174c7ce508f9af23e8a843c21b20d30ba417b4d79806a00846bc4fdf8a16161c2bb4fdd81de0b927ecc1ed09fd3f5e2de84d49af30ef41d88d789fa30b2c1564fcf855a423c1584fcb84aa0e124bac5d10baa25d27d9c6b7060d3eae1ac83849f530ec480784389f4b085c4654fa388a210e27cec55d0bed3e462f68620954b2a9457e4f8d876e116421c4f8b936626e44da858723813db61748fd89e7315bc2b18a189e0b0d448834f03895a462a415c35b10553c06005887c90a7002c4294efb81d2021277cc11305f13bde17482fa9de3433c2fc4eeb8bba0d9430a4edd8bae17da76ac1d101993b4e28585d30e7a3aaa103c207223d3b461b090b91d8f40a488f4ec3a1d242da760c3bd076214b2105c20b03fa14ba742ce850eb93abe8188614954b0d945524eab8e8a17da751c50d0bce1542750c6ad05ed3a7e2f2914c9d3b017c1164389886646741c44e9b8ad643fa74cc02104593a5616e82b49d2745ec10390b29d230f8c2a2457d8a16161c2be4e8f86c22e22415c82b1fcd3a1e11285329d0b1d1c85c4e7d836a0332400c00b100139a62e88ff29cab1d142fa478780161e1a434c00b10d1393e2f286209c8f06d40f84e43a1821852553c5d10bae2a9a71fc3411a6518ee06b863a9c7717748cd4e3581a644ba00ac55d00291f9e06d87e69c5f181c8f24e27811248a2704c56523dd35d60d8916286db0b041b64241858a09023ecc0eb1ae91e36048878c8e4b1c943ec4e05835a05ea701c0e3235921160f088449c0311348e44df58082027a13cc2c104f10b6e06d82da8e7f111439f473b85861cea39cc06b0e711cde01c87369ba30d9481d4dc181c6472a6dfc0e3229d1cce03387329b7701349114db9887211f41d88492800b150c0024db7811602348bd4da181820a0401a84389b3f117c7754d958246124a6c7c21b0525363625b87f49b1308543d84d8586e248aa6bec561042a232a6bdc46d0d1535de018801d045935d61cc81f087d70e9c1f540aba26605ca003c0e3015500160028006849307e41244c5980b604a22efc5df0baa176c62c488b8782300a3c9ce7d1c5e0f8601c83e08f1b01b406e90068ed741bc09942af81ba0aba3b1c47d09a91c160e0879e8c7f145401b43e181a2421a195c37b1f3a0dda15cc2b9065623dc10b88fc8657084c10a890e85732384476821b11c50a8e2c082e4848715542a8832b027d08c60109014802b174c281921d0bed00362a1922e8017002c006801500de08c4204840b1db508c6037806d1b3e101c6d1400ba4b600346bd801500160ffc118840508160a8c305824285470a8c037860d24763b42151c06f1d3e32fa121c40b09ee13f403782430546069c76e42a380de3ab2121c40b09fa01bc756840507fe090c05e806f0032472c6be8e4e8487035c304803b00de01c40e6912f0cee0a1485180791b723824121825b04c23aba121c40507fe01bc6be8ec0846301bc036800d002a3184151860d0ed61e4c6b1806f00da003427e84f71b4237ec6c6800b0082034c6d18231050a44ba118c06d001a01bc0388d91002a14f42258e091b1e09640fa82430462365416385a31b490a8e1ff923b1b110a6e3098fed0bf1090e0fa8fa4801b090c31f9119002a090c3828763054635ec0b2800b01e601c40368063004e00346dd8de31c5238140d183a70092036c15c83e120c6189c6bb81f51bea374414082850536027c6ba400d9af6005412187050546002c05e8019088a00348e5876302ca03cc1ff80c9017a01c4036847309ee12ec3c68ddf1c0238b415c84a51b6e068c06d86aa8f1b182c06380250032009c445878d09a6060c2e083551af3089c299478d822606543c6400d802a35ec121870505460ffc06480bd08e6059403684f7097600340d181b11b7d00366bc860d088a01c40368e031bbe36dc7008e2d1c5e12940064d7980da172c4458c708f5317342e484ca8ec70ffc06480bd08e612ec3b147938116022404680c700da0094013876b1aca35ac140835503051dae05e801923950f86330864d07c204c2151c705048635ec00a800b00da0ffc6c285a502ca1e4c06480bd22820a8c2638472854701b46c291471b7201b4142835505460d0417f86430ed61ea42b78d789b0b31ec2018c708f2701b46db84031b811c16121863f0e0a00542058405048635ec0b28f008e0b005420584050016090c1ff80c9017a11cc06b8029003213dc25d83d5034603cc83882a51fa1090e005811300de01b40b5800b24b613ec00a824301e61e4c0d8844b094a1c141524793802a102c2048fdc8487002c6c28015093e090c3c9925a9c2316f481342438226090a6c2c00b022601bc036816b002a0ffc06480bd08e601b427d8e3f094a1e4e0f087929af735ec1ff80c9017a4384036800b02261566037816e854b06c42528130802b005415283ff0ab1005600a800b02260ffc01480190f691f9e146809e802b0a9400a807307fe15643ec465988223502152c015001601cc3f38efb1c223be432c8e27054a01cc6758d849c4f02f400c80a88cb301cc0378eab01e601c477b803b1caa03447138647013e0a147048ef10cb24362713c0731caa03440388ef70076428c03c825f1e09384600587e7002a01cc0378eab01e6)) (q (ReplayFast.packedGroup 6 0x15de21e8576a60b048c90050c596ea17ec3a2904715ba4c4450343678226480213ed0b90e9e1b543a290470d3642cc17b89cf05da0b44862927d052a0a440d2836704f94b7e109931e84fb034c13e92df03994c061b090b31da24a0614383849ceb46243a29047262a2ad254bce750afe2a5c23e84930a5a14d40939280952f2a5c73a4fcb879211fc2494a97a61a4c144544a63a4fa26ba52ad30b14aa298c51e89a315262a5c1b085d90a16161c30a875b0eba1d7c82387110daa42cc7e585469f030d8493e4f218afe14ba736cf791cda3c6273ad3331cdf4cec2bf93009cc339847c08e7505163caa730ce61050e0a347374e619cc20a24790533f86c20d2a99ec4390a1e45f299dd3291fb94ce627a84d6a66f35e421c533584e60d22999c57f1c0e40bc92c529f817e4a7a980d3072602169a998c05f0a594a8e5f7856513e107fe2e181ff2545459e0189166a65f03cc098532d85be0ad2995c2df05060ab233ac6750cda05da994c353232d4c9e2ba827a8d631ac417b532584263c62991c32f02a60cda7c5d27d1f15420619b834098b7316c54c489f8bba227a52fca5f00ae4bfc840532186c20e1a98fd27d233a42ca807c9b905a228fa719c4031c65297e52f928882ff12140bf900f263b4a3426c500f89a6135421c817f201d4c6e8e683368eab41a43aa889ea63305f426a420784e6081a98bc5bd24c548fe2f78e0b0b8d437601d807a937b272c86e89bc9bfb37f46e4923f1e194c565a7931113bd4c4e109826aa623084c8594c5b98b609cc5c8530b94de2a4c2b389a294a3294414d4e0b85e24c2a52fd2ff063b01648404313863a0c4c2e34a5194be382c528858714a5297e52f8a60a61f04e40b553018182167a6fed3011bf94c362289270a60b11f4982530b85e600da71bc45508e5368e6d184a51c6d272e1b2836913954c2600587bca60f11cc22b85a69fdf17447f7530589b205f48ab429b8ba20a6a981c3d50a1e14ba58ccb190b0e2c5a980c26104aa376a0e8c17d03a2065a97fc355232d4bf670a8f8f04b63d6a97dc13b02d54be65ba90b315b94bde2e2832ea5eb0d841a44dfd9e8e48fc6fe52f385ea0ed2978cb4f06d22c3a76ac36506c22c32082c6bb0eb9040e08181050b8d07760ee8ed4a5df48f47a3825f1bf94bb619e832e840f42cc1b08206a5d70bac1748b04a5d31f1c2b288a6a5cf3b8485c5031a0623baa704c8af0f8e209c70488a6a5cb08ec80d52e3942a08ec62251ef8bee42e48f752e18ba630ea766c35b1d9948f612e82671bb53a16742923ca5bf1a4433952dd86aa028416e82b0a5b711ac60852d9890610e296bc019005201b403983db085d18062eb860094e729cc2578a6498232f6c2578c1097432e4c2578ba0a5ab36f417b520f8a0a483a929c21b24a54b4e2de9182a5a3131c81352cf898e4432853c21b214d4abe9578294a59b492430a44c38bce130a965c3c10ada3c9a964c4c724354b1e8bf861ca4cb40841d145ab8b56148a31fc5130c7d44661df92649e07141488c46018436180423a821b0bae0ba417b86b30d6a1c4c3a785271e0617e2962c809236944662b59118a5871a6c36852c18b32486487a85a68e1f1c3c2fd52bf8aba15ac50851238bae448a95ec5f50e1f1c3c8fd52bb8bba178c619526da04249b4066460185d21802870c21b21c14ae60ba8196a1c3438451f52b78bce410a927d24f24d24aca95acdd1206340c483452b3824613042474a5f8b0e297a958c5050af14abe3508716a55b161481552ab901247ea6bdcd7b04dd4aa611d8546a54f130490d52a5a04641a410989f2a54714b402f8226a543132490d4fef9fde17e294fc0cb08e54a761f18fd4a4871614921529ba0ce1b7a94cc4c924694a5e26e8300a52b481c29652938a5e14b4817c05f205e0f5293ad27509b146060b29180a5230b4c16680b8a51f030427a528d88b610e2945c57f24b14a262bf8534a50f007c01a83d4a34f172c28691a6a50b4a142b1856513d94a165ec856f14054a0e2eb85d316594a062888226a4ff0ba42eb8306a4fb0b441c2527b981630742578bd4a4f340542aa527788b611748494a9f8bae175454f527588b613d20cdc0930122066a939c2c51ae149c61d88438a4df048c25f8494a4db078c1cf4ef988ea16bc77c526b8afe441a934c5bd090e409a925d24b0c29499e10982f6a4cb11d424652638aae154c92fc46120293be677c8492a49f1304927525d842641a292dc50d0a612a4600a8a90a4a742e4357cff30e8a16b435745ab8b562022928c3590c61493e0918494a477130491ac33f200548be10d8217133548a62f785150b8d488e10d82171345156e2e085bd0ab548762b489dca3df174c2ea8c3a8ab7092c2ad51e58e1e17d28e5c3c1229d472623e848d0faa0ec402e83d6a11f15fc84750cf8a16433a8dbc4af185d46b61098a0ea12b42548da519b895e2b7a8c5c4bf091d461e23e805f00b6124a6bcc57f1af118c631885f6a2c70d94766514fa36e484a4c9c21b042e264a899c6fd0dc91c2e38586d2a25f161c2ec8612a2470ba439e9186a23308547f950ff8b6616d42a850e984262802870c2171349436600f824ca0a3179c82850cf87c6158c25785f90e961c7c2a250af8a06174c85750c985d217842d850c1842a26d2748c50b0b0e3a42853c217132d) (ReplayFast.packedGroup 6 0x3dca7e9c53d0a763f4a9afd11b26bb00840424aa3943a26dc10d89a2948b084c10a8af2945728ac5518213148928ae10b821514554d6e77680cc8d5300f403d41cf839e19e4354431b84a6093c18d8204a6b300e404f535781f204c29aac0f902ed4d4e1a98198a6a30824140534f895e17542b785f52092499a3e3c1a30f8d0e561ca9140a69b472426c534b893e12c29a4c41d07e94d1e1d6844507d14d1601c807aa68712ec0b984ff02d6123c19c81c5021548c600e923086970bbc1a5534180be00dc1e49302a67f0c9418c83a0a5e714ac981523180660f5a7afc03500664bca79ac051045a089c2c1852c9e1f3c3c29e8f350a3e3eea787cf0f0a3e3d7a101c2030499116622c83b707f91c1e0778689884a02122b8c53b24621a243838570a51b0ec49465133a266165299dc06700d20c2a884c58122114c7e331862908ee4cba357c4e909a916ae273845109a516a635785a90b551abe35785f6a62b16642a8530380be08ba974c05f24c64b861258226877b170426a84d9077a4a328ead1d50c2d1c0627081770cda1c028d7c1d706de0e82897c219216543ce19c81df0741027628287130e46027429150d786a2435a3aac5dd0ea942262a1853b1f5940962ee902520753f6e0da809301da42227d5c1b503053e5e1d4804b002d0e4e0dc83928c9f019432747af812a024415587ae9c8b00ec07a80d702ee2e4403d4e09836212749974dfb889648ca08cc66120ce04626d1c0e900da071c87948b5888a0eb41f348af883a449a455c0f5034205da453c1a71105229601d91ae914710b4074889989ee38da3f6c5d50fd921c637190110261216e11f8546801b11340fa800c90771b0c40548278246462a405c2eb06951fa617783068f8f035c0e590a500f51e5625f8f568ecb0f2c7ba45778d860d22001c0030261150677581052035138e7a98301894a3d62153c2eb0b61032682382eb1df216c2031c7c700c622bc8228063115e002c43890350192216c4138063115e226418080c700e601c403785e50bce22d41be88a306ca3d842528eba8193018c457800b253221c204ed2b1041a09c41564063813a229c2e992e91d5602744538019004e1c9c03180c90b020b7c1a88edf0b0a22ac285857904e20ab41589161054d0326031846d013a229c3f48d7d114a172c2bf901f0f29018e393809d25d2229c05e807300e2006442d806305ca1fa416880a91f2e3d347c98e770b0a15042bb88aa80c7027497488a70ba617dc3a786d50e961c7c42d80c90c1e411c3b2807300e201bc03680630b0238242c288ab0a16151c2a288a3047217b441d880b066e0d6430d8385070e0b5412d81c91c8a37ec6d1844b09c602e2405c5c3101642cc10682170a5e2292704c581013a4ba445385d30be217dc3a786d510b601c42d382cb1f560d047044fab9f5648aa76fc58105be169a064c09d25d2229c2e985f70e863fac45a80c900e601bc44c88ab0b3e161c8978edf094a3f6a04ec00b013a21c49708886813b01cc038855522ba161445a8ff106b24c0c413809d10754c0e039807100de4c062f78a5f0b860cda7cbc07300e23e5c7c985431e994b862b588a525b715fc969c3cb2411487e2a7824e8fcf01043f3436d83560db23c6c1c70f1937d60698df48447160c1114ee98bd20cf4774468785921a1a316c0670c5900362a187510019482e0d1932ea3df0b74066517b8a2640528a5c271055543162bf92c10d7d42a602e83d4a05f03b4854500f8976123a7efc59d019913b6276914c9fb30dcc0664f8b89763f623abc75724153a560508e949c67024c04b84d89c571c947158e331c813dde2de85bf02213abe06e80a89d0b143c1e4852c9ceb4c0c29a4e6f86c22aa262dc28b07c12f462e185bb06612e4633686388a9b15342e34b6f86a6079c0ce4a7389ba13fa52fc5ef0aad088e28882230a5d28a6105828283134bfc0c445df8a223c8221ec5df25c10ece79e8e4104ae3dda13ec283056506260c48e0707660f242bf925900be143413e822703f612b4969926287674ccc0c4429586c23abc85941898b9615fc13e84ad076606249948a2926520a540c4c27d095a15fc2e5818907671834847847d0faa0c4e0c684d883134ca40c485cb0afe39bc13e84ad14be2eb4847860d25b629cc94291ef03c21d1427f869b208e1b0c39384eb16ea09cc18983b3041a14cc2e084d902ea45ec56e43b3a166403c14843138b9640647fd83b30626140428882811ce210f42bd43b380ba06341ea83b309b10c4e0ca816b02e61334189813e831339bc982818895ff09cc1484a9989ba21e41c341898b9615fc737827d095a4ca4306908f25b62e849428a9909ba135c0c484fe95331e7474283610b0e2dba54bc1230fa909f62bf827d24b2381c54b9305205d295625d84fe84fb2a5c13e93291452295454c8a97211e465c23e88a909b2063427b87d495334a148624a55a60a29ea514cbd1153228a457f8b9118b60b44109914b262129461399311243e15e213eca97260a4ca413e829594aa2eac5b98adb06c24b7c502427da6524a1484785d10bf21d3c36a87431fd609f45558a331cea0d847c5427d8ba217e43a786d50e8a1c9c823869b14a239d498089cf05a2084c14a827d087a3f7c5b74a518ba217e43a286c314a2295c26e84d702ea292c985c2eb267d)))) (q (q (q (ReplayFast.packedGroup 6 0x1eaa04dc09b017302ec00d808508d622ca04dd21b02ce3c7a007c37b0172003c04d8345275e14e429e860f05fe024400d8095005a024c78f824f045a370c6eb8da91ad237ac0fb828b07de37741b6868504f10fbe30783170c3636441f78de6868b006c04a802d012622f446888471e92218412787d7045a205410b90b31b4e37146e19047068a097488b437b8172003c06184db11a223544238f4906f621841b0801b005a093c3eb822d1bba09646e544db8172003c04d853d09b615843ee80c3005a3d241bd824f0fc21ee43ff8ddc89b7030c01688c3118e210c7a4837b10ba0d841278ddc836749146e140b9801e026c05c81b287d303142cf802d04a2025c6f1809507d102e60168251012e025405c84db1bc60fa61f48deb0a72233205cc0b909b714f445e88d1243614f4264887b0ada1f5a05cc02b018600b412880b9027e364205cc02d04a2025c6f18445012235a40498da9012a375c307806b010e03e40d483ef1bce186c6ee82c1068a05ec33880b901aa168c6ec43ef812636a40d480971bc60eb4222802f0036129427287030dc20f9c1ff840307ae377a1f6c02d04a2030c01581b30bca234409f88a10a7a14e46c88deb094a18646f341b3805a0944061837f02f220bc46688dd109614f41b48ddc82f3479c0168251018a02542cf817903660fa429e882d11aa0da442343e99bae15d46f541b39be215d47124179805a094404b8e1d1b3a378c7b583031059003e00787bf012e024c0bc81b309b616f42e0855710b217fc45941b38f7e003c6e78179812e024c26c85bd0b82155c42c846b0bfe230c3ee856d10fd003e3df809b012e0244017801b012a024c6cd92b723ce37841f481b3001e362c6b18d931b3a05e439f8da508764e8c6cc842907ad05e61a286f10ce205e21f4c0c5018613d42f3813589ee409a007d2b723ce378429b80950126003c6da8df9068a04d436f866d236504d604b8e3d075a1114017801b07d20ffc20183d71c59003e29b8097005e006c22584a5001e04d41f783ed074e0ffc71491ed07b104d604980971b6603e437190110549003e29b809101261ce436f866d026a003c6b2834501f2381209ac7390dc61bd480884a5089606bc04a80931b5603e409a8d6b06d21392007c5370e721b8422581af00d6021c04982c110e2426c06a8dad1dda003a6f0c537012e024c70e8daf1bc2365c4388e209bc3025c70e80911ade179c017801b1b9e130c7b983d9087638626e7c0c51ae7030c27a4871835203e425288710e711ffe00d802d045a0254049836110ba1ffc3dd82171ae5366e40e88c3003602540168093109e1f7411682171b9635ce6d383451b891efe35f87bf1e3e236404b80951bde383c2cc85751c2d35ae04a80931b56364c6fc873921d638123dfc599005a420c2aa41f99ad637141468dec81371efc04d8e0d0f9e07e4719467f868a386a0fcc0c30b7a17040fc85570cfe186c832467f812636c404a8df30cfe386a42cc0c320c91f3e049809709ad19fe1a2884e83f302546f980971c6238e42ba88d88137179c2ff833d0a6e026c016824d1bc2006c6e780951be609640fc867f0c4907e604a8df303f2024c6d880911ae6030c145827924c11efe9d393af27561f3c2b0855f018600ac016824f0f7e378419e813f0f6e366c1818e1b09924a6442c47cf803600b49d287cea75f230c9d6c5610fb94eae78f85ff018a00b42f4859f04a24ea671c853b1bc14e9e3eb801b005a4e961278de104b2373e1168dcea747031490d93a1a21a167a751c0951be6025c7188e390aea236475188cc85eb00d401982f4a59b16048835081a3ca484a7a6c56b1e993a1e2c183d11d0d1f661b092cd26410e660fd921e81d718243ec80eb033616cc2dc85c9237e0e648719080848b07d412b8244a73f17242e6927aa73b175c8469068a7370d0469b522f935e2b9410a8a34a35b48bc8d68a80a72f16b417b4c13a7064e6c2e585c90b9a304c60693970b514e6e2e68ad0a73318cc39053978b9617344fe8c0d042e2b429cac5cb00a208b40fe82290c12181c6dd900105614e4e36e86f8a723172c2e68c1713fe085c56950eda1da22d29c7c1e709fd1a063408520a71b17242e68bdca71707640e384fe910f173444380cca0d7172c2e6906aa713173459653878b9617344b053838b9217349c18c12a70b10946dd53838b961734606856b13f9353e24f849d1a9d4e062f78336a6ff0bac9bec273069d4dee10b92e6a553178495453139eb63b2c1818fa0a17742ec9894fd186b63f8c1c282711fa14de605082b4a6ef17347fa5375842a47ea9b9c21b0b51443e00f910ea48f0c549134f4d842e16a278ac5830a5d1fa611d87e89bab3c549238dd49e2b3c5412d82571e593c5678a82611e994dc6032806700d6366a6f4c26304aa37a29b7c60b03314db60fd8ea6a4a7174492941e9a35e0dc491583a103d23f7a9b5c4bb09293abe0268eae945b293c516821713214da602e848ca6cf0da417783488d4f1a9c16b53658c12065a97bcf9b0a7a3d3a123c2c5048d2f3e2de92f6962f2f3c5ab8369162d0016226800487f7114c1fd46359fc60d6c31a5363a6c63ccc7c782551eb54d8e9b1826304b23d1a9b1cf2504ba3c329b0cfd90c4149261e08520a40749249014fd381da13fa7b9c4b9204d3dae7e98f6b0a72) (ReplayFast.packedGroup 6 0x182416f85810f7231ec3db85a3272a36ec3c08551056635448e984011ab6059c0a883328f73172416f84030f720d04697878118d91ee6206840307fe16d42d985b90c1216043dc8c731a9a168c0b393951b7605442a8833323a60aca3dcc3ff0f02168c3dc8c5d201610ec63a47b998fa172c2e48299054231ac633851f1f1a31d42ba8a1b0ade31423dbc5c927351ece01a80211c5d1e8606591108f37172c2e683d3197d1e26808863d08260ffc2e485cd050a1e6c3c482a10ede33ec6a2803d04ca01e426580d703b233a23cdc66120c603449ac47898b9617341e98c8c8f0b31842088cc88f030ffc170935e8efb008488d477782ce34da3b7c05920d51da62e585cd07a51cfe00983e68e731ce47998f5b04ae385239cc73904be09646e447399e1a09946ed470383b213fa378d2ef25f91a160b380b88cff287c2af89fa84c70d841b28b04836704340c140b99baa098c05c81b28ce3147c5eb452796622dd41ad8bac89cb26a44c989e484c73754131826504b2376226dc0e707db014c04242fb883a14b2007c2fb07da47b400d802b0252024c04b809126de13642e084db0a5a003c444846b10d615a444744db805e42a4235888885f70bec1f6c3ed098747b444443ed83c247da1afc5c10b7a4c5217dc091012606548fb42e59fce40a47f1429f8796204c7284277896e464a134c091012a44ea09ad2031ba1003e09a800f116508ae06280c3012e024c99c400f801e031401783fd018a00bc00790150bce40d20fcc0910056006c049812902ae066209ac00f018a00bc17d901509860ff204dc24d0aa5008e2df85c30aa1003e007809b208a47e40fc81350ede08ac08987b70f76008c06180c501764d6c3d982e905f2057c356921b1fd61adc3f08eeb2036161429d85550fad08ae3db87bb0046030c06280bb26b60244049819503921ecc174816524361f842ee89cb0f720e1c3ec86d30b0a1aec2aa901b0a761f5a09ac1f923f2099c132813524360244049815f02ca06543c287810efa3b343bb41358f9e08ac06280c3026a13d20fcc22b0bfd02e612f826704ca3c2a04dc84f017210d400787dd11b20994133809a81731f7446c800f04be019406280c3004602ec04b8091010e0254049886501724d6c418884f23ce0ddc1ad8f451dce399c7b18ebb1ec209dc13a80d1007206a407c84451e1102e643287ab0fba2364007826704be019405d80970122021c04a802d0172213c0fc82e50ff609cc7a08f7f1efa39ac7bd824f081611141d680d106be0d7429b909883f302ec048801b012a00b471781f905463fd20fcc3551ca502e63d587dd11b2003c133825f01220254016884f01720d540fc82ab0562066c2c18ea683f302ec1519377112d02e605d809505ca1fec1398f41062a3de204dc7fb15fe1a7481190b31039003e016800f013602e4134824f208a23443ee856710fe11ac0fc829f26c615fc048801b012a00b411382b1068b0d544be41f9801e026c05c904511a215fc42788d9005a093c2e5809503f209cc1a287fa84d3026c822826886f7168c7ae426984d2003c05d82e50afe172c1a2cff50f550a7e048809302c2056c1bd426991b2026c21a884f0ff609cc19c87fb0fba006c04a802d044e4c9440e40b9801e4a2c106809b0a1a297c05c82cb04664adc3ee881d04d21a2c82390b3109d02e62f78091012a15fc94591e905620d5482187aa8137003c04d80b90b9602ec2bf91f925160b9414f860c83f337cc29e8dd6817347e4007809b09b603140fc80b90bca0fb42cf83451d4502e60488093204e17fc81a815f02ca065405c44db87de160c05d801b005a021421a81f9099240d446985bb1ff63cd20fcc34103f10fbe05d91f905c907e60618377005a09444188865109e23441ad92f681370fbc04d417983f205e46b382871ad905e6144828b1b8d026e04b8091010e025404991f9013605e43b4883111b221948f3884f09b60d6c6d78df11ade38746ff8d9704ea035422281a920ed05e60bc84e51c9e486c27b883e89cb003c06284e50b3e0fa62bf85a6868b03142cf802d04a20fa49d44179801e026c1a284db02f213962bf836c82f305e41f488cc89b702540498df30cfe36c21f4c53d07d10db628685e70aae416492c4345a436393c05d84f7099238da05cc76f0f42159c3c4409b817202ec00d808509920d12007c00f01360db21f7c0c309b50db61b688c3275a0fba26dd1f906ed0fbe4688831018a030c01180bb012e02449ad87dd0aaa16142cc88df11b214141bf91f910ca479c1f78ed51dd6056c3ad8ec51e9e39e423682590876149a1f7c83111be17740488093109e47e443287d903920dee0ca87aa86db031406180230176006c016808526b640d426492990bce1794801837d02b605841b6822d1ff60dec2b08f0f0fc2272c3db437b8122024c0ca87a086db024404981950f350d16813822b812e024c2de84d88137003c04d85e90176006c04284c92081026e007809b04550bee8f688968457230c00d8095005a1f7446c82fb068a219421a8339109e08ac3fd821504e63c621a2c0c320f90bee46c87dd1186024404a884f05f621948ed834505561fec168821504e63c5a1a2c0bb012200b415182e504fa0d543d542fb909e10d43fd91fd103a0bac1a282cb15fe1a7481182fb02263b8c3d54345a1e6)) (q (ReplayFast.packedGroup 6 0x16dc2cb40298542024407f85b705c202c4059809b005202d42cbc0731f1a459426940b599f6168c6838d050b6a16cc67e8551074e469429c80b50dca01c437e91650b2e18746818611072633e2014c0910b96173402c80a707a60f6c233802903b903fe16f80ff01ae034466f90bf1901112602f83da87b30174094424187620f6a07fc0050136168c2da85b305be0a1407f85530aa201c4229802b0482108c1ec8cfb217e1cdc64643d9833e019401f83d905320a8467a8d0705863e3467f925700f50f6603a83d903f641648b0805b25f50f6614287371905090622985cb202a402c01a8021045a33ec67f8241053210ec64142419a0e173467a8f8d19fe15d45ed40ff8136168c03285cb0b9203fc03891cd049e474c6828d07006a07cc67a83d907f233f429c824087b3168c68382c3011a0a142338fa3005633fc0cf857508921a4a07fc0050136168c16f80b5217e0a5c3d983d901fe009c00c916087b30fe412f8d490f6e358468a8d211aa20bfc1d3844d0e76150c3a8425f8b9617243cd8241980227d42b58bf681ff168c04d8005016a0a5c16f90bf0f66119c21c802b033e03fc6a48c970876355a07fc0ff1a96326421d8d5881ff090407f825f1a1a321421d8d108483019429d8c851a1234449a282c324ad03fe2e68a02816b17346828d0719e614ec12f8a02800b026c2d185cb0b6a16cc2e683d3083a154405a824f1d3a34146838cfd19e60b1c12f8004816b172c2e6801f21f500ae2e5860905c2160487290e701224772012c5cb0b920b8416f801d1aee0f6405a80ff020200941a0815702360bfc0158cb5199e337c83f80d7202218f404d9345014e320a015c5cb0b9a44141ec803d05be1724012834105fe02d408d8157020203fc00e82e10d0e090401582651a911a1e06b80d1014e3202120c2df0b9200941a082ff016a040407f83d90d0e09043f0c46b27211d66132851f140109062e591d104811a1e16f85c9004a0d0417f80b502be040407f83d919b6026c66287590d51090620786a90c6e197c088ccc920fe3372015ccd9200a32fa012c0b501fe0f6416f82e10222009401590e5048201d43f081708483046c09bc46903e1044605a80ff020233542e58d7719ee0f6401885b701e2071c26a40f1997616cc2dc83311a560934685825703ea090205ac3d900ea172c6bb80f10b7217242db82df016a067c09b8111036a05a41a082ff0d0e327c65a8cdf007604bc409c0d70ddb404431e809b00f51a1e01880b50b7216dc09b8111037e16cc16f85c907b201d40da816906820cdc127853705fe0704078803d0b46026c34386370d5201fc06b826519e11a1e0cf865f0dda04bc6658cbd0d0e331a05ac0b5004a00ac87287e18b9217342338469099502d63f083d900ea172c6bb80f105be340401e87ff05fe04e40b78cc5016a04bc808863d013601fc1328d5a816b0bfc05a80af035e35c469e83151a251ffe2e48e3e8fc312b41ec8075004a00ac17087dd019a16e42db8137022206d40b547dd8b921734233846924f51dbe9c88cb5093e33f2006c5cb19ee34b469c8d33197634bc68583a7093e150c0068ae1042e30d21ecc2e107b20b7c3b747d7893e126c66347cf893a304a3dcccc11a9a353c609476f803a02142e58d77004a00ac01885b50b6617342d18425220211ac233842d0aa20334127819f026e1dbc6a48cbf1a8233ec6a28d0d0f36127c12c8a0c8edf172c6bb80f10ede1e866828cb51a0233f424f93828edf16d42d9855100961dbc3db8d611992354468a82ff00ce04bc1d381f50a8640440f280168edf147c3b7879b8f3614ec29e8d528f37345c29c8d0e8edf172c61e43d9803a172c6bb80330b9a319c63d83d908d60f6c638851f0b96173460b43d981e20b7c170801d0f1204e463082ff01361dbc63281a3025e404463d85a300ce172c6bb8c67006616d42d985c90b9a0f64638851f158e2fec4f98875041e15947cb8bf718ea402c2a8476f98f61e242e58d7718ce007401985cd0ede0f643388c708edf04e4012802b0b6616e423391bf03ba0cc40ab876e8f1317241a08c6c8f0b057c6364781834e07323b7c5b90b6e1dbc0db81b502211dbe23581f087eb16cc2dc813b066d026e16f878501360fd41ff85b50b6616e430485810b4615443b78d491a82101c2058d4518e2059c6dd81510cfe0cca3b7c3ff0ed119fe8e991cd05650fd62e483410f6e34bc696840b1ff631b204dc78507fe16d42d985c905be168c1fa83411a5a41ac7ff801f01350fd63dc87810f0a0ffc2e585c90b460fd414c82a10ede346c67d8c711a96402c1328d430aea286c2b48a2487eb1e043c283ff0cfe0fd4638467f88a60bfc3c283ff07ea402c80a8c8d1a861e2433f87b28f131ee4007872f08a61e141ff82e1229206fc3cd87890f4241fc66c467f852e1ee420985a30f0a0ffc170867f07ea352a33fc5b30c3e03440448065001e1cbc0cf85cb0b9a11243e786550d9a0f4c1548d4519f634ec27b82651a8e1a1c308867e8f9f0b241fa8d3a8f731e141ff85cb0b9a0f4c6a4478585be0a143dc807500ca103c20284111ab635443db82ff0f9e054c0af81650f0a32bc67880f30e66190c8088c9705320a846908d051f1a02340fb8f971aad1f3e3dc87bf882234da3ddc45302764054017872e8f730ffc2da85b30b72) (ReplayFast.packedGroup 6 0x317c0af8c77093e04cc33486e70b46026c7008c7c81d7003400285b30b7218242e485cd05be0a140758341066e03fc6308c5d0c86317c0fc815f18ee01cc2da85b30b461cbc87a8c7b0aa631f49c58c790a76127461840ff8b6616d417085a308a610942a9808500420fda078cc93198a190c65540eb800a16cc2dc82e105be0a141998789191232ec3218ca5009e1a22006c0050b6616e416f82a1001a03ac19987890f6e33dc6dd825908d6270a075c5b905420a6404880050b66172416f8341066e03ac39781bf270a31846358c7b18c6096419a40eba70a319a006c5a30b6616d42ab809b054200140788dbb1ff603ac216800c81e316cc2da85570b92319c63e8c7318f609642a1825f0ae2288c23592be81d71824170806d009a36ec0ad846700560744053405d81e618b2002c0ff01ae03c416f85c9068203ac18b831505fe017414c8005007a0094142809b0d5218dc31c865f20f618ac0888d71048a0b1c12b853703ea417c1108d210a7a147c6918d1d1a3611847fe41118b9a32dc399907f194233440c5859681ff03c416f85c9068203ac18a813705fe017414c8005007a338c670825720be41ec31b80fe81d704dc16f85c901e20d0417f8005007a03ac0a9815f0222339c64e8cb3035e03cc09790110c7a026c678826500fd044608880f10b920b7c075815302f632f416081a501ae00140fb808d0b7216cc1a0833700e2017401e82850136332435482650c6e18e432786910c56110c13c8221005632c428f81c1197e331c0148447198505ee06b8005022207dc04685b90b660b7c2e480f1068203ac0a9833700e2057c17f803d050a068c0c88ca702f60b0464d809b195e1aa413286370c721d04348865f0c56110c863812f0266087c110802b068603ec85b851b03821ab465684a70b61064606b800505be1724078834105fe00f4376873282230b7c2e480f1068203ac0a9815f026e0bfc02e8299000a00f465c8ca319c6204c39940eb826e0b7c2e480f106820bfc02e8299000a00f403a80250b9a06440cf816b0b2e062c08880eb04ca3482088c05d00ea172416f80f1026e001414c83410322067c0b585cd004a165c0c582ff050a07dc0f880d7022107c66738cb302b23332088c05d00ea172416f80f1026e001414c83410322067c0b585cd004a165c0c582ff007a044465e8cd7200a099469f415982b241fa088c1a500ba01d42e482df01e204dc0b585cd004a165c0c5834105fe001401e88830c7619dc13286630221067e17f8145063232746518ca71942035c1608d70832304dc16f85c901e20d0417f805d0532001403a811302d64bec037831900561f746768d1f1a26035c15f8d70826f0b7c2e480f10682017404880050b6616e4170814b026e07640c8833708d2438a0c8c5b30b9a0c541c984490f8213b48df417b83ee0bfc83f86610cce18bc8308279194e0c548aa8ca082b319843178278826f4e4400240fd8cba19f2078c0fd000a03c40f0939081e303f402e809105c20b7c07890fd036e04da078c5cd004a017407e8159000a01d417082df02de13f40f88e4703723354078801f014d05660c8859681fb001407e82651a6d03f667280d7000a017414c8d1903ee00f417082cb050a01e431b86390d2219ac3158221043e067c0ac81130316335413c81a1219a0e143689047216e0be407e817a82b301d40b981590b96173421483d2833f3aa40accd2d0a3e34da07fc09b00fd03ae6698cb919c6035c802405d813616043048005041a0acc01285cd05c20b7c14280eb01fe0564094805d0e6e172c2e68c8d0eb2325a0acc03d0c12066439b8c810b46035c64b807b04ca18f433c8159191606940e641599932325c04a85b50b6606fc397832b0aa2323c88185390fa503fe04a815902ae05040cf81b901fe078439b8c930fba221a07fc5cd0252006407f419f8b6616e41988203197632246958d0b01a20c0c93940ff837204dc87340eb81360a14075873718fd03ae04d85810c12001410682b300ea172416f828501fe0d0417f80eb033e04ec97d83f5048233c464b864319910fd6304819d033e0bfc2d1809b000a00f410680750b6a16cc17085810852108c03086870aa201ec33f863707ea197c0df811104ca1e6c477419f8b46026c2c08609000a083415980950b6a16cc2e682e10e5e154433f819f08ce439c3e0844984ca095c68a419f8b6a16cc2a885cd04be2f646b08d510a863452075c2df0b920d042d180950b6a16cc304858102ca052c0cf872f0aa219fc075825f1992356c6a8849f182503ae2e585cd08d6119c96b80ea833f06e433283f481ff1cdc6444005800a184414b87b30b96173422485cb0c22476c00280ff0136067c37285a31932113c2268c951b064592372c09b0dc9067e0028611052e1ecc07f819f0e763e8c648473b8b46326414b85b5192e321c2e591db0b6615d439d872f191e154429c91cd1192097c233802a8e7716dc0da81bb09a9067e06880050c220a5c3d985cb23b601943728c87191a168c046803f192e32647d182c319220ea403d86370dba192c8d2819f0e5e323a372c2850e6d184600282851906026c39b459780aa04a2120c5cb0b9a4e3405acbd70ad627b2014c0590b961734120400580520a8414c8cf5012203fc2d180050136341c161859719fa113405a45978122))) (q (q (ReplayFast.packedGroup 6 0x3c1c10a80db02f513e627c84e715b2244c3fa847d0faa061493884d88e57461c84b43f586a20fd2383cffb02d5005600a83bf1f3a1d14064874285570a0c1554693811a1a4a04cc4fd0d95009604c80251c950cce10283328df713743b146ed8972400a372d037060d09b6345826c8dbf1c4495446a9843611b48238697a72e148a348c139066d1a2617085528d0f071427a4683a0420aca0bdc17b05b519fe2e182f305e2481c7ba467d85d64b52333c55d0ba6427a32ec1830382134a04cc099004a3ac41468ebe8c9f02641448e6c87770eec80a420b8afe082a324c33923b102ce25886f90df61b7433b83e7016e02cc0e646438896126c1f3863ba72612c2316c3770c4118ae36f863907ce02cc03d426584ca147c03f8f6f0785184620788a7214a09222cbc0f5114915c60cc8055032d156e3f493992551153e2bc91df069115361a8832e8a970eec1fc452593f615ac5fe451b89d64c6218cc3190ad24792224c21708920bf2276d2af0a45129e0e386be88c30d540cb44498ec21492213c09708b646ea150c2a11cee398c1438e7087ef0d4c8c643f585be0e6a15fc4ed22e1062e15f818a876b11f42e887d5092612b41df9080851f0a3c88582f68727036c82e438384e64d9a1a1c36524f90cd61aa832f8b02413218cc5690a510c5e0e384f485c3170c2dd832e852f036c14b42b386a60e7a150c2a11f060a2c79642a1851a0a24791429987fe402a102c205049d087e074821e852f0af484d427b8816469213cc1a7238d097e2a5854c84b317bc125855284af0bc42ad92288493035c03d424785864c9a122c3030ed6091a104c209050508c606580bf084e08c404242438846402a120c1c3027d087e212935d1ff107e603680e7019907d60d282bb0c9507ce22b861b09ee13d20f8c3b71fed07461da91aa839f117421c80350505067e86c808483230b0c34b418b811a1caa0bdc383034a073a050c355014206720acd27d233a499a09bc48f23061e7a099c455229904be7478bc682232c5c5c7835b169103fe5a38bc906b62e2a078c0f1162a0da45aa40f186ca0d8458340eb962e0d941b08b088137098c978402b96260da45a94025804a0a2c1438e4c804b39241448eb2801b036c3a94005800a00340158c65013605940a58c7718c2304c24f849d18e631e4039802481370014636802b801a172416f802b0682339404d81630ffd026e16f85c900560d040068ce5029232ec0368c13093e12746978d35004b06ec012402b80da00342d985b9005605840b3814f19da32cc0998c13093e127419b8ceb19de071c012402b801a339401581631a6500ae0068ce500da304c0a4800d19ca16cc2dc8cbb0662127c24e81b91a5e34d4012c45f0055003600282e105be003417f8789004a013c0a1808502ba1ffc2e483411976172c2da85b30b4610943db8d391a5e154461c402585be001400682ff0f1217241a08285194a00946448df50c8e1b842d18ffb01361edc69c8d2d048210946978029874e4692012c2df0b92003417f8341000a1e241508dbb0fc233da006c025001a00142da85b305be168c01480eb0aa2094c0a8831918d903ae211812f0f761e22014c09b004a0014014842301d61c1c1208c7a81d7108c3be40298136168c012800d00e200142da85b30b72182417085810aa2473433f91d3049e094c048801f03e600a419890f501d611ac0428c7b18fa31846398c790a7212945f2402982ce057c6308c7326e2319c6358c5f008e023407987330cc2189c1d383ad18e200a463a40eb862a1ea42168c6c804b003403881c9004a16d42d985b90c1217342c080f101fe168c075816d009e04a4088870704d2154433f824f04a6062c01a83311f4643d465d8cd51a7234bc6988d3501f235d429c8d3681d7168c03885b50b6603ac09b939f08ce109401585510276094a09bc5a300e200942da82df0ffe356c09d800f00561cbc2338243234503fe0e480ff02e103c600681c9000a00942e585c905be0d0418c831501e231840b58c6f26da319c09b85cd050a0a642cb8c6b031607dc0ac8c62826f18242c08665056503c600685b50b6618242c080f10b4604dc33f812f0aa104de0ad82a11b761f8464f40f182b6172416f800d06820c5418c8285026633140788d3d00ce03cc39982990542198468f8d010c5e02340fb82c104f6011c31383a50b463e8c6ae85751aa904ce16f85c906820c642da85b30c12160460985a3025e15448e6867f1b7611ac3b7412f9fee008438340c388c2030a088c5cb21f1030e90f854f006a0ff2006c005050a003463480c31a26342c0ad814f194232dc6098643093e32149c28d0e8187059c685400d800a003406180ff02a631b207fc06f05be00143c4813b00561f7463b40c3801a050c0a78ca50392003416f814302a203ac0a78005018503ae03784ff08d2071401540c3839218241658285272233dc85f8297033a322468c80d31bea010432493870c8e1a0c82f82490ac235ec8fd400d850a003407f80c301d6059c65d864302ba059c65240eb82ce3222061c0ff001a0b7c14280c30b6616e43ff80f102b60cca061c0ff0b4616cc075806d0b720b7c3ee802b0186044419b8da30f721f5c60941118b6616d42ab87b70f364e2207fc0eb001a00142d985b905be0a143c48c6118e6317419981a30c86) (ReplayFast.packedGroup 6 0x187209bd19109a501c627484bb0e7501be274861c80db3a6c4e6406389d213fa013c4e90d5e1c0c09b401985d2044c6fb400b8016018c23593088017002c2ac88688017018c00585cd00e201b40378019072a02e200cc019004e089c00583510032009c8b08f1080df12ec03742a3a31e02a2037c00b00de01b40f68170845b160c9bb40bd86b64a047f14073832e37040ca400b8ab201cc05e833d00163c043de8801045a002c10b887304261f942c1820d10a601c4037806d10c23c5492c85c30b7621dc19b85650ba64942116c073017a200419e8f0100161ef4116887712361d1482390b3106d08b600585ef24723d3443940bd8ab2002c1c4887d10021ef405e807100da006411680b90546181410b8873091239d2302c00b0ab220841c4887d00e201b43de822d01720b2c400885322c6220490d84c110d108b6005882110020ba43de88530032009c106822d20d23b2435688770d6e178411d92e5060e22041ac85e51c9e4b4494b44498a0611222acc46b00c50e26466807380e6018a063c0d701b23bc2039c46b10d2214c0398389018e07240378071065a0d64780800b10da18142ac84ad10bd18160918786818f01bc03680c702e10e26037806d018e05c40058821039201bc036816f022601cc78085d710a601c4036880105d237dc1c4923d2611031e43484bb00c501ce0398ee900c501ce30280c71e3e0df44298f1f00e601c4005882111020d9457e85ff0bce4bdc43b4afd80e201bc98946058c0a018a429c06308d6214a57dc2611bc92bde57b8afb189a15b46004afb8ace15845fd4af793f228742af8a2295e3170c2df85c5244e155a2acc06d0ab12ba617782eb15410396072816307da1252571c5bd097a4072244c57f0982234a081c5cd0206122402d4ad98a2207ec2974acba35a48ba55fc0931cf91a863508afe850f0a1c72c4aa58c3a0dfa191c323090928fe0fd8a3f049d21d62ea8874893b2a94252849d1f812a967e1849f1f8d29ce0928490878701241e144858b8e1214539446183c21182539c483006d28fe7fd81fb00a208b42868f3487b331641ec853291570cf42f491ea80f322ac5c8807894770254803493b893a1f72464c1bf0365228646488a11275272e77085f4936b3f9c7f68eea9353069c0d88eac931743844dc8215042e28fa4b9cfb921123d6a4a5c4e709ad01e601d80d700f123562c188d50446481a276c2d1042a13b2382c4cd0e0a123a496c5bf0b86154a1a2c355068a259a495c20d2165176e25d848c868b0d541a883451272252c48a8973125a1ab449585da925b24541b390b692570d6c496892a8eb3157c3ac492d86b20d844c585ed09d218822edd0a11fd611f440581750d5e1d8c4c584dd0bb6185a372c6e5070d1b061ad86c10489246e2e985650bed23761b088dc8d27036c349491992ae15944734913868205b246fc82f055523761c390bd2171235646a852c825300cc010812891b323642b5856f1731236690e89e491ab4614112853491a3088c94a48c3918619da466c5f10681232645089189187198c3ee48a19142230c4a648c7a0320f62461c369123522f6068912091670724539424586b60d2a0d7c1af048922861b0835b1259225e7f591c08a2f06cc28b8182911f0bac444c2172555221e17592aa858b182c1de853285830b141608f428323113c0c84625a442134a07fc3410de103c607880fe869316fc2dc85c5041109061a583490fba41bc31241098212090243dc65d09b121d62eb85d11671049608e8125006d1fa60d087e8863303b418c487183423912308c03f0c2107ce0e381f290cb15ac9bd486184c237a242ec1ed268505fe018817e90b30d4c74a48278b82209a40ec81d0d7d213e12d91c4902b108c40a43cd897e0f322a5c5b50a95067e073819e84030804979484b81a24d12423c2df2211210e24d8dfa90630ce48d7443d8be210f240cc581103120be0718ea8905b1604995427d8b0209f20bfc01d02fd209e2419316903b4574960443d8ba210f240cc3512659205e2b48f38902b114c04c40df81be3aa2409c41d05511ffe06f8d7e80b7016c81e47e981a607323eec1a926ad1f5e14493588fa706fc873464581aa1912014c4030051152e2dd85c30a951f0690c913f0d7d1eee25f919282f705ec57447b98d760c1a3dbc23b0a911ece2f087e88f37093c8e685110a5d1e26703928b0efb41643b7d3490aa91dae2cc8d8487370dc41cd47598a0649223abc47d104d19261a98648879b04941e684908ea73ba409f43f786a645bc1fb47518976460a3a0c11325711cee3fa930d11511cce28192a88633115c8de4313895e4a720bdc17b09762b620bdc17b09fe0784489428d8b02405a0bdcad9122605ec27b846b051a13a40c4904d0faa11f48e48312851b0c64146921b15f90a368868af715c605ec307846b159644ac1f1846927420a342b389b489f3159c11d8f70851b172440b88190b4e409c801914721ea17a455f8aa51f8905ee26e857f0b022bc451d84e909f22b8c0bd8afb08d62b2c1e08319221a16942388af72256157c1f18fcd1f2645648878e7f26060a3479d431989722b620bdcae315fa160451d857f15e205ec18c8acb096e2b6218cc4ad15fa2b8c2ed83c121820c620bdc5db0afe2bc42c08a3b08d6169456583c1095e15a418c87571f2a)) (q (ReplayFast.packedGroup 6 0xdbc09d88310c922f4464f85a30aa212ec118911b025205a208ec0230672003c08e825708ae168c4188b75162a0d4c4af4257823a008c19c85f1001e0a6c1b783f10a261554192825703be132c64fc16d02e2321e0278efa8a27003c39784530b4e03343058c8689eb327c4e6429b8046192412bc95f023b008c19c800f023a0fc412b85a306320e8c1a9829a84af008c08e836f0672003c12b80cd10c203b417983a284af008c007811d07e217342f783390182114c2aa855104ae0c942e08513024a0a6c0ef8cac823b008c19c800f196204742d183a110622dd208ec339023a11cc36580ef0741047619c84f50496003c25f811d0e7532c6011864908ce0a6a656c16902da124c25f83ec995745149a94ca188fa327643d810109b1326600780cc992302fc94749eb80b206721f9c4af14150fc61b78b62879b0dd45b140c38b9a11f42e340238046030c1f8800f08ce11bc64941eb82b61252061c02313d6003c35f83f107e6166c0f581c501860f3498043f3801e0fcc1e6c24b023b12fc5b181c108fa13643fa87d5079a04747d443f180460fc44f54c6591d615ac4bb43f1897e1cea061c3f101864e042e283cd16711a262e6885f189913d62f7868883d713d406684c503d632421f9c3f3125a11ac18f4b6388ce11bc06649eb80461c16235868793fe15ac60b45158b02169a18fc5ef0d7e1a1c19b42f38c16169a178c9eb0ad62f2214dc9770ad2254a011c0b50e0a008c2c285990b36149418f85c505e60bc428a84dd09ea0a6c0e084ad193a12347d484d88a2b0c7c17380230b3214942e8859b0b0a02d446c8c65095a3fbc1b088a91932395c0898db8863f008c2cc85250b0a02d42e685ef001e145426e829b08fa12b418f85c68a2b008c2cc85250b0a02d42e685ef18ca12b47f7835908fa097c991431f8a2a2d8a011c705016a32842e2892d00460c7c80586bf1152117c653c4f503821362650c705016a329c22a85ef1936092c2e6800f077615442e08513024a124c65586bf06ea0c541928439019a48c41eb887b01023282655c4f503820ef2653c0b5194e11444544ca7816a17bc65385510a2610e44544ca7a01622a2632cc6501692d8e2e08513024a123a382c0b5097602d465393050e0a2d8a653c4691fa613fc00781d9019932962b78569141d328e23880cc993715542a9845f22f502d664d80b4993f15a44e945258a4a15bc64f4ca183ba04840b44c9f8ad2287a64ed369091d326e2b785691401016e02d849299332aa42b48ab087e7166c1f98554992f2b142b48ae48e5711f43954c958ad246da649c1c70199320690884631b0931460f58c50904f209c43d4465898a32042324c9189fe13ac232412b8bde11d42e085c514be0cdc1ef812b09551cae2e6872a991f0dbc0664bf5822610cc0bd49b580da2fcc0368959260a2f74036c06d136a2554498890710ca239a4dac06d13692d8e23e934c90f312ec43c49b580e2256a036c9b517ea323c5fa8b5f16c614142e8806c97eb01c45fa4c8f991e2fb24dad305136a2d645eb8ac110ca27b2647cac510ca27c24dac07117bd0d2e1b48feb214240ec26e834b105705d43b1457783ce0aca0c5c36905de17444da8fe710561d143a1874f1c76069c36186b70daa113c9b383072186036c0c543f783ce0e441fb938e86630cdc18d833080e301c49538576991b13cc72781bf0ec5322e6c7843b0af5322610a90ae990f03b458a406d80da2aa2642c2e90ccd31fe2e6901e80e331fc2bb807117e53206277870298ff31fc6408c83958a3d344f840158a06174c00a4c8180e215da63fc9550aee4c145f64bf78aca2fda300c5050c0131f638687192561009e23e802698eb13bc3104c6998d226aa637c3bf18d73be48914c6984362652632d1c911511c3e387817a98c70bd41dd432388aa188a005c00b0645040e00581029477002c51d4abf80162afa242c00b090929ce0058a7280b7002c02d41258016049246ac00b11a9234600588d08633002c18c47d380161f4a1fbc00b07ed19fe005867e884f002c213463f801618fa341c00b0d050afe00582be98bb002c84541d180160742628c00b23793136005923e9873002c8c241e9801607a2600c00b26c12fee00590c497ab002c9a04b91801647ba5c7c00b1fb12dd6005902e96ab002c7ed4b4980163f7a0eec00b03b92ce60058e0a962f002c9364b1580164992584c00b240d2bf6005920c93eb002c87348cd801646fa440c00b21c921f6005916883ab002c0ea4877801645fa439c00b22e521b6005916490d7002c89b4869801643d2430c00b2041033600580cc88cb002c2324037801600da42fc00b1fc9214e0058fe8906f160440e45778aee253a3f2c4e90d5e4b6426b45778aee1f945ea482193e60bac0ac8a6a8fcb002c2f284e923ea188496381bf0a36135c2418fa28aef2d645eb894f0aee16945ea4577929e2f745c98bdb17aa21ac27487e5243220048c78bd916362994177835b1f3a09cc2bb87448b4b002c1a991f50fca18342d2847108d23f6485a47678ece01ba400c00b0bda18841ba92c68fcb002c8fa84e90b6e16cc28d92c68f7b043c26b4787842e140c17490c91d411d863b08d7c8d430dc4324460586b2202a1cac39523f515666be821505a20e563508716871315ac2ae89f4867b002c2f6922b21ea) (ReplayFast.packedGroup 6 0x2d204dc02307aa026c178857f001e1d941e587490b8204ac61c42f1804611ac17845139f1a4c34217409b804611ac04d825687ab008c2358c650046257c1e592890eca14442bf8749044d0bc604d824a81e33fec944409b8046002c04d85130f81026e011846b0046026c96d80f08137008c235809b001e2fec343409b804611ac17883d50016307c5948ad305d227fc53a9329013605645d142f1804611ac078c00b05e20de4078800b0be208a41a08acb1e5d0bc6007800b07aa0bc4118802308ce3262289c00f0d7e13d61b98b6285e302fc06081e306fe1a0a078c00b01e2144c2b582f109ea0d6c4e44513801626f42b580f089eb276c2b58b8a87ab008c1ea92db07e711ac4af43d587aa23842b588fc87ab008c1ea856b08d625da1eac3d511da23c4471860111d10f5600588e4816b17542eb8b36804702d41f993050045062e2eb818b16c1008e1ea802325450fce1ea802312310f5605a83f3260a008c1ea43f38ac615bc01188ee83172ffc536818b173508962dd8624831709cc1748fe306b618d436286c305a6408c35d86d1216e44bc1848e13070d02d69428023844a008c05a818b06aa173476c806c8317089401180b5001e062c286858304463a1c742885f102e254a1c5cca10fa90896005818b001e2fec05a8e07251617c40c4877d0b364cdc1e8822722ce07ec413418b804601b202dc4e911921882011c0b5001e008c2c0838b00b6088c742874911a1016e01182250a6e144c2b4856f00b6149427a88d907e6062a289c54d01690e2e0118ca50716089411180b50a1a3a1c007885f2516144c0058585041a160474282230ade003c092848f095a20dc514451380161e221c5c0b5004616042e68edf0a26166c365838b21ad008e05a80230c9215fc2f8800f17f606241ab904c8c93192405a800f1f1613ac439464980461924257800f17f617c40c4896a8c93003c0118bfb0be24a2c10681890c9215bc00589c28c933db448645f995b2089a011c0b5004619fc9828c94804719fc01193050169008e64b86490bae17e43a286c30ad215bc4ce8a1b09ea008c139852523c6447a33fc5690ade23b2324c56900b518b60be84e90c5902d605a800b001e2fec945820d0c9227cc33f8b9317be2c6c56089ed11be0ba453991628cff15bc33f49f3801627f44f991890ade1d1482388de94e7097452cc6ad0d6e406a514c9c91eda26e24fecadd1eda2cc24f9c9ad1eda270241bc9bd1fdd192641b864891bf2c6c8348ac0906f02d470385f1001e2fec0c4857f06a20b7c4178a29056119fe25789fc8c934ccc05a4531895e30321c4c37901e23e7a19ec27305c90896007883683a7074c86b405b801627142b78b20804701b42b7856909ea008c4d88a1b133a0da41398ec72311008e00589bf0ad22712005c00f001619fc011857f1d0a0cf42f685cb00b6088c112885f024a2ce42e3852b22ed07fe2f68325057d016e011800b0bda19fc19e857f22ce07fc061852b00b50cf633f800b0bda008c007853107a20f2c1e48389167215fc790833d0c921444910824f02720cdc30d88a88c4b1704274862500dd07760ee819c8d23143491b83af24c519fe0058023001e1a4446f83cd0bda003c33f8bfb0c424c6c0e28b62867b003c19e85a68d23002c01185ed001e2fec7908511049e4a2446f8b09079a170c34848df8046002c0078bfb25090f1e1e483c68a63003c29885c10a1e144409284928d130bec91b45f39ff605ca1c4c50d0bde003c92d83d107920e221c5c38b0c190f1e28683d10d11002e005846b0016008c2bf800f0be63a143a483c70446234642f8817824a403a3a4c01d07a2016c32443c78be2008c0c485f30e920f1c48c405b9d0a172c007852d0b8216ec02d47498afe3a142f78e072516143497445f38be2008c0c485f325091a5611188df0a6917ce011857f2322381c286901922fa21ea1e3c56f0ac623ba18fc47108d24522095c11f0925002e18f800b004604ac196c3cb24dd04ae095824a863f002c011857f12be09661e584bf0e91092e60c856513fd04ee19c836f02760cb2095c00b00464b6c286857f241217bc9458a73041a119c007824b102e27cc0ee831f1612234412c8585025617cc5d18c1f16d60a54569412b8046002c007867f0256469a18fc11b261d04ae00580230afe48241e383cf08ce143494592db001e19fc1138ad904b2161421c8695063e135c0ba8c1f0ba246247f787450e861b0c37b812b14b20d845b44a59976a2adc5a8937f14b11a5618b869509ad29ce2108a3f246d27ce011800b25b6257a40bc57f24120f3c233928b001e19fc19c846f0a263264113836f02762b649c0424b8016008c2bf9209079e14342f7800f0cfe172c20f9237049612123a4ce85001e14b42e0851114e5002e011800b0be206241ea89528c93003c29a852f07a230e2289cf65001e0c6676f831907e90fc6288812487ab15bc2b18a10801717c401181890afe381c945805f0a1a17bc007800b1d0a0e26931824b0d11002e02f850d0bde172c007928707aa464426583af246e28fc8d3874900160c440b743258bda0dd463a402380460474235802304af4afc12b8a0e85371d8c22d8ca084af159461e423183a60d4c0be8caa823b205c1c4881717ee27ca011c00f0bde008c19c811d08d611c423481ed019a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc0898027095a005c2f892ff018e07840ca40c780464e74106928b0bae17dc3a290470866044c36180c714ea1f145b540c785d212b40119183232611d4769818b095e30c2013c02701ca242401180e5018e009c00b939d041a4a2c2f883410902175c2fb874b0e3e258c474811702dd03960138017003203948cb835508f1039601380170032008c28c919706aa175c2fb8745208e039407e925d139d045e4ae896307c6253a072c0fd1495031e063802715a5031e00b80270032008c28c80fd16d5009e01384bb004617c41a08fb4804f009c486802700320cd423d4027802e175c01185f70e8a411c2f884330226009c023c27706820392013c0270bae006401185f7002e4e74106824b2516254c4bc850b0d120efc4b585d70bee1d2c38f858b0a164e743a290470866011c17487430d6e1ba409683e307ca152420b823b018e1db43274027804e005a07ed39d0bae17dc3a290470866011c17487430d6e1b0c19e835b048a0b94382830901f207dc11080fd022d009e011939d041a175c2fb8745208e10cc08991ed22ee05fc1e88c391e41005e0118027002e0a7c272cad1095e2b042358ad2853f175c2fb8745208e17c42cf8433182e044c025882712c1012e2988bd6802f009c02589090046005c4b0404b804e0a7c56a829f0096009c23585d7004617dc3a2846d071111e6519833d15550e269078ac0853f175c00c80230bee1d149ce820d002e009c3a786d50d860a7c1aa85811fa22db2025c04b004e305a025c02700462b4c00bc5d7257a420402585f70e8a1c9c8b685050e861adc82382e908660844891933b002e11dc23c90f686c7048c4138750825b0d8c0968308804f175c01185f70e8a411c0138389260a1e2428e92008713175c01185f70e8a411c1c48a81141e497457243898bae14145658ff2853f0a7c51b833d15610a7e2eb85f70e861adc3a29047273a0a7c19e835b0e0a267214fca2d24ba274a013c5f10682175c01185f70e8a411c0138335053e0e24272851d82261c02272c46b01c90e2625685d70bee1d1423687430b3e16c427282ef095e11ac554429f80460cd414f40278be20d04011851d09764c142b48027071115a62eb85f70e8a11b43a185b10ad20bbc481451d866a25dc01183350bae17dc3a290472102147448647898976175c01185f3a29e0efc3fa44e58bae17dc3a2846d0e86167c2d882ef15590a7e4bb859f121907662f5805b80b6171a0b7c50b0f6d039625d849502de03942f940198032008c27281d90be20d0414f893e890313147da429f8afe0a7c49e8481095e2502240c4bb1f6907663c48019127d05be25d848f02e605bc24081d9027d1e2627280190f1116c62828521223216c23c4c0230bae12ec3c48113092a0efc8a789448f13175c2fb8745208e10cc48244e592860066011878909ca175c00c9305232e2ad45d08355169e295c4e5821313bd00662eb85f1065a209c00c8ab489cb008c3c487d70be2209c2729305174113962eb87d70be2209c3e085f50e8a11b482384e48f831d445d091e50f811d460f08355033a028c3a884bb242a12523e0c7c11749209e0f084c5032b244c8d08197032a13fc0e28dc1003a04fa3ebc5d70226048c7528ab48f131e245d147c1a41e2e4a3c4c5d700461f047f087891d551f063e080230bae17d40918fcb0e8a1b0c3b1817516a60bbc1a7827325fe296a3b1c47d263a1d8a3e0c0230bae17d43a2846d0f822e5c9078bba8f8339543c4d26f077e11b4909832d17751df65958a9d1e9a27022cfc5d70bee1d148238433273a1d0c35b82e92676011c2fb87450e4e14148b6914f04221cf407b83ab219646c205ed069004602f4382925d0b3d02f64d080bd13ad1d2610b90688e0b175c834863104aa49fa08fc127023e30e2380c433121d139627289e514ba497455d44e5a3f6264c2728215145d16261398587256111ee557833d1469005e025916d0a0a175c17484330422448c99d83ab01ee11ec00b43e58a1616241f285448b17142c2c5885a8d972cd49b98a408d131d1482387431df2432228ecf6d077e1474635468787f20ee424641e9867207a208ec11d15ed16fe06887d680b716fc02d417f806605fa342c07117f9042619081088cff03ec98f455b8bc2156a327c065210909961a98b16807b00f41324649835a1c0231ac35110591896165864e83eb036c0fa46018d0a4d8a2cfc35b14a515a62fd8745208e11b42828c6f2425158e7e28e23080a3efa14dcca10872032c3cf829a80b7171402d86ae8a4b21b490c44b7877e484a1f9cbdf095e305217dc2f124dd08c605f823085e3048c7fd885c84b312dc3fa847d0b560e2c1e2843884af00cc21c411b822645da088c1ed02e5026e2ea85d71669008e04d80230222160412c802308d6046c12b424b87964a220e9c5c50b7e489c496411b8136044419a809b0222160401192d308d63192088c2f101361604011800b001e11bc23381d311aa088c1258edf0222077c08d90d70b3e0dfc89881bf0a1a09347bb86888497026c0e9800b004611ac2f883410496088c2e5846b0b02002c2868e0725160bec7fd8af110a60fcc2d1825f0de227fa1f9c00b0ef9074e38280228223003c0888b8f03a50f561a8919685e30fcc01141118b02003c4408b490b4d03ae0758110825716e457840b58ba6) (ReplayFast.packedGroup 6 0xb8628785110b8247b440b41ed887a0d9c4a44047817a011c09dc36312bd011e4af843d000e008c09d85f70e861d3c7f586d5095a0b8417181ed08d6011a171c46b17410b8623583f283db412c459932082774a2421e80230bea1d3c36a8007127e25a4499813b21860b2c417914b00463b44484413b800e04e62bf85cb06ae1832003d28b000d047e1a9833921e1037e2e0811f0925001e06f8007071a465a003c0bd01be001c1b792890bbe093c5b1842b0ef9037e94580bd06723c842ef824f05c1001e05e80070d4202f400383710b9615fc94580df1e421e6c8a382e0800f17c40c4800682230e2c3ea87f507620a6a003c1110b9615fc8a880bd000e4a2c19c857f022241341c6831e800f001c2f8927b2516001c05e84ad02220ce40f6857f0bbe0b8c127813b193e31748c8813910f504462f8818901bf02f406f8007022212b4847838a8223001c05e85f1022249ec1a987d6822317c4003927b017a001c25683390fae07b43058c9f22b604e41de83d9058a3fec0884007817a001c3508007064317c40c44007a516001a18fc39d0c163c843cd82e0800f02f4003831f004615fc29a833905c60c841cb904c86433ed4243848b195a456c14f431fa5121ee49438007017a093c8cb838d05c23c82003d28b265202f406f8006855b06ec43e40df8672160c1a882ad01be14c414140078f7202f400381e9005a0c82003c007211e02f441887b722ae22a2003c5f1017a001c3dc835307360622003c0070b060d4415685df0505001e2f885df05020c7c26580071cc223e2190c37103d2093c5e78e32863f4ca42bf85cb202e172c05e83210a66170c2dd85c10f720ccc09c83210a6616ec2e585c1017a170c3dc83330a220a0428781ed07424cfc0038471063e1e440a38480863f0c7c042479180c21e4401b47d78672396a190d32906410e860f6833907410c862388320863f006c18f432187da231c05e85cb067240640f68831074205a40c183210652454c00d914908a2252a06fc351056a037c1d147b9867202f2392c5d70bee1d143618a350e4a2aba05ec7b9232e0d4c05e47b98f72247c2bf80170b96405c3eb928b0f724a0c01188e9104a23e23ebc7b912111f0615780b88f73005c2a687c10f72008c48688fb0fae175c49147d78bee41243eb4827a4ba412448d4825a11a49723ebd25d12451f0647587b9802e0f5400b8f8b08aa4cdc3dbc4bb071511ee0ed847a8f5f084c9ce43b38a22093c1d94789a1721d0c1a5c93712c20d2c492413d8bda04f2013c99f1342266401389948efb02543be4485987212123bec00f01220a8405c87ae86eb0dd4066413d86ea04f419b4481890239844cb432388ae0c8a2d0c8610b420c8a148c291258649f23a8cc7d23f51c96177937c81cb160407247058c323e9a0ecc47d044a0762380c5050a162862374c0ef08e51b2e1f184f88c3315a45ee45b18c160b1429980931871095e12b8faa8a8f186445443938a06151a131c44f072500ae2d8826300551a2628d80cc8c5b3eec2038fbc8ac718b42b1463f88063e62316c62d1c32102c7dd462d8822100c70d46159f92100c7e045f38a7614e47b045b1970a2f041ad8b428b3f177430a87b90eb9162e20c874d0be915a61e08c228a4f149c978836106ca2c0a29ed27509a911767158725113a117208cc0f302324cba298c57f0a2214ca18cc3191ec9147628e853b0a7a3eba28ecf530a723d72272d25f0edd120624088251ba6096c79544819e962bec789447b83de2d2218cc435063111e67868e6505163d0a230cc11185511763928d86882f44ac8dc909287cb3ebc7ae853d1f71049e1e8812722ed0d9e4a6893d12823a444a34363864a17b4274806f0f7a117421c87e5067b00cc0c142e58bda01ba14fc47d0ec60ec426c4269a35218fc62640278baa433a00bc017004e24a405ec0bd004e005c9828b2e817b005c59f8027804e09a400b891e804f009c05e85f125fe11ac0c484e908d209de99b87e509a616f43164269817a009c98284bb0fea088690083c90535009e01380171656009c00b80bd260a2492013c0bd002e008c11080270e8a11b490983bf0efa091625d87f484431df42f884bb06c617cc2ea8920817b005c01180bd1652248c19681231f961d8c0ba8b1f166617542fa87450d86248c5948aa1160a4dfc19a8a42817b005c0118b291246048c59985d50faa45dc25683bf21022cea013c5f70baa1b2c54f4017802e009c0bd85d7004617dc3a290470e9e1b543a186b70d8602f4530925d13d1009e00b802712ca08842eb80230bee1d14823801702f60d9c2194221804e005c4bd4027804e005c11085d7004617dc3a2904717ea118498285d7004617dc3a286c302ea091400b8b70804f005c11085d7004617dc2c0874f0daa1d14361835502f6009c00b8b808443005c11093051751088600b8bbe804f009c9ce41959b76376a0c5c50b0b0e4aa20b7c46b03110396134888126f20332013c20d1fa1006656084af15a1005e00c8027002e0394272930508d6242c257890681cb2b4c8cd8ac5065a2432023cb59095e2da200cc0470046009c00c80e501fb11ac4a784af12b9011e0118017004e006407285d70bee1d148238433022617c402340e58bae17dc3a290470866044c4af80c7895a1f5200cc5d70032008c2fb8745208e)) (q (ReplayFast.packedGroup 6 0x3e8a013c08100460274350808100460274013858105be10d442c812106e62d2476f402783da0204011809d016a026c2cc91f90b3a1614011823104ca186c09c8f4d13fe4dcc3ab80268273093c4158ad28137020405a8047004602740f691f90b3a008c1188b4904ca0d6404d40b58102011c011809d03da080c1ac91f906a602d42f58133171e078c04d82211e9a27fc2e6847d0eae04e46ca422184d205ea04dc3530136283c572822102ea40cc05e40b58102011c011809d03da02d41228acb0b51091610191f906a6008c0bd824509e22e3c134caa115a61c940ba9032848b008c1228175049f05ec3928aa0816b020405a8047004602740f6820306b247e4572822102ea09142788b8f06a640cc60b42459fae1872110c5f70e8a20ec5be4203a3f2048430f85b306a608c42d041ed8102008c2d2809c824f085c9ce409d824e020440c809d06e2484464082ad21ad0276040812703be23ac04e812683bf10d476f859d08f6435c2388b8e824f077c09381ed03be24320f6cf4d11d507ae17482eb1375077e02391f9024e0ae4040804708ca077c7c584ef10e5077e03883d307823cda093c04712ee02041b18081024e17ac2cc806e824f011c040812711da25840f582eb03da077c4b641ed94fa2a247c584bb08d601c4895831283d7293c5838b7905d2077e9a7846b00e1049e023890e813b0b7c423881904061f02040c023013a011c093808118863d3450b408183be02040f3835105be3d9486b811f21620dfc8c0938a83bf02042a6812712d1063e1c885ab0d11049e040812705be16040ef90d706b240e47f8412781020274093854d031d049e093804712ed049e0938080831f3d344744127903211c4053801f0c69027604e8aed024e02749828adc824f245c04ec0230102049c85c874b06a2160416f817b20720272093c04715ca011c0939305121d049e0238ad4810302040c7812703d6002c9b98f4d134907ae0938aed024e02040c781eb0456049c48b41eb95ba002c9b98a7a824f063c040812703d6002c929899b0016494c85c874508da219410b91fb14a507ae005925321721d142368f4d08d6265490789a0824f07b4040818f024e08840f589ae8443063c04081ed001642e43a2846d048a11ac11089aa848b049c0f5c00b03d5049e51a800b21721d14236812705f608845184127824e2632110d20f02f507b6040800b031e011c1109253132e002c92981ec844328cc005822103d742e43a2846d26ea05ea0c7c18f008e02045478af5143e084c00583391e65063e040800b008e42e43a29047031e0914127826903d60afc50741eb808e08ac0f54269848a093c0f5800b15ca20442e690b90e8a1b0c23e8231156216ac0f383530d062c540bd817f06b20c3c1398269069a05d42b841eb801642e43a2904703d5093e1278245946e23f453b8a81001642e43a286c3208e079c1a987f3149e42dc089847d0462065c2d581750c0a1a0a0c7c081008e063c1598047048a002c85c8745208e08ac5078ae5057f4c445be42b3808e02040c7824f801642e43a2904711da243c9888936848b002c85c8745208e011c0f5ca0116da4c4456a418f94ee063c54082fb11f9063e0058a8914d62a2c85c874b0e3e17447488a7c8103008c0408047049e09140c781eb133509160238081049e09145439373154e09f6781817a848b011c040824504fa093c85c874508da3c9c1df925325962b14937890c84fb011c040824f159616a451a424f941e0acc85c8745208e2b2c5729069167509160408047048a063c85c8a010e8a265c35489ae848b011c05e80818102011c127818f045642e412287450e860efc236834b057214a2127ca07044328044cb92531359020611082bf04fa12ec04082c5049e1aa448b424f8e8a093a162c4bb0102240215fc221008e0ace57a8b470f5e2a3a13ec221008e309453d937315b9093e2fb9373154d0886110822b049e42e43a2846d008e1e2479383bf0489093e1158047024e23f4115c4bb0101088602390b90e8a11b4110822b24a611ac9658ac0845742e43a290471656497456a422194ee07b67a68a3283d7494c4d7418f934a287c9b989b882733d7c09c83d682df3fec0f541279e9a23da040c12307ee020442e412183be0aca05ecc171e9a2b4a051c21719090206757815b16dd018600f8250808f4a2c003d289017a011c2f68061079e001c79085df0b82170c2e5817f1c661212023c04700c20f3c0038f210bbe170c2dd85cb02fe08ac2424061800e018419a85df06aa15fc13e80a31ce901860308007017a05bc2f6919702fe47b40938c390b62030c1e48b3880c305bc05e857f0bda001c2e5817f026618340f685b1058a006c090817d031e0334040806083db17c402384cb24f609fc2bf80231e4239d479e8f8900b2014c74183b318b639020b7c321000d011e02380bd0bda0c9409ed1f5057d04e609089ea808f001c2f8816e800f011c8f6857f000e14c4299850f063d001e0038047017a07b48f6857f027208841e883c9090e17b42e58b390b8e144461c824f027a04cc44086948443044402341ed808e07b4256811083db07b44bf8047044215fc29985c10bb50b8625d811083db001c011843d0bea1d2c38f8047049607b479082e105c50c7e092917685c717d43a286c3121a0ef40ba930b1269) (ReplayFast.packedGroup 6 0x3b9475c80ab0087010c78640ab820e03a407680bf017602ac084832903a2133480640a1a6923d4c22680ef1e8e0af42c280e91bb6038c73280390112033c050884f0c9d02860768ef501c639940778f4701d2342c0d381a50342068c7ac8f4f1dca3ae426791a1099a0ca4896814722b602849a882010c4a47c46fe89a087e31794849913f0c3d0f5e657860c817b1c2c6be409b817a026c5d189ff18362dac1b98ad28137026c05e895f2652305c036800b26e62b4a04dc09b15a508c68f98d7c8137257c9948c1712be02f414283d7001e30747a4823116520ba45b583f106b20da460f809b20550fc660d80bd043609cc88e438f95fe0e3c34e43d7817a086c60d888716d50ed60059372817b2dac1da83d707e202f43a243f1983a17dc2ea8c0a817b411c60e8ad32166083402380bc87b33d344e843d7804630721e7c5e925d90ed653a919512bd08ae5c683b515262be41158bcd14460dcc62b43b5984e17348c78986845708ac2a68c268457261c622822b184d0d26332834919024844141827f066e07140fe90d710fa2062148c36105210ece42186e30db612d21cdc45519250e5e3369354871b2a8c1c68a45244628f21c6ca1d148a2a321bfc20d008d04162ee8307020a40ea159c50d0bce41649314271a4ba0b4485d422d958608b45ca837f05662c746c2858506e209c45f28be70a1627bc1c683f514ce29445ad438d845a2e54159833916390ace4f7838d17d20acc5338271104e2f921c6c37f045a414c5ca42b3845a2e5415983d517c50e2e1b487b286ff25441168b9505662f8c0c4837f07130cfc18c437f85662f8c1168b9503123d2458e82e917d609c45f28a6717ce142c2c38b5b04e60da42a7422d85662f8c1bf8a6717a608b44a8437f97ce2d6c4f7837385a20dca159c2b3042e27ba159cb5b04e22f9428190b30d661c4c4f785610a4509c61bf82b300e22fac5f1838b0b0a2f9c1c48be90ba2008c1c68ff10bee08343a28727256209c44238b9506c22d6a1bfc2b300e22fac5f1838b0b0a299c561821b06fe2c748188b9500da41445f4437f93de2b0c1cd82b387161664561850d17d60acc5338f15041a0e5c2f783b306fe2fa21d9c39700164b9c5ad42b3872e0a141594397963a381c945820d072e088c561824d0d22179c5f483a180464e721cbcb1d071616645f585dd17ce16145338b5b07060da4721438b871627ba1c6cbe70a321414038839717d50e2e1c58ac3071a0e6e5f18be70a0a085c0388beb072e4adc5f44397804639a21c6c38b0bde143470393490aa10e2e561886f07162fec703857f25162fac02f820d071a3b7c2fc876e871b2c745ca909122c50e2e5f1834d17d20e262f3837fa5a22f821b9c21315fe442c988436f8982443218dce6f15650c462bf825f9d823e8a095c31b04be0c44095426580d6023c222909a827b29dc8748ad4818f008c1a685ef02460cd406383670a320994565847d076a146c09e898a84cb05ec7a6826486cf16a4387434d80da005a13ac27518d10d2e10d9142867b318c80a433382464daa192c057064337048ba431f817e0dda189c65f0dba1294225873f05490a46168829085f723b42af88ee85df384424842e39ea6112c7ac42e180163fc2162c11d0541037e1e580df0a590afe2bf87650f763a141f842b987962b4a159c5ef1c0e4a2c348805f25c10ac62a590570a590ab630c83d31e6d09d610b8215146109a60388b9e84cb05ec10d89a084c712e481f424190fa0ac211bc47d0a7902f605e89fe80db008c0364235806a3a620efd0b70e82202a036c07d0a3201b4090c027044a476c16f81df024213d42c082df260e41e496e406d8a3201b42a6822480db01f412782df004e0484106835900da307c2e890b91fe21e743a28743089e11b482386b723f6284c0bd8b2f05d249fc77b90af1fe614a499d8309046e08d402480f30a0e165439888930c5101b6013820d0a3211ac036824104c61d1476e8b3084c711b482391fb169641a40bd4241a1721d142369047048242cc1c4817a849f14641124245a6e6292a120c5d123962dc2112c229004d08867e285431ecd080e28190c883b3232c44b870c82370e0400b407d804601f402d820d0b5101f603e8917121224342e6805b041a42bc0ec891080fb174402d820d004642e47f987450a0a11b4823817b125214a477b83bf022645dc4b2405b80b6011c4bb805b008e046c110800b12c20d8c4c2807d217104ee70983088237009c023805b128901f63a18feb0e8a1b0c48789372616412c0ba86fa80b708840058225023617b409d805b06c625ec08884ad0bf601f43a2811308da080a09dc11b0276088208dc2250442002c0138241048a4dcc2d48211049e046c1318975229d098e00589890f461744768836111ba25c43ce8ff10c62069c26f82c30d25093e1708934848b009c11082250482002c4a68949125e174408d914e8483002c49f8f4d26e625944b489330f161e3c2e88ed106c2237413a879d1fe218c40d38262844b2424170890c80b7173449a847d044a016a08dc3bf078209044bf811b1d85090623e87f522ee394425681130fda2542110c027002d080e25b917683db0f045ec41e38ac21cca0eecae30bf9066e17782408273024c65140b580ce19fa04ec19b03b9026e2ce8264807b104401e4081867a))) (q (q (ReplayFast.packedGroup 6 0x463c157414180e6035c0a0863d0cf2133c3c08f588283035c0218e8d00763d4c083807a80e7010c7468ee501ea068433a81c91ea601cc6ed80d71dca06840e640739dca11440218039085a228c2398f59028239940268073014d05c60218e8d01ea3d5c0b891b11bb609e60298f50830b010c74680f5034219bc0bb40538762014c21587b482e3010c74680d7114e165c7ac8f51115e3d4c204887082bb07c47a9415581b643ba0a1c4510072050c55f8ef48287010c7468039034e034c0e6867718ba198c0de8eb9094a4cba0a0c0431d1a03d40d681411eae13f477a86750fd105060218e8d01ea112c24d86488203210c94d91b081db03cc1524055893612940768f56808b07140dd8eb91b023bd2021c1011ea6114c0a0901502023d4c02a8043008a0ee42468128828311ac232403f807e0922080c10100aa010c3fa410180aa3d440228039227a39940848039008a44f473283df00863d5c23281411d72127c08082e309f63bd406788c30fd105060218f5700aa3d4420081431bb6212c31b86dd10863d6426784f0820301140218f5700aa3d44200849f226a1b8c80886db0fba12d4772805b0202316202ac0431eae011423293491ea620bc73280551eaa05040aa8ddb109610f431e849b093e19e47ac8eb909f6071477a87e90f3e3b920a0d3491ea6010c7ab840901f101569a48f5300863d5c7fd8ddb08123fec6ed8045105e39949a48f53109618f433c86db00863d5c9a584b11d72126c0a08f59099e3b943f48ef48087010c02a815d21b63d420aec15d1cca042402180552015057601c80452279010e02a804500863d4424588c68087119427e8ef509ee3d640ae8ddb01ae3d4c202803f00f6010c31b4055898a1192022cd0b008a399401c8055054503e67fd8dda808b03e4772818d030a3bd40b88ddb008a3d4413c8f57091610a41ae42798126034401c93491ea6102442586390c7a418c33c81cd114e06947ac8f4f08aa1f4c43481479e8616fc7a340f9830a3bd40b88ddb008a3d443f486772146198c42583ff01f202847ab40f988ca122c27b90a91eb2051c1d78eb91ea603e4152418588ca06147728279035213ec27e8f591eae24ec1cb866082e301147a8815580720574215814302aa05c21aed19707a5011602280d101a60f846ed404588ca01147ab835d1d7205746ed84fd1dea360433b84efa14611ee8368f5a86bb0d74022c0451d7213bc23d84f19dca103c425863d0cf21fa40a08ef489df011475c81851dea10ec7aa81431bb618441f3c4cf1eb10116022849f1ea60f9c23244cd83c23bd21f3c43b1eaa073e235900a808b11940e786e3008a3d4c21d8f8d1ea9073e80886790fba360477281851de901161d38401008a210c1f388b51eb202dc2268f5509f63d7477a8e350b463d1c14481cf1e8512de5d9856117610d760a38f568263115401f8f53001e019c01c80d703461f1c8368ebd0c6e1474335864b03e63d3c066835d038246cc77240a59bb601fc42586f10e72029473240138dba197c1f3801302611196232809a890b0ba452c843282e30fb40b8447b8286376a232c4651ea211ec7aa8039024644f4240c43b1cc911ee01c845108e61e5423284ad0fe9119601c881308f610ac2458f5b0046400c23285a30de2048c479447b8072204c245847308ae11967ad90030aaa1474011822a887b10241fb44358812127c1fbd0ed10950fce9a48f5287c3055477a432990e23b9213cc1411d710746838920a81db054475c403981de038c0748f471cca376c01c884f117900e60748ddb007207449a480ec83a3376c7a9810788163d6a076cf51015710447ad40a188263d6a01cc0a101d200e428980ef01d21bc40778f4701c639940748ddb0c72418c01c80a1015616fc7a140cf899e3b92055c0c1261a36843fa8f51239e160c99e403981c639947aa80391ea602ac20e8200807302847ab86370dba00e47ae80e91bb601940718e65011203b477a80ef1e8e111445a934703ea126c29b8f4f22263d62055c0e91bb603bc7a3884f08e227c2050c0391eba03a46ed80ed1dea038c73280ef1e8e02ac0838e8d014207447aa80cf1eb2367c100c43b1ea107460778f4701c639940768ef501d2376c01c8f5d0156041c74682430141033e0768ef500723d7405580cf01d2376c31e86790c6e019413c81cb01de3d1c0748ddb01c6399416782cd07c1041e31c90630fce37d42df81071e1902ae0d381a51eb207cc7a740a19ea618f433c80391eba03a46ed806501da3bd40718e6501de3d1c06780a105c607cc8778f4e814318dc04481f51e9e07cc7ac80438626051c75c403981d2376c0718e650072033c050804323fe01ec0218f53089a08047ac80ef1e8e0af40748ddb00ca038c732808901da3bd406786370156192c0d08ee48087010c7ab80a11ea2038c732842303a108060768ef5034e038c73280e91bb6113c0778f4701423d440328e272146457c7ad41d1a016042621d8f548087033c07780e901c639940768ef501423d446ed8039081e0924021863920c63d1c2df809f020f3d0c1429178815702847a880e31cca10ec2678f54808718e483180431e8d02860778f47057a03a46ed806501c6399401c808901da3bd40678d0b26923d4c22680a11eae102412486370c7207d432590631e9e069c0d081a31eb2) (ReplayFast.packedGroup 6 0x3c75c827b019900be0208f510156010403a80431ea200440e4803901263d4c229911b005e033413d81688127010c7468049016201ec31b80531eaa111c1ef80739d7a0c4c75c80731e8e168c28e8f5a80bf02c40208f5100be376c04980ab0459024e0218e8d00823d4402480531eaa004422383ff00f618dc31e86dd0db644d47a9842309623d5a02fc0531eaa01047a883a90022017c1ff8425085a3d4c3218f5680bf017c75c80731e8e01047a880431d1a028407a8ee5012606f43978f53045a100404f40a180be3ae40398f4701423d0c161837a8143017c75c80731e8e01047a8801100863a3404a85a31eba0b247a781c30e5e3d4c080809f82a23d5a039c03905760adc15e8f4f1e863d7404a913080bf01047a880431d1a004490580451bb602a47328dbb00863a3407980531eaa111c1ff842501663d4a022d0110c7a02c4020847b1ea101060208ffb1bb63d6c20583f2808300440d380431d1a03e401d8249214a220a008c0531eaa3d6400884451ea601044578f5080833d6403980531eaa00442228f530082010c74680451bb6110c01c843b1cca21c40488ee503820332022cf5900e6014c7aa8011088a3d4c0208043084a449c02281c52256446c3018033245a3d6c5ee800b027d011602181c902d901067ab83ff224e00a47a8401180e63d5c00880a11bb601047fd8f50808301cc7ab8011005310347ad401180223d7402f8f4f034a3d640298f55011e010c74680390052376c01d80d7049202bc31e82c10cf2011451d402980223d7402f8f4f00e63d640e48043007200a404f8041058228ec0e2816c813f01cc7ac806b1ea6010c457809e8053036c014404180223d7402f8f4f034a014c7aa808f0c9619cc0aa80298b463d1a008c05f1e9e06940298f55011e010c74682c900223d440148e650082034c06880f9015f019405740d180223d440398f571eb222bc7a980cf880e3d6a057d05b049100a60088f511a160c748c7882e8023017c7a782c9034a01cc7ab80531eaa023c02183bf007e376c008806b1ea610ec7328029013f125421288668023014c7aa808f00e63d5c02f8f4f034a0b2401f8ddb00221204014c3ff1b7500460298f55011e01cc7ab805f1e9e0694164803f1bb6010c1df801101a6036c7328f47009a36fc7ad809f0db21b740148f53084a40047868535092a19c204fc0531eaa0ea40218e8d0786147c89c8f0c8023014c7aa808f034a0b2401f8ddb00863a3484d864d22d6196c3178673087639940268eaf050a05548d88f470022470c1238f42807f019420780d720b600fa02fc0730392010c0b9805f1ea23d640298f55013e3d743c68480814f03d4772409f80be3d640e3803908aa27d40398f430586014c7aa857500863d5c7a88f5b081a027c7a98425092a2f6a04fc0290a7244ca02fc0f900e63d5c02f840907e5017e06b80431d1a00ec7ac81c7007211544fa82490c72418c0538e65013e11e402f8f5a814f00e4048839a812f0b6c0fa86a280e73d640398039113101ce21483ff00a63d540398f53088a023c01c8f5108aa10b46ed8f5b001e03340e281311d7101ce01c845f09ee437a029c0971dea014c1218072812f014c228809907fe20547a980a71ea2025c0218e8d0072109c5aa90fd1eb20b8c7728eb9094a03d405782a481670a9425280af8cd21b9c89a40a780a606b422884290355014e02180531cca033c02680a7015e3d4421082a2814f02cc7ac8f571ea6126c17180431d1a029c77280f50c91033e0598f5900a639947ab84311a16376c0e780d901ae3d1c77a8f8d22723d4c20480cf03264502067c49b105e016c1d98f5081674a347a880af80863a340538ee501ea3d5c8d886570cd602cc77a8177015e06a44528eb90292376a059c0431d1a029c77280f52362196c0c240a789a2014c73284cf1eb23d5c0539319036a0abc4178ef51bb618447a840a78072014c73280b3014e00740c140b380a639942678f5908a23d5c0c38ef508720e941d883b71ea23d4c200849b016502de200864280a702dc77a80531eb2033c05b8ef500863a3407a81a1030a196c33a8170816f3d5c04b80b71bb604647a984091096051c05b843101a20f9a08cc431016e03447ac8ddb0532080205bc1f1008609e47a98f5702923ae42008f5b1ea60e9c0218e8d00d60104044803901e6127c0ae8f59037618ec91983eb016e14749978119222a28ec330866905da3d0c33d86ff03ee0f0c33384b282bb3824809884280a710c406880431eae034c0d381cd00a619dc7a886e110860572068cddb01a2073e0e78f5484f7010c74681b7037a0ca477a41cf80863a346ed803b007211440e7847307fe01ec31b86dd261a3d5c7a888431f1a3d4a0e7c4511bb649c47ab80431d1a00ec7a8840f00f618dc36e8843039e3d4a02fc0f910961cdc31b86dd00be3d1c2d18f5d261a3d5413d8f53083a0ebc22992791ffd09ee1d6827a80bf0a1402f828921a23d0a151c3b10f69080604b884b099e051e0a38ee4835b107c80541ab80e6026477a414780863a3407a86370c7219ac8318177007206b40d58f591e9e116c57e88cd028d050e75c80a90392080475c8043269205b47a988a30601050601c82a91c6e138a054c1a300863a3406981d080e73d4c01c8d0b00e605046ed88a31eb2050c732804d0152)) (q (ReplayFast.packedGroup 6 0xbdc17380c280df02045c18b5d13a215bc05880ab160a175c2fa8745208e01bc0234081815615fc742904501020102058c0b1170641140588b830156029c02040b196ba12bc5bb40ab81562e0c05888ab013502c65ae8b7d155e2c144e880af878215b410b8dbd0e9102ae55783d916f902a60548017170502a65c18565160a02a43d78a4c81532e0c03683d516f901065bf80a916fa27442b080ab25320102055c4c1015501060208aae81572c145bf89d10476486c015837904a63d9a054cb7f160a15fc0ee8b5d05622ddc1f189d104a613e2053d10d0afe381c1b6841f075e0202050d10d013f130404d408185664962037c20d20d22aba020cb5d0ace2c142f0823b25d6085c3338b8300c61ae438d830707260d64956804080c7411c3a44041960a0d640158041067e0fd2020caaf149a1d843a440338082018c90080810fca05f405085b30065010605484e90c46010403785bd0d5e06fc195408189d2114422b876680c7029c040809f00c613a42de84d301563e8a050c4e901421882055c4bb0251029e04f85bd0a36029c2de851b015347d443b40a7808213a41958622814b35442028d48813f01bc22b84e90c42027c050c1bf0271027e03784570fc9020604080a105c9020604f8080814302048fa859d18a1027e0dc804106ed02068fa84e90c42188c2de859d09a61abc0ea8256808347d4020808103b607bc066408188e2018c25d91f5008213a460085b30b4a00ca020c4e92422030406584510646115c02087bc80ab078c45d9254806713a423487e500aa1c0c274921906c611ac263803280ab02040874033803a0474019828d0452016c1c682ac80670f4c00b83410e090076235857f01320c4404f801d006621ea00ec055062215fc04c84d3003a13dc23880a509ce405426c91a1013e02844a7845d21521c1a052c65101e1028604f857f01320c4426984f7022100762bf8099013e0154238825f09a621ec64e84f7003a0214987409f8b9615fc049860d02fe4bfc02a846b08d211c40c493370132134c28d84d909ee1d4c0c688d30ca205aa04cc47d2321024e2bf85cb0c1a0d4c97f84e923ea11a4400827680ff00b400d8e53044d01ce2bf85bb2525017e998852e80b309cc14840578bb2492a02ac57f09f613f4235873b04be04da029c51d12e5013651589a7131e086c4e24049871a33da022c3270409010e0cc85711c05010655285bd031d00fe011914e807b0d84170403b85be16041a88371190248442f690d703760d241204039840a02e2017c02f21120f92014d2f71f41004e806852e8023004401f8f508023004c1ff80431d1a00bc6ed803b00223bd40298f551a160ea47ad803d1e1a00e431c884b00fe029473286f100ae00a201cc0431d1a00bc6ed80531eaa0ea47ad803d1e1a004477a803920ce10ec732909d030e029c8d840138026010480a8021007e3d440298f551a1610ec1908e648083114c009403fa692004a017cffb1ea2014c7aa8013084a36ec240401380223bd4009814900223bd46ed802f1ea6102401f8f56805f010c746803b008200bc0298f551ea60eb403580111dea023c68583f7116a18ac73286e720ce061c3208ee500fe437407a80d90c4e04547a3820f20123c3402b8dbe808300bc0088ef50026014c7aa8f53007205246ed814d1eae10f42048e65116a1b8c36d84b3213a016a017c043005e010402287d512bd01167a980411eae126c7ac801109f63bd2020c0111dea00fe0a68012805f004477a8013029a004477a8013036e014c017810b23421362017c0111dea00bc7a98f5709363d6401f8ddb081201045e780451cca0244436404580223bd400981b700a63d547a983ad088a00e4425845522ae18dc57e861b0dae47c421b40419ea63d5c24d8f5900223bd4719886c807f0044266402f80223bd40a4801380863a3475c80f300a63d547a9844500223bd4685802f1ea210ec732801323fe02cc7ac81bb09f6455c78f83251e1a4a247ad87390a3e008c50e401380863a3407980531eaa11140088ef5009a1ffc0b18ee51eae06a4200849f2362004c32b402f9d723d4c0088ef5007200bc732803f1bb610ac0228f5903620102022c4fb1c6d01060088ef5007e376c0b18f57093e010c74680531eaa4cbc33486e7019e22d201fc0531eaa00fc21a8f56807f014c7aa80111dea10a427e8141020e0fda017ceb900a63d547a9844500223bd40218e8d1a1620bc18e818703263b940d4802f1e8e3fec6ed803b01b200fc7ab84290132115c8ca85551eb6465c08e403f8812127c03d80130c6d00be4178059005336fc80440118022069c0298f5500863a340208f51009200bc014803f07fe10b42118ddb1ea6035c03d90a304c900fe01780411ea2014c7aa8011088e069c04780451cca015401f8ddb00ca13bc84d405581ae0652022c0411ea2014c084403f8052014c7aa8dbb1cca05440a140299eae01047a88011007e0114014822c807f014c7aa808f00823d440088447034e00bc01f8ddb07520ffc21286431ea5011626e805309363d4c88d83b909a500be008803900be00bc6ed804500aa4d7c7a9405580aa0042022c425085a3d4c24d8f56805f02c40218e8d00823d4402480531eaa00442238045005e0ffc03d8637012601cc7a9409387fe010c74680390846114c7ab8f5b1c12) (ReplayFast.packedGroup 6 0x1f320aac0010016033c056876b0032485c0f240898002033c00581470baa226a01dc0cf000200ec04480d10f9200cc3ef4089807602b4000806d01121f320a3c5f7000102260008089008d00ee056800100760bfc0368027028e02260118088828f0004056802704521534446403b828e02b40008027041a052400580890452022c046803b103e3a4c4284089811e02242e5846f0afe407c84e83111d01052606780ad0002021c036883310522fec48d81e4828f000406780232171033e0568745028e1a6c044808d029215340aa880f0fe2033c14941558e4e1a6c044808d22da1fdc6c78d89052505364078db71081052636188391b6e201a0a3c147003a01020a3c01d0e8a1b0c6db80a8828705ec6db8848815b04fc3a286c3015904fe0008023027700642fd4139a3f646648b640cf84261f32000c13f0002033c822877a819f00043ba80cf0f0604e43b8876d05d2022404682d104260a3a09cc13900021eb4019879682730004045808f011a1dfc3d281390b021b1c391916d0afa1e640f29259041a3a4c3ba41398002033c045808d0efe22443c14001800204ec0a186990e32007409c41438002050c3fc813b019e218c044801d118248143ed4143800222540008345065d04ee45880018002493c04d40ad906a36dc3fe4001a32a033c23584c700021ff440187e301120074407910d03ca140c2af84ed0f610006056800101163ba498288391b6e0bac36290230d76208c42b88850bc60d6c360813b0865033e067813f0283131c91a413f91ae206c09f88c122da1cb43648db7109904fe00e80ce813f027c91a4139918245b446b40cf91621e5c06791950fd6022c04680411d26084c3e44137815204dc1da806c826f005c1da80a8802328fc008411f823e02a2098d0d3056904b617b80a88253117c39a4127891a026a07ec86b073d012e013801d045100fe8ed81fe8033049c07e803f08d6006201fc12701fa17c4098812d0ba204a409380fd08d6012c01f8f4d239d04c62358460825b04a407e81270066309456e8f4d140d03f60939305095a044407e812682530074093c127095a044404d4127813612b454b411fa16e010208cc55f133d045617492b506ca493412a8104821f42cc020410b82f6008c8fd4109a4ee10e2083c17f06ad04062eb874701f3008c2fb40f58a061d2410b85610f4d03ce2b082d1042a08c205ec0bd24f903c60d7819a81cb059c0b740df86aa039206cc5e30259024e1788332808727c4473804313f6024c038404391ce07844d588e701923ba442284c7137e137406f804306a60d544ee8995256a086c06c40438086441a06fc9bf139a03240ba91a1215a327c364833f0ebe37444ee40d9803a0302064c9ab0192083406c89f8819327dc4fc802301be005c0238071018227ec28285d101a2453c3a28743077e473c4d580c91399037e4d589f9004e083406cc9cd00464b9c4fd803313e1034600590b881832d7c56389b50d0a03045cc8361104246544aa40c181820d4496689b4818326d453580c116422fe43428383254a1b12060cbd704c62fb2014c583018200a4703928b06da0ebc159402981be0f54054802906820fec06c80d1167a30c45de809b09821224953820d06f2311c24e875481a30f541fd80d904460944068809b01524bac02080df07aa00a41a084c109124a9c813820d06f2173c85986ad0d6e03c459f8b430b0e0a52078c3090f66127450440d987aa02a4014834101b2324471b40df87aa02a4014834100560366953809a81a3278c5898b970d962eba014c22304a2160c008801701a2400c78f85ff0b763c84296820d01b20de401580111f4200a459e8a11188e2ef412e916281b3107c15840d1a5c62d02067c90d232a01ba065c58702f502a604d806f066a2432037c06f15ce02a40508aea80df14dc0bd8a35135e032c562856700de15fc020827301363a141fc8adf07c63e14105828080df01bc0bd40cb82f6032c037cae500de0102065c0a915d603060ee809a80df28d413985190a1602a457589af159615846be85590ea21c3455c85850b0e1adc3848aed00de361455040b18ac235f445d818a815324340588ae7015203040588ae70ba628d40bd80230a1617dc02087450e9e09cc39386d50af216149948ab9002e48ac1ac8a62818324342f880b115ce203404d80b3015302a457240b38afe037c0c440b181622b941a6800b01622b9451a89af159602cc3b58ab905a201041ca817a816702c44d78a3515ca2bb42e8827c816320345fd8e070be2243415c818881532b2c857408184361414175827321664b14359869f0e46322a037d2a924861eca020c06f13a201040548b8301022df496d809a810302045828aaf0ad6049a054c0a1008327440408aaf16fe02a4020809a8103026c037883f01020afc5be408180de02045c183d9155d02ae106805a810317a42fe406f813602ac0408b8306fe02045c180b30156001c0378335126901be557808117062d744e880b100de02cc5bf8a4d22ce030416582d116a601bc41f8831023e07a40c18236818315bc2e985f50e8a411c52692670b5e16b417e87430dee1d2c38f868d05fe20f4135826f047201dc5bb83e309521514255844f03620172059c08117062d744e8856f016217ec3a29047155e02045c180ab0a1a011c106806f0bde)))) (q (q (q (ReplayFast.packedGroup 6 0x25e021817d04ea02c4018817702fe12e488680430a3201c4018822d07ba3dcc09185e9012d05fe0588a6500a62f6c1038b5882ef29a45f88b9700b22d72058c0430c1600c4064817f016205dc0188b2501ea41445ff417f82f602c60bb803102fe00a41c48071018209d4021905101620bac44792c50ac2222c5918a6d26221ab48508382816302c454d417f82fe010c0c08b610c1600c42b080c883034144018417f806200a4060838904ea08a419f8f3282fb182c966803082ef3d2401840c9a4d60302018c03102ee008c0be80c1069a04ec3a2846d0192042c0bd820d242603e4982805a819300c40be80c9018105f600e817782ee0304018817d02761d148238ac5008e24ac5ae417d82ee0304018813f0312254a0bbcc83006100ee46e81c9007503267a680c8813b048c04e403b86c2077a018cacd17e605dc53780310182086c5b290b3208e1b4435690a105d601c4604895902fa00ec064417d82ee29bc43f81e717ba11f428d85ab180a1a0c1ac9334806325640bb801d006206220bbc58112b20d548268bdc8223044401b408d82ce02320b9c033013504fe04c8016824b043401b41218b8a06cc17a931c811f39b404782871ce5026604c83d5006e02660908098814f2b2c0564099844a0d442c082df00b641e47e7407388fa415404c4029814e48ec0149299067e01cc2ff40a780523f7482280a7005200dc2bf90ab0b4d00a600e9045005104461ea801d002e04ec0238745041a24d482390b31219043e00e897c821b0f5400e92ff002e25f2083c5a70c3e21a430e40ad821e02a2051c4f31f21027e19a801280c7018c607833512dd018e04f8c3514fe2b8410d80a3141a018c1168c311dd2041a031c063176628341688ae100c62ecc264904524362cdc8b18c3a81472b8404f8c3502e608aa04fc09f014608aa04fca7f00c62ecc5069045166e00dc61d83430da2411c5bd931115c1018e031806da46a131c04f406395c2018c61a80ad0456018c61a806d02761d14236800b0219028e0518ae0821b47ec61b4107815e2cda056c2171419028e0518b3702761d148238007041a42cc5bd40a386fe0e82031c01d1861017e2f9822080a7026c4ef801d174a014c10b8ab480a7014c5d58063161e04ec3a2846d003a2e9402f8ba70aba232a031c053175600745d2805f174e028c55a405380a611ac5c94053803a2e944ef805f020e3ba45d38b0f04762ad410b85e10ac20a14281885500a602b40318bad00ee1a2c35c871b04d640b495482bd06d6164409f4107803a2e9452b8ab501de2eac02f8ba713be35f438b86b524ba3ba458740ef974a295c02f8ba71912277a02fc0ef1756026c00e8ba5156a2ea400b802302761d14236805f23f5040e3a2813b069903be967809a80bf085c4ef40538a06159c2f080630d721c6c8169243255100de00e80318136004e009824b23d20afc009c0ef00a600c42bf801d0b963a1498380bb08fa413402f917707a2041c61c8013006d03be02985a301de187c30e91ed0735017e74281250a223c84081852c80a716ec3b285eb0afe3a141fc852f00be179401885ed002e08ac8f6904d020e00dc0fd83411f46151c02940318afe31fc0bb83c9006216f42dd852f01331d8c7d191670cb900c60bb80990afe31fc1e485cb23f22fec3b181331f4605d48ad865d030221840be8111115200c408685a70a0214ac2c281f3008e0cc41288601209e28944db89a313b207ac8f04099879615fc04c417d87921d8c0618133021a49c432e41778afe31fc23e9177193a35e414d41739e9a283209dc00b027505c6114805a82df0914555416d93b2274c09b8990812f24f44ad8957123a04543aa84a10f0d0006000809682d7000488a405d800201720b4c00120e5058e0008296816b000405a415d800241d20aac001252105460009224829b00043554149800219520a3c0010ca5050e000905c827f000416c413988c6186c18b40b194622b3c0588ac881f30f0456040ed84361e9c83440d3894e4862068c5e52432166464d40cf88e638dc74f40b7897248d2056c23b0ace018c10b826c811f39b4312828b1e4902360748dbb1cf6021432883ed009e3ccc7d38e97015a3edc0478fad011a191c33b80b71f6a05440b189a91dfa034c3f38df5039643547c740b7874e02da047c0850042023c80a40ad810a008405691251f5902b632883ed010a013c7d38f33015a12b4200849500862b04109821714ca490406040ad91463ed2047c3ed1f4e36ec73d845108763ec2046c6e10cc6210c7da815101da3b2a045cc3d141e08ec59d408998aa00cc62040878ac23e9201dcb651f022e72000c087027e1d14449803b010e0004011808b011a11b43618089077e14842d6834f1091022623e85db115a021e01d80010046021c8b6403b807622fc00e88ac80770004011803b010f1ca43a3813a8077000401d8381002e021c04481e50116023404788c501a21d1436188911081023e94580010046023c046907906223e1a044c08f011a0222043c08f011a04fc3a286c30e4e021c0f281430113142c2bd4087827e1d14361808717f6053201dc0cf000200ec00580d102aa207c3ef88b7003a022410b813911b500ee000803b003a1f2405685d70ba20522056c0cf01f2000201dc001015a01b401d80cf018220a42eb81470ade) (ReplayFast.packedGroup 6 0x2ed2086c60f0086062203ec043176e04ec0034043976e01f43a2804280fb2edc03e805324de0efc0868bb1004611b49098bb480fb2edc0868bb100fa04ec3a2904708da2adc011805b041a1a5a086c941065a014a032c46d00ca021c03140b3813e02ca01cc03913c1019608e8bb70bce04342b68064821b085c236810c823b085c236856b021b47ec5da40399762085c0318039176e199c1748b1102761d142368086807312dc0318bb10072014c25c87f5077e112201cc11307ba014a000c00100710116000804481fb000409540f380020cf2073c0010411037600081d281b300048c740c98002145a060c001077502f600092468163000430640a780024502052c0010b8d004e3a29047014d001e041801d0136020c0528013003a001c9458e0723d2459c5ea81fb0ede01ce2cd927108e6324445440078106029400985f1000e062403940a5810617c408640838106005a050c0db0285020e112807f80020a3203cc01d023901c617483650d61019681a803080a310dc220404986ca1ab48238feb0da22a646e8400d8e9e1b543a286c32642430c00692f4808704ec00b40358d9a1bf40a4815100d20c12008c0db000b069c0a1400181b200d400280010022059c0a78d5b19921f3c6af40358002004402485cb008616cc002816102ce13fc51f80350b6a17242e684250aae08ac60b856113fd001600080110c0e182402485cb045201448b0815b000a04c40a780dd23b6058451f80430b6616e4435833700e101260218001085a012402180110002053c3f087a08093010c2128000808700046dd80010022056c02180350c1217242e6819d12cd010e0088161000100d6008800102c2010c23185cd02e60014304804900fe00d46b9404980860124089806500e200440008083029e118c2d985b910d60cdc51f80cd03824d9402d40718002020c008814f02ce001430485c9122647e407e4065804600c403280110002059c6ad4065895e304a024c01100021824303815b00460f5a021c071002200040b384fe8023010c69b80051a4a00042e689ff272209740088cf68087172c2e485cd08d600c469b83d31a5a008c2b440018b9a0124000807900c90006000804300cb000401885cb0b9217343b48c71003215a2000c06518ee000427b87a880cb17340b9800100f2019422f85b7201613dc65340798062172c2e683d30ef200042e484f7099501662a1822a8003172c2e680a100b200c4000807907a61de2032c5cb0b9a0f4c032803080f3000402c803101424d24032c0c10179000602c85cb0b9a0f4c05880590192028400085cd0b9600c42088405000a181c03285a71aa2473c12d82611a2a0e646824065800a34a2000c5c90b9a132c0528001088e3e346a1400182ca33a42348471000a349c0328d49001e099c0008d3b019a06fc66c807902be32a2052c0a50061032602c80a11abe00c42e585cd0822032206cc0050c0e169a058c0590142172c2e680b081930f4c6a340b187a600c43df8d2c814331e40508c6101621f3c63b40b198f2028463081b101620ffc211842918e631c4252844b226a1b8c808932f0f0a317a058c5c90b9a132c05885cd0b92172c1e98c710c3205cc01884ad07be032443a80230b150326005813b0e9a1062058c5cb0b9a11ac01883d3016231ea050cc6d0b9a054c0a584ff0135010e22980312222030201ac6090b92475c02d87aa800b168c01a80590062172c2e48005023a31ec07384db010a352401083f91aa210043bb8d5a800b00d402c85cb0b9243fc0218c7b00460014114838d18cd010e073935e806b032405080590b9616d42d9911b07f6114c01a80050b46154c1268fdd044a010a064c0590062172c2e683d3014b01d405880a48183104c2078d48817b35142088d5a816302c432c8c728163100c2058c708143024400d8095005a38bc1f740438c120ce402182dd1722323c0eb839c80e3173404d40598b9a0126235809a8087172c2e48229009100c60188059028202840218b9b17b201c4058803100b2010c25c80bd0b7a173c2f4848f1646044c1b284330d5a411c7f586d10c2e0e1c26e8878817b00c47b9805880e3010c01880a100e2300a058c0431592028601892cf00b301640508030812f0d9435c86d10eb6406c06c83851ba23bac16380db09be05a202ccbef0087025c02180b100b200c4883835512b502c60188071805201c2021c0c10086025c5388acf05fe02f2021c0970086030459340438086025c05880c1806e01c2058c031159e03d405840978192025c02c803114623c14064804300622acc01480c10636032c2b085d923820764925875d04aa1c441c940c9812e03240798931232a00c2079c031005203041758043010e085c40440c9806200a40608a4905d6010c13a8809010d025e04b80bd006200a406080431afa1c3438c803100520304554858902f502f601880290182010c6be87170d6a4c4458085e9017a0cec5a640bd9afa1c5c35a926705ce00c405e80f306b208cc1e74097808600c404b80b18052030204bcd7d01ea1c3435b838b155101663058031259a02c404b8ab300b2025c5184059812e05ec02180c90182085403880971552016456740c98c1649ac01840978c1600c4064817d0a3201c404b8a7102ee2c9c84386ad214202c41348c070f8a2d9a0bbd0450061)) (q (ReplayFast.packedGroup 6 0x17fc0b3833f02a61ba407180b9063e473c2b180ad02f20a84012840b009a023a056c79302322672012c179004a0a8420583031ed10256019929e812700fc01980bb019d0246019809b007e1794014801b066a11f464680c9077a135409080c280ef00fc2f281330052039c332827f0506120c23e8581003e07f403b8e4f09e6441c14e83db01be025444080cd050a1794014801b01d22d8c81386010062473c17d879280ef00fc2f280e7006609fc141809503fa01dc1f88139233e120c08484d680ef17940998b8f01c6206201fc125007e00b4051403f800e006c0558033007e1acc38988cb008f158402e403f806602a400380470e9200fa023c03300b900fe859803e8037166404986bf003647e40698b6306e217ac90c82f30a4a11541d18c9b01e60d7c05e401b8b32024c1f48515003500b6019809b066a022200dc077005a006c117800f018a02ec0488095012617ac0198473054240d4023408f9e3a397c1448f2880ef034c5b1807700623c6c05180070452024c90c80331c6e038c799856d004e09fc04740778d7e17ac90c8599015a01dc1a08315193502b61e692a10681024e01984c30d7e21a490c406581260cba02cc09300b1001e00380648157001c11540a3800e0e3204fc0070c31026600389668127001c1a24089800e25f2041c0070965020600388f280eb001c47f406f800e2b6a02ec0071429016e0038a788097001c5424047800e1fea021c007185900fe0038b0c807b001c5b9403b800e24e2013c0071345008e0038914802f001c4db4015800e2812009c00700ba001c624801d000e004c114806502f6312423580428027001c512400d8abe00c2005c10f000f001c0058047041a003409d8745208e02b2003c00b002a001c00991f9057d0056006809a802717c4006800b0026026c26180b28027005c09d87450096003600e800b8016016c0068d77046a3e8c23e887a801b00344b0400b801a002c00a801301b2008c1a98027010600ec9828b6c807704ec3a786d50e863fac3a29047001a00ec861803d2642412c7c082cf05aa113c0d387ef02d1009e6298a8f1716009c5e4402380264c14011403b801a29749888aba80470364041813b0e8a1b0c8238015001a008c0378b6d184a0034077803b15a9004e00983350135004e0098225002d009e1b98af4802b05cc09f813b0e8a411c013803f066a005201fc027027e01d401f805a80eb04fc09d87450097411c05580ac804f05cc04f811080330dd405180cc8017012c005800d11d9002e00c800d004e012c4d8807513ca003409d87450d86286c005835513a62674175827325ea00cc50f400b801a04ec3a286c3208e002c0198a1f0076274a03ac04b00df0364112404b803a009e0068a0f003204ec3a29047008e08340564019802e026400c804b0152266c4e18041142e07ac1b481010d8a4cd45094019802e003400c83d5141d006600e8082801b01bc23e834d00de01d402d8123003201bc006807500b60d54013813b0e8a1b0c823846d0016124c1df921302f6085c4f48a130066289c01d89d680eb083400cc00b00320d9a013c06f004e002c09d874508da083429483bf078200c472885230b5a411c096406f869a002c09d874508da01d410691fb00de0034361904702e6014c040835525f2042c01d8b70810301d4106800b0b52242203ac00d01b2016a037c07f001b093c04480c100de292c037809b02060d34005813b00ea01bc060805308da11ac01880810782484c006406f818e0d340058103208e11b406080b1077e45dc0898093008242dc0374093820611b41a6800b018e030404980b0818301d41a6800b020604dc35480808163484c54840758206411c28c80158be200cc03a811e801b411c17590b30ee6003453d8015018e2a52040d30515ba014c05886d30e8e04ec0408a9c81630d34519800b02761d143a1846d1fd605bc402904b218600f446e844f05a60b340d3846b028e00c437e8759241e1652009c0130275024e1df83c11b1a00c2044c51902e1020617f811a80e700c42b785670456003c00e857f103a01f4039855480fb0f2427240778bca3c6c06886bf2432166418a80bd01ba0d7c22f80c080eb00cc0378041022601dc0118173027e04ec8bb8745077e11b482386c3216601f45408c3f26fe05d403a407d8436484c5414077808201bc6248a850102019203ac29f22ed01964c1808900ea01945e340759882024c6114065943a2bcc5c48381025e4b7c54680d9130501761a280598b0202c2021c0310ada085c1e085290e2a1bac021841b082a1c5c347826f00b23cc46e6815b1b76053c74481611cba3ad477780d5093e068c0e84059806215b410b83c10a521c543758043083612b438b86b50a320f4c17e81130fa9010e28c8217006215b41e085290086019438b87130e9610242fd807d00ba1a3c13582331e6e3cb41e984c10b463cfc2aa805880bb01f410b80310ada0f04032807700ea010c28c82cb1e663cdc05c83d3221e121c24580fd1d163cfc15e844d02ca054c7798eb70346093417f805c80fb00c40328409042e15b479e40658062085c2b683c11e76010e9a48f3680732ebc55b806500724b3c02140658052010e4a0807d0e8a014c0218bb900ca027c5d84065956e01944f04043976e010c03e874508da00c40868bb1241e) (ReplayFast.packedGroup 6 0xb4c0aa815d0dea11dc270407386ca0ba40ac901b0096041435d81a70da60e1416987cb02d1008617485870b0a0084013836525ca1aec36983850596004c28a8a8a804f004c03b40218042004c03940218042009a048c38701220e12010c36505d216442c985d900261f2c008901b113e14fc04784a10e7a0082047c13501224932012c2e900720d942c885930bb2023c01285610a760c1c3e18010804b00e42ec8365011e140c17485910b2601ac034823b047a004444f809322c649341c2821d03621b4423690470e7a0be407b80248127164401c85d906ca023c2c9806b00d208ec008889f012204d40d882e9070e1b4482382f90a061cf407b807108da087411e8025804a0eac290409183460282008c6330d761d7c3698617070e00441c2406b8a060ba41b285d900960c1c08281a70d721af435d90470e3e1b4c3a48549070a01ac050408f8a060ba484380ed0d5a14ec7d9401b828a006a028c1570035002611f82bd0b3d0016281808f0422087406d809104360d9417485dd000a01a4004806b2676167c35c86bd0b0e1bcc38f82d70c8a1524352851f0dde0142002c0db000a023a048c1a705d217742278eeb0eb61d74823873d0d7610cc44f80b50cee3602047c50306ca0ba42ee92b51ba2041481291d5026a084410d821d0eb608fc0d180db208e10cc05a86a68093003c217403d807a0122015c0550135006e00d80550056026a046d00b2256134a00bc3fd1ffa11fc2464007802e001a015c8cf000d008e011802a8117008c4504089804603aa042c0231631020e9598006810317f4003407f908a001a03ed027000d01ee2f3800680f312f4003407780462f1203ac023179501ce01189e480a7008c029406f80460de2036c0231579019e0118bc280cb008c4f3406180462f2202ec4b9000d016e0118b568073008c01c404f809e0c3402640438002010a02cc00708fa12341e2910d0252116445440558982001a021c00711ea493c503403d898e001a01dd0570d0d00c61b78006805f4b3c0034029a08a001a013c0131415008e0368006803f007c0118e1b00763f02011c02f0062387a00fcfbd1c3201147dd401da21a001a00dd003000d004e01480078036001c23e8e33004e004a00ac4bf0919004e003847d0026016400d8d95077e007a009c007260a006a003c09b003a008c00a8055000e01bc009909508d6027a00ac0530002006c01e804300de0bac1b080d900b6056400a404b85d21774372401f8096001c054804104360bac00f40558282006c1a980a703ce044c234847106a6065c1c88577037e0332007c00f06de011a007c00f0035008e02c80a2801f1d5c0078007006601749828080801f011c00792db00460202007c04725b64a2c7fd8055001e01f42aa85a300c1003e023800f03f60f1c82c40618a1a297c07f4055808e4b6c94583d100fe089c0fd8072808f0184055805500ca0f2c023800680cb01840558055006e0172030c05500c2493c475856112f101860328429246a49a4014806100aa019c0008c4280cf0bfc5dd80a901161214089848e80cb01540328067001a2842033c029141d01960148037006630f2030c8ab00aa493c491405588d601e437680b71ee60f742f4924f02ae295402a801d00c2003401b89c480c3271c0198b4480ab1374964801d00aa003401b88ec80ab01545e18aef189e045450c4055806623ba027c3ff00f501361ff8082806310140184045881200c201dc40f006100de2b38030806715b4018402f880200c2016c3e30061009e01480b2804b019c0b5402380020622010c3650da2025c1c3401b8036020200fd2c50025006e04c808900ca01d400e8007042a00ec12c8031078215b433e802280333f2424f8ece802f007c82280170042006c822801f002e0084801815b1ff601b410f90270b7a12440008527006200041bc80188043087c074842d02ce0214030802e803f44340b38f1a802f005c00f846b1421007e03680e9002e411410f8ffb010a013c50884c7119e05840104017843e01b400b90451ff600a40748001003e11ac01880850ca2131c0278495004a009c00c802d17862d141b28c4e805b00c42b681ed042a3cda013c00106f100965238a39015e2a22010c4950062000427f84eb06fa149c00cc0191f923f142008fbe803f026c26080e52005005e00b831902ce48d200bc017085a006e813846b1ff6013200bd0451ff603a400080850ca236ec00f8021009e3fdc15585a3033e005c177801a802f15541bc808d02ce005c28e80ea8037067c1bc8527006200647e2855501b2045a00cc62d081a185200bc031011a059c31f8f9a80172494476823b1301000600b800b0b460002005c029006e4bfc0054001804a05cc00088ab0059000601285ed02e61cac8f6801908fa039c00d846f01c603a40008026802f05cc23e80250bda47b407380190036187c08385810afe1cac00b846f01c603a402280b9004f410c0134017804a17b40b991ed020e15fc2c0860b0c3e006405f847d0266006c01982cb03f203840228017061e02941de809d019100662f681330031009e1628026802f08a42ff873902da004c0518017071e009a026c5bd024d00fe2b08054804b00fc2f29035007e1794813803f0982025400d803f0bca105c018809100ee04cc014803307a6024c06682530452))) (q (q (ReplayFast.packedGroup 5 0x156c0048004800701bc00c807900fa16f48c5848d00360144007842b1f923b3c7118eff009a035c0d186f9009e197c001401980de007c03c804700f201f42de848d083a003c00c401f80de015403e85bd00f61234247803b001e007a00cc0191f89007e7e2801b0031005e643801e8023085c0169030800f00740138021000e2bbc50c8c4b0042019c45c8b870b1e0454227836500221b441c2838701b6024a008c4dd0bba1b0c985936702ea15cc26a8475068d001e01385dd0042005c14280070fa226cc03282e906ca2884380858f0b1a004444f901b0122023c4ea86d10d9e0a9c36184a101e1001e00b80270042001c01680d91221001e14280210c1e161403682e90e92085c35986ad0e263fac85080071112148c044805b0a1240ec0c89366802f0084013802b005e01b417480210b0a001c4448074800f00cc2358467000e005c04d402f804200b451c83430da211b434d920502f6085421f91b4805b0d9401082e90e92085c08a86ad00e2458c22786b7034e0af406d901b006a09744448594805726cc032899f210e00f450840278042009400ec01d005e00aa012cb2d08fa020c4934021805200542c3802108d62cfa010c60f00de14dc1fd8021002a161c129805f06c22c2a00bc079002e0122010c029002a14dc042401581960084013853b0a860054012805308ea14dc01c802d077e495438b86b50866044c02a848e805b11d477c8493091a1ab400d80791fd6023476b8303094240ea012c50305d2176410186810d5a0efc219811322ee014a00ac027047601a400a80210a060ba42c885930bb20d94008889f011e0244368873d09420092013c01500420ba42c88593004e0d9480d806b00961ae435d8561208e1b4c83480050709009e0298021004e003428182e90bb214dc01c802d0a921c6c390873d0c6611d41858499011a01547ea40278042140c17485d9004e016402980810b7a01e424683bf0d01016601c805300f21f5402c801b00e63f5424c8ed680e7128c24b8eda808f006c3ea40278a6e014c03c80810b7a011c246401580420ba4843821b0d661ab438986b704060d2c4658475077e14ec006901b002a014a010c587004e004c01082e90b22164c2ec807300d214fc11e8077113e0254811871d20d210cc10c8097249a12840d880fb265e44a43304097804217642c9859100e602548119069043201a429f823d00ee227c174871d01f610cc1698097026a06c4250814c812f068c05a8162812b164c2c8802100d20d94369875d070e0e146e882d30127069c0b4407786ca0ba435c86330d76411c39e875f0da641a421980f71ba20e1c1c28219034e) (ReplayFast.packedGroup 3 0x260018053001e005c2b0800d002a003c01080070bb2005c04380090e1a3fac30984dd00fd005e001800f000e23a400b80d9214d005e00180530042176414a89ce802b00a448f400f8006001c021800101ea00a459840078006001c4d6400d804208ec1b2800c800f000c003801315a90036775859f0eba16b436f40078006000456e80290a32001c001800d003a03e456b803f1539003623580a88013000c04d400580a6000e00080290006008c982808a8007004c0188003003201bc03183fb000a01749008017190e003c7118fc9008a3f12002c03900822ccc61980a915d230bc95d80150a06003402b87d9052a)) (q (ReplayFast.packedGroup 2 0xa400680110049000e0018c20801b000c501400b800630a2004c00300a6004c0148007001214dc006800b124a0ba400780011309003e0108540801b0364014800d00860024003801300022a3c0308b47047609c401b846b188500360048007001a000c00480130279003600180530042176414a801316d9) (ReplayFast.packedGroup 0 0x4c00e8007000a002400180010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27466 : (runProg 6 (evenMask 217) (s27466,get4 s27466 0) p27466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h84 h87 h90 h93 h102 h104 h107 h109 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27466 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4266 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z5151 u42 42) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z5700,Z1820,Z1820⟩,⟨(R Z3120 u128 128),Z6831,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z178 76),Z4510,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5292 u48 48),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z6042,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,(R Z7025 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z418 65),(R Z4936 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5419 u93 93),Z1355,Z1355⟩,⟨Z2507,Z6386,Z2507,Z2507⟩,⟨Z3752,(R Z7466 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u109 Z638 109),(R Z5042 u14 14),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1606,(R (R (R Z5568 u48 48) u93 93) u117 117),Z1606,Z1606⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6740,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R Z4068 u14 14) u93 93),Z7639,(R (R Z4068 u14 14) u93 93),(R (R Z4068 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R (R Z5183 u84 84) u117 117),Z887,Z887⟩,⟨Z1848,(R Z5774 u42 42),Z1848,Z1848⟩,⟨(R (R Z3260 u125 125) u128 128),Z6853,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z287,(R Z4616 u107 107),Z287,Z287⟩,⟨Z1114,(R (R Z5320 u48 48) u90 90),Z1114,Z1114⟩,⟨Z2202,Z6118,Z2202,Z2202⟩,⟨Z3534,(R Z7156 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4957 u14 14) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1379,Z5448,Z1379,Z1379⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6486 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3792,Z7508,Z3792,Z3792⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5069 u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u128 128),(R (R Z5608 u42 42) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2908 120),Z6761,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4104 u14 14),(R (R Z7739 u28 28) u116 116),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4399 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z5213 u107 107),Z938,Z938⟩,⟨(R (R (R u38 Z1947 38) u40 40) u54 54),(R Z5841 u48 48),(R (R (R u38 Z1947 38) u40 40) u54 54),(R (R (R u38 Z1947 38) u40 40) u54 54)⟩,⟨Z3359,(R Z6879 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z322 71),Z4687,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5353 u42 42) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),Z6206,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3589,Z7240,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4982 u14 14) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5492 u48 48),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2629,Z6602,Z2629,Z2629⟩,⟨Z3854,Z7567,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5092 u42 42) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1724 38),(R Z5637 u48 48),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2961 121),(R Z6791 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4150 u42 42) u84 84),Z7778,(R (R Z4150 u42 42) u84 84),(R (R Z4150 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨Z87,Z4452,Z87,Z87⟩,⟨Z982,(R Z5243 u117 117),Z982,Z982⟩,⟨(R u71 Z2022 71),Z5962,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3424,Z6955,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4904 u14 14) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R (R Z5385 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6298,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3645,Z7308,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5015 u14 14) u42 42),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1557,(R Z5527 u93 93),Z1557,Z1557⟩,⟨Z2670,(R Z6710 u116 116),Z2670,Z2670⟩,⟨(R Z3898 u14 14),Z7598,(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5118 u84 84) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1770,(R (R Z5673 u48 48) u107 107),Z1770,Z1770⟩,⟨(R u57 Z3033 57),Z6811,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4188 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4278 u90 90) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5707,Z1827,Z1827⟩,⟨(R u126 Z3206 126),(R Z6837 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4564 u42 42) u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5298,Z1079,Z1079⟩,⟨Z2171,(R Z6062 u28 28),Z2171,Z2171⟩,⟨Z3506,Z7087,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4942 u14 14) u42 42) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5426 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2516 57),Z6402,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3757,Z7489,Z3757,Z3757⟩⟩,⟨⟨Z681,(R (R Z5053 u14 14) u117 117),Z681,Z681⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5575 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2837,(R Z6746 u116 116),Z2837,Z2837⟩,⟨(R Z4076 u14 14),(R Z7683 u116 116),(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4347,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5192 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1855 104),(R Z5782 u42 42),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3321,Z6857,Z3321,Z3321⟩⟩,⟨⟨(R Z296 u102 102),(R Z4655 u48 48),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1121,(R (R Z5328 u90 90) u93 93),Z1121,Z1121⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨Z3548,Z7185,Z3548,Z3548⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4962 u14 14) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,(R (R Z5466 u42 42) u48 48),Z1386,Z1386⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6526 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3805,Z7515,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5075 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5613 u42 42) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),Z6766,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4114 u14 14),(R Z7750 u28 28),(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4407 u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5223 u93 93),Z943,Z943⟩,⟨(R u7 Z1993 7),(R (R Z5848 u48 48) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3378,Z6903,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z329 71),(R Z4694 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5358 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2288 76),(R Z6226 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3596,(R Z7254 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4987 u14 14) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5502,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2637,(R Z6622 u116 116),Z2637,Z2637⟩,⟨Z3861,Z7581,Z3861,Z3861⟩⟩,⟨⟨Z758,(R Z5101 u84 84),Z758,Z758⟩,⟨Z1746,Z5642,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4163 u48 48) u84 84),(R Z7792 u116 116),(R (R Z4163 u48 48) u84 84),(R (R Z4163 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4474 u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z991 u28 28),(R Z5251 u48 48),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5978,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1239 57),(R (R (R Z5399 u48 48) u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2430 109),Z6318,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3656,Z7332,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5020 u14 14) u42 42),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1566,(R (R (R Z5542 u42 42) u93 93) u107 107),Z1566,Z1566⟩,⟨Z2680,Z6718,Z2680,Z2680⟩,⟨Z3966,Z7605,Z3966,Z3966⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5123 u84 84) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,(R Z5678 u107 107),Z1788,Z1788⟩,⟨(R u121 Z3048 121),(R Z6816 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4292 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,(R (R Z5173 u48 48) u84 84),Z873,Z873⟩,⟨Z1834,(R (R (R Z5757 u42 42) u107 107) u117 117),Z1834,Z1834⟩,⟨Z3231,(R Z6844 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4571 u42 42),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5303 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2186,Z6078,Z2186,Z2186⟩,⟨Z3517,Z7103,Z3517,Z3517⟩⟩,⟨⟨Z436,(R (R Z4947 u14 14) u90 90),Z436,Z436⟩,⟨Z1369,(R Z5434 u107 107),Z1369,Z1369⟩,⟨(R u121 Z2542 121),Z6426,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,Z7494,Z3778,Z3778⟩⟩,⟨⟨Z689,(R (R Z5059 u84 84) u93 93),Z689,Z689⟩,⟨Z1638,(R Z5586 u93 93),Z1638,Z1638⟩,⟨Z2842,Z6751,Z2842,Z2842⟩,⟨(R (R Z4084 u14 14) u42 42),Z7714,(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5196 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5797 u48 48) u107 107),Z1871,Z1871⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z305 7),(R Z4667 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R (R Z5334 u90 90) u93 93),Z1126,Z1126⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6170,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3566,Z7203,Z3566,Z3566⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4967 u14 14) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,(R Z5472 u42 42),Z1390,Z1390⟩,⟨(R Z2610 u116 116),(R Z6546 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3821,(R Z7523 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5082 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5619 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6772,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R Z7757 u28 28) u116 116),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4419 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z5230 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5858 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3386,Z6918,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),Z4704,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R (R (R Z5373 u42 42) u90 90) u107 107),Z1193,Z1193⟩,⟨(R u109 Z2339 109),Z6242,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3615,(R Z7270 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4993 u14 14) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1541 126),(R (R Z5512 u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2660 u116 116),(R Z6646 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3866,(R Z7589 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1758,Z5652,Z1758,Z1758⟩,⟨(R u57 Z3019 57),Z6800,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4169 u84 84),(R Z7815 u116 116),(R Z4169 u84 84),(R Z4169 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4486 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5257,Z1023,Z1023⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5998,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3446,(R Z6980 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z387,(R (R (R Z4917 u14 14) u84 84) u117 117),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5404 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2441 109),(R Z6342 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3666,Z7404,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5025 u14 14) u107 107) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1586,(R (R (R Z5547 u42 42) u93 93) u117 117),Z1586,Z1586⟩,⟨(R Z2689 u56 56),Z6723,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨(R Z4055 u14 14),(R Z7616 u116 116),(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩,⟨⟨Z808,(R (R Z5131 u48 48) u84 84),Z808,Z808⟩,⟨Z1794,(R (R Z5689 u48 48) u117 117),Z1794,Z1794⟩,⟨Z3071,Z6820,Z3071,Z3071⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4300 u90 90) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,(R Z5178 u84 84),Z881,Z881⟩,⟨(R Z1843 u40 40),(R (R Z5769 u42 42) u48 48),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3254,Z6848,Z3254,Z3254⟩⟩,⟨⟨Z247,(R (R Z4594 u48 48) u107 107),Z247,Z247⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨Z2193,Z6098,Z2193,Z2193⟩,⟨Z3527,Z7145,Z3527,Z3527⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4952 u14 14) u93 93),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1375,(R Z5439 u117 117),Z1375,Z1375⟩,⟨Z2560,(R Z6454 u28 28),Z2560,Z2560⟩,⟨Z3784,(R Z7502 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5064 u84 84) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1649,Z5592,Z1649,Z1649⟩,⟨(R u120 Z2856 120),Z6756,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4099 u14 14),(R Z7733 u28 28),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4383 u42 42) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z5203 u90 90),Z924,Z924⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5809 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3352,Z6868,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z317 7),Z4673,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5345 u48 48) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2280,Z6186,Z2280,Z2280⟩,⟨Z3574,(R Z7217 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4977 u14 14) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R Z5480 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2619,(R Z6566 u28 28),Z2619,Z2619⟩,⟨Z3830,Z7548,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5087 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5624 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2953 121),Z6786,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4136 u84 84) u93 93),(R (R Z7768 u28 28) u116 116),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4434 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,(R Z5238 u107 107),Z974,Z974⟩,⟨(R u71 Z2016 71),Z5868,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3413,(R Z6949 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),(R Z4716 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5378 u42 42) u90 90) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6262,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3632,Z7287,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z585 76),(R Z5000 u14 14),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,(R (R Z5522 u42 42) u93 93),Z1553,Z1553⟩,⟨(R Z2664 u116 116),Z6670,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3881,(R Z7594 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5113 u84 84) u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1762,(R Z5667 u42 42),Z1762,Z1762⟩,⟨(R u57 Z3029 57),Z6807,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4182 u84 84),(R Z7830 u116 116),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4495,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1044,(R Z5275 u42 42),Z1044,Z1044⟩,⟨(R u57 Z2099 57),Z6018,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3472,(R Z6992 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4927 u14 14) u42 42),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5410 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2487,Z6366,Z2487,Z2487⟩,⟨Z3725,Z7437,Z3725,Z3725⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5037 u14 14) u48 48),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z5553 u93 93) u107 107),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6729 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4062 u14 14),(R Z7633 u28 28),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),(R Z5694 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6826,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4267 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5152 u42 42) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z5701,Z1821,Z1821⟩,⟨(R Z3121 u116 116),Z6832,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4554 u42 42) u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5294 u48 48) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6046,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3501,(R Z7032 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4938 u14 14) u90 90) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z5421 u42 42) u93 93),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z6390,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3753,Z7470,Z3753,Z3753⟩⟩,⟨⟨(R Z646 u93 93),(R Z5045 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,(R (R Z5570 u48 48) u93 93),Z1614,Z1614⟩,⟨(R u126 Z2816 126),Z6741,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4071 u14 14),(R Z7641 u116 116),(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4331 u42 42),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R Z5185 u84 84),Z897,Z897⟩,⟨(R u104 Z1849 104),(R Z5777 u42 42),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6854 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z290,(R Z4618 u107 107),Z290,Z290⟩,⟨Z1116,(R Z5321 u90 90),Z1116,Z1116⟩,⟨Z2204,Z6122,Z2204,Z2204⟩,⟨Z3545,(R Z7168 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4959 u14 14) u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1381,Z5449,Z1381,Z1381⟩,⟨(R (R Z2582 u54 54) u58 58),Z6490,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3800,(R Z7510 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z710 7),(R Z5071 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),(R (R Z5610 u42 42) u48 48),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6762 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R (R Z4105 u14 14) u117 117),(R Z7741 u28 28),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4400 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z5215 u48 48),Z940,Z940⟩,⟨Z1977,(R Z5842 u48 48),Z1977,Z1977⟩,⟨Z3372,Z6880,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z324 71),Z4688,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5354 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2285,Z6210,Z2285,Z2285⟩,⟨Z3591,(R Z7250 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4984 u14 14) u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1458,(R Z5493 u48 48),Z1458,Z1458⟩,⟨Z2632,Z6606,Z2632,Z2632⟩,⟨Z3858,(R Z7568 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5095 u48 48) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1736 u42 42),Z5638,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2962 121),Z6793,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4153 u84 84) u107 107),Z7779,(R (R Z4153 u84 84) u107 107),(R (R Z4153 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z88,Z4463,Z88,Z88⟩,⟨Z983,Z5245,Z983,Z983⟩,⟨(R u71 Z2023 71),Z5966,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3425,(R Z6957 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u120 Z1228 120),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2426 u48 48),Z6302,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3647,Z7309,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5016 u14 14) u42 42),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1559,(R (R Z5528 u93 93) u117 117),Z1559,Z1559⟩,⟨Z2674,Z6714,Z2674,Z2674⟩,⟨(R Z3935 u42 42),Z7599,(R Z3935 u42 42),(R Z3935 u42 42)⟩⟩,⟨⟨Z798,(R (R Z5120 u48 48) u84 84),Z798,Z798⟩,⟨Z1773,(R Z5674 u107 107),Z1773,Z1773⟩,⟨(R u57 Z3034 57),Z6812,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4286 u48 48) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5159 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R (R (R Z5754 u42 42) u48 48) u107 107),Z1828,Z1828⟩,⟨(R u126 Z3208 126),(R Z6840 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4566 u42 42),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5299 u117 117),Z1082,Z1082⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨Z3509,(R Z7093 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R Z6410 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z7490,Z3763,Z3763⟩⟩,⟨⟨Z683,(R Z5056 u14 14),Z683,Z683⟩,⟨Z1633,(R Z5576 u93 93),Z1633,Z1633⟩,⟨Z2838,Z6748,Z2838,Z2838⟩,⟨(R (R Z4081 u14 14) u42 42),(R Z7690 u28 28),(R (R Z4081 u14 14) u42 42),(R (R Z4081 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R Z5193 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1857 104),(R (R Z5784 u42 42) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3323,Z6859,Z3323,Z3323⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4658 u48 48) u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1123,(R (R (R Z5330 u42 42) u90 90) u93 93),Z1123,Z1123⟩,⟨Z2213,Z6154,Z2213,Z2213⟩,⟨Z3550,Z7195,Z3550,Z3550⟩⟩,⟨⟨Z493,(R Z4964 u14 14),Z493,Z493⟩,⟨Z1387,(R Z5467 u42 42),Z1387,Z1387⟩,⟨Z2596,(R Z6534 u28 28),Z2596,Z2596⟩,⟨Z3806,Z7518,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5076 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z5615 u42 42),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2941 57),Z6767,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4116 u14 14),(R Z7751 u28 28),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4408 u93 93) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R (R Z5225 u42 42) u93 93),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z5853 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3382,Z6905,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),(R Z4695 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5359 u90 90) u117 117),Z1182,Z1182⟩,⟨(R Z2289 u107 107),Z6230,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3608,(R (R Z7255 u28 28) u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u76 Z578 76),(R Z4989 u14 14),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5505 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2652,Z6626,Z2652,Z2652⟩,⟨Z3862,Z7584,Z3862,Z3862⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5102 u84 84) u93 93),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1752,(R Z5643 u117 117),Z1752,Z1752⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6797,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4165 u84 84),Z7799,(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4476 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z992 u28 28),Z5252,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5982,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3441,Z6971,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z5401 u48 48) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2431 109),Z6322,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3658,Z7367,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5022 u14 14) u48 48) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1572,(R (R (R Z5544 u42 42) u48 48) u93 93),Z1572,Z1572⟩,⟨Z2681,Z6719,Z2681,Z2681⟩,⟨(R (R Z4050 u14 14) u84 84),Z7612,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨(R u76 Z802 76),(R Z5126 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1789,(R Z5679 u107 107),Z1789,Z1789⟩,⟨(R u121 Z3055 121),Z6817,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4295 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,(R (R (R Z5174 u48 48) u84 84) u117 117),Z875,Z875⟩,⟨Z1838,(R (R Z5759 u42 42) u107 107),Z1838,Z1838⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4575 u42 42) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5305,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2187 u110 110),Z6086,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3519,Z7121,Z3519,Z3519⟩⟩,⟨⟨Z440,(R (R (R Z4948 u14 14) u90 90) u117 117),Z440,Z440⟩,⟨Z1370,(R Z5436 u48 48),Z1370,Z1370⟩,⟨(R u121 Z2547 121),Z6434,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,Z7497,Z3780,Z3780⟩⟩,⟨⟨Z692,(R Z5060 u84 84),Z692,Z692⟩,⟨Z1640,(R Z5588 u42 42),Z1640,Z1640⟩,⟨Z2843,Z6752,Z2843,Z2843⟩,⟨(R (R Z4086 u14 14) u107 107),(R Z7716 u116 116),(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4367,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5198 u42 42) u90 90),Z917,Z917⟩,⟨(R u38 Z1874 38),(R (R Z5801 u48 48) u107 107),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3339,Z6865,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z306 7),(R Z4668 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z5340 u90 90),Z1127,Z1127⟩,⟨(R (R Z2266 u12 12) u42 42),Z6174,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3568,Z7204,Z3568,Z3568⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4969 u14 14) u42 42) u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R (R Z5474 u48 48) u107 107),Z1391,Z1391⟩,⟨Z2611,(R Z6554 u28 28),Z2611,Z2611⟩,⟨Z3823,(R (R Z7529 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5083 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5620 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2949 121),Z6773,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7763 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4422,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5231 u93 93) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5859 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3388,Z6920,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),Z4707,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R (R (R Z5375 u42 42) u48 48) u90 90),Z1196,Z1196⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6246,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3616,Z7274,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4995 u14 14) u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),(R (R Z5514 u48 48) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2661 u116 116),Z6650,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3868,(R Z7590 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z787,(R (R Z5109 u84 84) u93 93),Z787,Z787⟩,⟨(R Z1759 u102 102),(R (R Z5663 u42 42) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z3020 57),Z6802,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4170 u84 84),Z7822,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4490,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R Z5268 u42 42) u107 107),Z1032,Z1032⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6002,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3469,(R Z6982 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4919 u14 14) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5406 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2443 109),Z6350,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3672,(R Z7409 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5027 u14 14) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1589,(R (R Z5549 u42 42) u93 93),Z1589,Z1589⟩,⟨Z2732,Z6724,Z2732,Z2732⟩,⟨(R Z4056 u14 14),Z7622,(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩,⟨⟨Z811,(R Z5132 u84 84),Z811,Z811⟩,⟨Z1797,(R Z5691 u48 48),Z1797,Z1797⟩,⟨Z3079,Z6822,Z3079,Z3079⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4307 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R Z5179 u84 84) u117 117),Z882,Z882⟩,⟨(R Z1844 u40 40),(R (R (R Z5770 u42 42) u48 48) u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3257,Z6849,Z3257,Z3257⟩⟩,⟨⟨(R u38 Z263 38),(R Z4599 u107 107),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1108,(R Z5315 u90 90),Z1108,Z1108⟩,⟨Z2194,Z6106,Z2194,Z2194⟩,⟨Z3528,(R Z7150 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z467 76),(R Z4953 u14 14),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1376,(R Z5444 u42 42),Z1376,Z1376⟩,⟨Z2564,Z6462,Z2564,Z2564⟩,⟨Z3786,Z7503,Z3786,Z3786⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5066 u48 48) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1654 u128 128),Z5593,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2857 120),Z6757,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4100 u14 14),(R Z7734 u28 28),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4394 u48 48) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5204 u90 90) u117 117),Z926,Z926⟩,⟨(R u38 Z1931 38),(R Z5810 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3353,Z6870,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),Z4675,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5346 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2281 76),(R Z6194 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3575,Z7218,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4978 u14 14) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,(R Z5488 u48 48),Z1427,Z1427⟩,⟨Z2620,Z6570,Z2620,Z2620⟩,⟨Z3833,(R Z7550 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5088 u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5632 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),Z6787,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4140 u84 84),Z7769,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4442 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R Z5240 u48 48),Z976,Z976⟩,⟨(R u71 Z2018 71),(R Z5871 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3415,Z6950,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z342 7),(R Z4719 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u56 56),(R (R Z5380 u42 42) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6278,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3633,(R Z7288 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z586 76),(R Z5001 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1554,(R (R Z5523 u93 93) u107 107),Z1554,Z1554⟩,⟨Z2665,(R Z6694 u116 116),Z2665,Z2665⟩,⟨Z3882,(R (R Z7595 u28 28) u116 116),Z3882,Z3882⟩⟩,⟨⟨Z794,(R (R Z5114 u84 84) u93 93),Z794,Z794⟩,⟨(R Z1763 u102 102),(R (R Z5668 u42 42) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3030 57),(R Z6808 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4183 u84 84),(R Z7832 u116 116),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4496,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,(R Z5276 u42 42),Z1046,Z1046⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z6022 u116 116),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3489,(R (R Z6999 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4930 u14 14) u48 48),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5413 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u104 Z2489 104),Z6370,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3727,(R Z7446 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5038 u14 14) u48 48) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5554 u93 93) u107 107),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6731,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4063 u14 14),Z7634,(R Z4063 u14 14),(R Z4063 u14 14)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5137 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),Z5696,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6827 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4273 u42 42) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5155 u42 42) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5703 u117 117),Z1822,Z1822⟩,⟨(R (R Z3123 u116 116) u128 128),Z6833,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4555 u42 42) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R Z5296 u48 48),Z1076,Z1076⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6050,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3503,Z7046,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4939 u14 14) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R (R Z5424 u48 48) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6394 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,(R Z7472 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z679,(R Z5046 u14 14),Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5571 u48 48) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z6744,Z2825,Z2825⟩,⟨(R Z4072 u14 14),(R Z7671 u116 116),(R Z4072 u14 14),(R Z4072 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4334 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R Z5188 u84 84) u117 117),Z909,Z909⟩,⟨(R u104 Z1851 104),(R Z5778 u42 42),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3318,Z6855,Z3318,Z3318⟩⟩,⟨⟨Z294,(R Z4650 u48 48),Z294,Z294⟩,⟨Z1118,(R (R Z5323 u90 90) u117 117),Z1118,Z1118⟩,⟨Z2207,(R Z6130 u28 28),Z2207,Z2207⟩,⟨Z3546,(R Z7170 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z481 76),(R Z4960 u14 14),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,(R Z5450 u117 117),Z1384,Z1384⟩,⟨(R Z2584 u58 58),(R Z6494 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3801,(R Z7512 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z713 7),(R Z5072 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5611 u42 42),Z1659,Z1659⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6763,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R (R Z4107 u14 14) u117 117),(R Z7745 u28 28),(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4403 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z5216,Z941,Z941⟩,⟨(R u7 Z1990 7),(R Z5845 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3373,(R Z6881 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z326 71),Z4691,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z5356 u48 48) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2286 76),Z6218,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3593,(R Z7251 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z575 76),(R Z4985 u14 14),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨Z2634,Z6614,Z2634,Z2634⟩,⟨Z3859,Z7569,Z3859,Z3859⟩⟩,⟨⟨(R u71 Z749 71),(R Z5096 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R Z5639 u117 117),Z1740,Z1740⟩,⟨(R u121 Z2963 121),Z6794,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7780 u116 116),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4464,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z5248 u42 42),Z986,Z986⟩,⟨(R u104 Z2061 104),Z5970,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4906 u14 14) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5397 u48 48) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2427 u45 45),(R Z6310 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5017 u14 14) u42 42) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1560,(R Z5530 u93 93),Z1560,Z1560⟩,⟨Z2675,Z6715,Z2675,Z2675⟩,⟨(R Z3947 u48 48),Z7602,(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩,⟨⟨Z799,(R Z5121 u84 84),Z799,Z799⟩,⟨Z1782,(R Z5675 u107 107),Z1782,Z1782⟩,⟨(R u121 Z3045 121),Z6814,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4288 u48 48) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5160 u84 84) u107 107),Z864,Z864⟩,⟨Z1832,(R (R Z5755 u42 42) u107 107),Z1832,Z1832⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z6841 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4567 u42 42),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R Z2183 u110 110),Z6070,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3512,(R Z7097 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R Z5429 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,(R Z7491 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z684,(R (R Z5057 u84 84) u90 90),Z684,Z684⟩,⟨Z1634,(R Z5579 u93 93),Z1634,Z1634⟩,⟨Z2839,Z6749,Z2839,Z2839⟩,⟨(R (R Z4082 u14 14) u42 42),(R Z7693 u28 28),(R (R Z4082 u14 14) u42 42),(R (R Z4082 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5194 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),(R Z5788 u42 42),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3324,Z6860,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4659 u48 48) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1124,Z1124⟩,⟨Z2242,Z6158,Z2242,Z2242⟩,⟨Z3563,(R Z7200 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z512,(R Z4965 u14 14),Z512,Z512⟩,⟨Z1388,(R Z5468 u42 42),Z1388,Z1388⟩,⟨(R Z2607 u116 116),(R Z6538 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3809,(R Z7520 u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5078 u42 42) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5616 u42 42),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2946 57),Z6768,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4119 u14 14),(R (R Z7752 u28 28) u116 116),(R Z4119 u14 14),(R Z4119 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4415 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5228 u48 48) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3384,Z6906,Z3384,Z3384⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4696 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1184,(R Z5361 u90 90),Z1184,Z1184⟩,⟨(R u109 Z2334 109),Z6234,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3613,Z7262,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z579 76),(R Z4990 u14 14),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5509 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2657,Z6638,Z2657,Z2657⟩,⟨Z3863,(R Z7586 u116 116),Z3863,Z3863⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5103 u84 84) u93 93),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1753,Z5645,Z1753,Z1753⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6798,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4167 u84 84),(R Z7801 u116 116),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z994 u28 28),Z5253,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u104 Z2074 104),(R Z5990 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4915 u14 14) u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1244 57),(R (R Z5402 u48 48) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2435,Z6334,Z2435,Z2435⟩,⟨Z3661,Z7399,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5023 u14 14) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1579,(R (R Z5545 u42 42) u93 93),Z1579,Z1579⟩,⟨Z2682,Z6720,Z2682,Z2682⟩,⟨(R (R Z4051 u14 14) u84 84),Z7614,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5128 u42 42) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1790,(R Z5687 u48 48),Z1790,Z1790⟩,⟨(R u121 Z3057 121),Z6818,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4296 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,(R (R Z5176 u48 48) u84 84),Z877,Z877⟩,⟨(R Z1841 u40 40),(R (R Z5760 u42 42) u107 107),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4583 u42 42),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5306,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2188 u110 110),Z6090,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4950 u14 14) u90 90),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨(R u121 Z2548 121),(R Z6442 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,(R Z7499 u116 116),Z3782,Z3782⟩⟩,⟨⟨(R Z700 u110 110),(R Z5061 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1643,(R Z5589 u107 107),Z1643,Z1643⟩,⟨(R Z2848 u56 56),Z6753,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4094 u14 14) u48 48),(R Z7728 u116 116),(R (R Z4094 u14 14) u48 48),(R (R Z4094 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4371 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,(R (R Z5201 u48 48) u90 90),Z919,Z919⟩,⟨(R u38 Z1877 38),(R Z5802 u107 107),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3341,Z6866,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z314 7),(R Z4670 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R (R Z5342 u42 42) u90 90),Z1128,Z1128⟩,⟨(R (R Z2267 u12 12) u48 48),Z6178,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3570,Z7207,Z3570,Z3570⟩⟩,⟨⟨Z519,(R (R (R Z4972 u14 14) u48 48) u93 93),Z519,Z519⟩,⟨Z1392,(R Z5475 u107 107),Z1392,Z1392⟩,⟨(R Z2612 u116 116),(R Z6558 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3824,Z7532,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2951 121),Z6776,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4130 u84 84),(R (R Z7764 u28 28) u116 116),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4429 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5233 u93 93),Z971,Z971⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5862,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3390,Z6939,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),Z4708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1199,(R (R Z5376 u42 42) u90 90),Z1199,Z1199⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6254 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3619,Z7275,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z583 76),(R Z4996 u14 14),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1546 126),(R Z5515 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2662 u116 116),Z6658,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3875,(R Z7591 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z788,(R (R Z5110 u84 84) u93 93),Z788,Z788⟩,⟨(R Z1760 u102 102),(R (R Z5665 u42 42) u48 48),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3021 57),(R Z6804 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4171 u84 84),(R Z7828 u116 116),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4491,Z141,Z141⟩,⟨Z1038,(R (R Z5270 u42 42) u48 48),Z1038,Z1038⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z3470,Z6988,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4920 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5407 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2452 u107 107),Z6354,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3703,(R Z7413 u28 28),Z3703,Z3703⟩⟩,⟨⟨Z599,(R (R Z5028 u14 14) u107 107),Z599,Z599⟩,⟨Z1598,(R (R Z5550 u42 42) u93 93),Z1598,Z1598⟩,⟨Z2735,Z6725,Z2735,Z2735⟩,⟨(R (R Z4059 u14 14) u90 90),Z7627,(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5133 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R Z5692 u48 48),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6823,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4308 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z5181 u84 84),Z884,Z884⟩,⟨(R u104 Z1845 104),(R (R Z5772 u42 42) u48 48),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6850,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4602 u107 107),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1110,(R (R Z5317 u42 42) u90 90),Z1110,Z1110⟩,⟨Z2196,Z6110,Z2196,Z2196⟩,⟨Z3530,Z7154,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z470 76),(R Z4954 u14 14),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1377,(R Z5445 u107 107),Z1377,Z1377⟩,⟨Z2570,Z6466,Z2570,Z2570⟩,⟨Z3787,Z7505,Z3787,Z3787⟩⟩,⟨⟨(R Z704 u110 110),(R Z5067 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1655 u128 128),Z5596,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2859 120),Z6758,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4102 u14 14),(R Z7735 u28 28),(R Z4102 u14 14),(R Z4102 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4395 u48 48) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z5206 u90 90),Z932,Z932⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5838 u48 48),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3355,Z6871,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),Z4676,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5347 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2282,Z6198,Z2282,Z2282⟩,⟨Z3577,Z7224,Z3577,Z3577⟩⟩,⟨⟨Z531,(R Z4979 u14 14),Z531,Z531⟩,⟨(R u76 Z1430 76),(R Z5489 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2623,Z6586,Z2623,Z2623⟩,⟨Z3835,(R Z7562 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z742 71),(R Z5089 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5633 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2956 121),Z6789,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4142 u84 84),Z7772,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4448,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,Z5241,Z977,Z977⟩,⟨(R u71 Z2019 71),Z5954,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3417,Z6951,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z361 71),(R Z4720 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R (R Z5381 u42 42) u90 90),Z1222,Z1222⟩,⟨Z2401,(R Z6286 u116 116),Z2401,Z2401⟩,⟨Z3642,(R Z7290 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5012 u14 14) u42 42) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1555,(R (R Z5525 u48 48) u93 93),Z1555,Z1555⟩,⟨Z2668,Z6698,Z2668,Z2668⟩,⟨Z3883,(R Z7596 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u76 Z795 76),(R Z5115 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1764 u102 102),(R Z5670 u42 42),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z3031 57),Z6809,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4184 u84 84),(R Z7849 u116 116),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4506,Z164,Z164⟩,⟨Z1049,(R Z5279 u107 107),Z1049,Z1049⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6026,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3493,(R Z7014 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z404 1),(R Z4931 u14 14),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5414 u90 90) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2498 104),Z6374,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3729,(R (R Z7451 u28 28) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z5040 u14 14) u48 48),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1604 u87 87),(R (R Z5566 u48 48) u93 93),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2745 u61 61),Z6733,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4064 u14 14),Z7636,(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5148 u42 42) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z5697,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6829 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4275 u42 42) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5156 u42 42) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5704 u117 117),Z1826,Z1826⟩,⟨(R u126 Z3204 126),Z6835,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z194,(R (R Z4562 u42 42) u48 48),Z194,Z194⟩,⟨Z1077,(R Z5297 u48 48),Z1077,Z1077⟩,⟨Z2164,Z6054,Z2164,Z2164⟩,⟨Z3505,Z7049,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4940 u14 14) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5425 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2515 57),Z6398,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3756,(R Z7484 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z680,(R Z5049 u14 14),Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5572 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2836,Z6745,Z2836,Z2836⟩,⟨(R Z4074 u14 14),(R Z7676 u116 116),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4342 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5189 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,(R Z5781 u42 42),Z1853,Z1853⟩,⟨Z3319,Z6856,Z3319,Z3319⟩⟩,⟨⟨(R Z295 u102 102),(R Z4654 u48 48),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1119,(R Z5326 u90 90),Z1119,Z1119⟩,⟨Z2208,Z6134,Z2208,Z2208⟩,⟨Z3547,Z7179,Z3547,Z3547⟩⟩,⟨⟨Z484,(R Z4961 u14 14),Z484,Z484⟩,⟨Z1385,Z5453,Z1385,Z1385⟩,⟨(R (R Z2585 u54 54) u58 58),Z6502,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3803,Z7513,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5073 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5612 u42 42),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6765,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R (R Z4108 u14 14) u117 117),(R (R Z7746 u28 28) u116 116),(R (R Z4108 u14 14) u117 117),(R (R Z4108 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4404 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,Z5217,Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5846 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3375,(R Z6883 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),Z4692,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5357 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2287 76),Z6222,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3594,(R Z7253 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z576 76),(R Z4986 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1464,Z5498,Z1464,Z1464⟩,⟨Z2635,Z6618,Z2635,Z2635⟩,⟨Z3860,(R Z7578 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u71 Z751 71),(R Z5097 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5641,Z1741,Z1741⟩,⟨(R (R u121 Z2964 121) u125 125),Z6795,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4162 u48 48) u84 84),Z7791,(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4473 u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R Z5249 u107 107),Z989,Z989⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5974,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3428,Z6962,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4909 u14 14) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5398 u48 48) u90 90),Z1235,Z1235⟩,⟨(R u109 Z2429 109),Z6314,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3651,Z7323,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5019 u14 14) u42 42),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1562,(R Z5531 u93 93),Z1562,Z1562⟩,⟨Z2676,Z6717,Z2676,Z2676⟩,⟨Z3955,(R Z7603 u116 116),Z3955,Z3955⟩⟩,⟨⟨Z800,(R Z5122 u84 84),Z800,Z800⟩,⟨Z1787,(R (R Z5676 u107 107) u117 117),Z1787,Z1787⟩,⟨(R u121 Z3046 121),Z6815,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4291 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z866,(R (R Z5172 u48 48) u84 84),Z866,Z866⟩,⟨Z1833,(R (R Z5756 u42 42) u107 107),Z1833,Z1833⟩,⟨Z3211,(R Z6842 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4568 u42 42),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),Z5302,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2185 u110 110),Z6074,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3515,Z7100,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4946 u14 14) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,(R Z5433 u42 42),Z1368,Z1368⟩,⟨(R u121 Z2541 121),Z6422,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,Z7492,Z3776,Z3776⟩⟩,⟨⟨Z686,(R Z5058 u84 84),Z686,Z686⟩,⟨Z1637,(R Z5580 u93 93),Z1637,Z1637⟩,⟨Z2840,Z6750,Z2840,Z2840⟩,⟨(R (R Z4083 u14 14) u42 42),(R (R Z7695 u28 28) u116 116),(R (R Z4083 u14 14) u42 42),(R (R Z4083 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4356 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R Z5195 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1868 u116 116),(R (R Z5796 u48 48) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3326,(R Z6861 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R Z4666 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R (R (R Z5333 u48 48) u90 90) u93 93),Z1125,Z1125⟩,⟨Z2250,(R Z6162 u116 116),Z2250,Z2250⟩,⟨Z3564,Z7202,Z3564,Z3564⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4966 u14 14) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,(R (R Z5469 u42 42) u117 117),Z1389,Z1389⟩,⟨(R Z2608 u116 116),(R Z6542 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3818,(R Z7522 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R (R Z5618 u48 48) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2947 57),Z6770,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4124 u84 84),(R Z7753 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4416 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5229 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1997 7),Z5856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3385,Z6909,Z3385,Z3385⟩⟩,⟨⟨Z334,Z4703,Z334,Z334⟩,⟨Z1187,(R Z5362 u90 90),Z1187,Z1187⟩,⟨(R u109 Z2336 109),Z6238,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3614,(R Z7263 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4992 u14 14) u42 42),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5511 u42 42) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2658,Z6642,Z2658,Z2658⟩,⟨Z3864,(R Z7588 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R (R Z5105 u42 42) u84 84) u93 93),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1754,Z5646,Z1754,Z1754⟩,⟨Z3018,Z6799,Z3018,Z3018⟩,⟨(R Z4168 u84 84),(R Z7813 u116 116),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z996 u28 28),Z5256,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5994,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3445,Z6978,Z3445,Z3445⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4916 u14 14) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1248 57),(R Z5403 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2437,Z6338,Z2437,Z2437⟩,⟨Z3663,Z7403,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5024 u14 14) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1585,(R (R Z5546 u42 42) u93 93),Z1585,Z1585⟩,⟨Z2686,Z6722,Z2686,Z2686⟩,⟨(R (R Z4052 u14 14) u84 84),Z7615,(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨Z804,(R (R Z5129 u84 84) u107 107),Z804,Z804⟩,⟨Z1791,(R Z5688 u48 48),Z1791,Z1791⟩,⟨(R u121 Z3059 121),(R Z6819 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4298 u90 90) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R (R Z5177 u48 48) u84 84),Z879,Z879⟩,⟨Z1842,(R (R Z5768 u42 42) u48 48),Z1842,Z1842⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4584 u42 42),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5308 u117 117),Z1103,Z1103⟩,⟨Z2191,(R Z6094 u116 116),Z2191,Z2191⟩,⟨Z3525,(R (R Z7135 u28 28) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R Z4951 u14 14) u90 90),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1373,Z5438,Z1373,Z1373⟩,⟨(R Z2556 u117 117),Z6446,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3783,Z7501,Z3783,Z3783⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5063 u42 42) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1646,(R Z5591 u48 48),Z1646,Z1646⟩,⟨(R Z2850 u56 56),Z6755,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4095 u14 14) u48 48),(R Z7732 u116 116),(R (R Z4095 u14 14) u48 48),(R (R Z4095 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4374 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R Z5202 u90 90),Z922,Z922⟩,⟨(R Z1897 u45 45),(R (R Z5807 u107 107) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3351,(R Z6867 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z315 7),(R Z4671 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2279,Z6182,Z2279,Z2279⟩,⟨Z3572,(R Z7213 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4973 u14 14) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1393,(R Z5476 u107 107),Z1393,Z1393⟩,⟨Z2613,(R (R Z6562 u28 28) u116 116),Z2613,Z2613⟩,⟨Z3825,(R Z7544 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5086 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5623 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2952 121),Z6785,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4132 u84 84),(R (R Z7766 u28 28) u116 116),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4431 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R Z5237 u42 42),Z973,Z973⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5864 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3412,Z6947,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z339 7),(R Z4715 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u56 56),(R (R Z5377 u42 42) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6258,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3620,(R Z7276 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z584 76),(R Z4997 u14 14),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5516 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2663 u116 116),(R Z6666 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3880,(R Z7593 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1761 u102 102),(R Z5666 u42 42),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4172 u84 84),Z7829,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4494,Z160,Z160⟩,⟨Z1041,(R Z5271 u42 42),Z1041,Z1041⟩,⟨(R u57 Z2097 57),Z6014,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3471,(R Z6990 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4921 u14 14) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5408 u90 90) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2485 104),(R Z6362 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3716,Z7416,Z3716,Z3716⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5036 u14 14) u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5552 u48 48) u93 93) u107 107),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6727,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4060 u14 14) u90 90),(R Z7628 u116 116),(R (R Z4060 u14 14) u90 90),(R (R Z4060 u14 14) u90 90)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5134 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5693,Z1814,Z1814⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6825,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R Z5182 u84 84),Z885,Z885⟩,⟨Z1846,(R (R Z5773 u42 42) u48 48),Z1846,Z1846⟩,⟨(R (R Z3259 u125 125) u128 128),Z6852,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4603 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1113,(R (R Z5318 u90 90) u107 107),Z1113,Z1113⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩,⟨⟨Z473,(R (R Z4956 u14 14) u42 42),Z473,Z473⟩,⟨Z1378,(R Z5447 u48 48),Z1378,Z1378⟩,⟨Z2576,Z6478,Z2576,Z2576⟩,⟨Z3789,Z7506,Z3789,Z3789⟩⟩,⟨⟨Z705,(R Z5068 u84 84),Z705,Z705⟩,⟨(R Z1656 u128 128),Z5597,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6760,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z4103 u14 14),(R Z7737 u28 28),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4396 u48 48) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z5207 u90 90),Z935,Z935⟩,⟨(R u46 (R u38 Z1942 38) 46),(R (R Z5839 u48 48) u117 117),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3357,Z6878,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),(R Z4679 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2283 76),Z6202,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3579,Z7227,Z3579,Z3579⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4981 u14 14) u42 42),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1439 76),(R (R Z5490 u48 48) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2626,(R Z6594 u116 116),Z2626,Z2626⟩,⟨Z3837,(R Z7566 u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u71 Z745 71),(R Z5090 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R (R Z5634 u48 48) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2957 121),Z6790,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4144 u84 84),(R Z7774 u116 116),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z5242,Z980,Z980⟩,⟨(R u71 Z2021 71),Z5958,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3422,Z6952,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z362 71),Z4732,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2418,Z6294,Z2418,Z2418⟩,⟨Z3644,(R Z7292 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1556,(R Z5526 u93 93),Z1556,Z1556⟩,⟨Z2669,(R Z6702 u116 116),Z2669,Z2669⟩,⟨Z3886,Z7597,Z3886,Z3886⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5117 u42 42) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,(R Z5671 u42 42),Z1765,Z1765⟩,⟨(R u57 Z3032 57),Z6810,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4187 u84 84),(R Z7851 u116 116),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4508,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5280 u107 107),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z6030,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7020 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z415 65),(R Z4935 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5417 u90 90),Z1341,Z1341⟩,⟨(R (R Z2503 u110 110) u128 128),Z6378,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3732,(R Z7459 u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z5041 u14 14) u48 48),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1605 u87 87) u93 93),(R (R Z5567 u48 48) u93 93),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6738 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R (R Z4067 u14 14) u93 93),Z7637,(R (R Z4067 u14 14) u93 93),(R (R Z4067 u14 14) u93 93)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5150 u42 42) u48 48) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5698 u117 117),Z1818,Z1818⟩,⟨(R (R Z3119 u116 116) u128 128),Z6830,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4264 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27466 ok27466)
