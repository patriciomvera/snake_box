import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s36466 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060401176) (lf 8191264177221939052564) (lf 155653)) (node (lf 8633913991695749628042) (lf 12214517814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832672909) (lf 8486529196882861523002) (lf 14832672909) (lf 14832672909)) (node (lf 1859795) (lf 1130531061630828592) (lf 1859795) (lf 1859795))) (node (node (lf 9195012228) (lf 5771788299) (lf 8191210137324945391642) (lf 9195012228)) (node (lf 3557187603) (lf 94562832252972) (lf 3557187603) (lf 3557187603)) (node (lf 16644776148) (lf 8634058127770183745620) (lf 16644776148) (lf 16644776148)) (node (lf 3219847) (lf 8191029983444245594120) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 1117009265149542484) (lf 999900283352629284) (lf 47832447000599)) (node (lf 9224227824150619963546) (lf 1035927976698888244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8634112179769926238370) (lf 1130512367248523272) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375413) (lf 7969876220142187741192) (lf 3375413) (lf 3375413))) (node (node (lf 3422855203) (lf 4832264216) (lf 882809992917844030) (lf 3422855203)) (node (lf 13624729795) (lf 837769594705231926) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801099) (lf 1130514567479771162) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 425995) (lf 999887088273571862) (lf 1204359)) (node (lf 103915460059301) (lf 12483280954) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 8486457142587358347328) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1103500669115629636) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 837769595577647158) (lf 101166479573034) (lf 11610988677)) (node (lf 65425170161703) (lf 8486322023603420708908) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 119855223881814) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 891800696276959240) (lf 3244301) (lf 3244301))) (node (node (lf 1261056275853262868) (lf 1026940568519524363) (lf 7969759143044550311974) (lf 1261056275853262868)) (node (lf 69823216705567) (lf 1026926274868150324) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099005867797004484) (lf 138001058463756) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3277119) (lf 6124985642184786214924) (lf 3277119) (lf 3277119))) (node (node (lf 55528894275589) (lf 125351037042712) (lf 1071965575314260038) (lf 55528894275589)) (node (lf 125908377182341) (lf 8412670160794827784246) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 138001998151750) (lf 7315742821) (lf 7315742821)) (node (lf 3342701) (lf 7453178241490100633620) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 972878684648833046) (lf 2483134469)) (node (lf 7449485359) (lf 16643981384) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 9150639008433912496192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775456441) (lf 1130534363252768862) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473613) (lf 981886982677020730) (lf 909831589071503422) (lf 3288473613)) (node (lf 105015642742935) (lf 954857684640268332) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054863) (lf 9150639022727563657306) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 7010510420318724866056) (lf 3195163) (lf 3195163))) (node (node (lf 1812111373) (lf 1053968765970890854) (lf 7453367402570055188518) (lf 1812111373)) (node (lf 864796144030826654) (lf 1035944469373550644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214782563847118798918) (lf 1103486372243030036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 7453160222693544607756) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952352403462) (lf 1035953265466703896) (lf 8560262135479863541828) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1053942376819408950) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 1130514568150859812) (lf 16040911023) (lf 16040911023)) (node (lf 3473785) (lf 828752501322055700) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 1053936879865249836) (lf 101165808435226) (lf 188423)) (node (lf 16040583343) (lf 126458467762266) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 1053962166686400584) (lf 66526426882133) (lf 66526426882133)) (node (lf 208915397509228) (lf 6493920521460625080328) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14161240211) (lf 116557292929096) (lf 1071984265401319528) (lf 14161240211)) (node (lf 1531963) (lf 94566456410156) (lf 1531963) (lf 1531963)) (node (lf 2883678) (lf 1130480481410842632) (lf 2883678) (lf 2883678)) (node (lf 3309863) (lf 855785093397463048) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 12482723864) (lf 7969849217236121141290) (lf 14966595743)) (node (lf 106115288670369) (lf 1117018059967332404) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1130512368188047382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 8560027917512914272268) (lf 3359063) (lf 3359063))) (node (node (lf 90067113590792198824411146) (lf 12214255668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 102263037689914) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811091) (lf 1130534359494672422) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 7969786154746709934100) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 119856096296984) (lf 7010456384819777716246) (lf 286731)) (node (lf 59926672416811) (lf 128655075131446) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 9150620990736868098106) (lf 7449731147) (lf 7449731147)) (node (lf 2007157) (lf 138002266783818) (lf 2007157) (lf 2007157))) (node (node (lf 106507) (lf 125353386082356) (lf 8781559990880253329434) (lf 106507)) (node (lf 12282388627) (lf 1026915279751774252) (lf 12282388627) (lf 12282388627)) (node (lf 16644776148) (lf 8634103163766457532500) (lf 16644776148) (lf 16644776148)) (node (lf 3318163) (lf 6493947543058389352456) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 119852807929867) (lf 7969849213937586257956) (lf 84023517546408279848181766)) (node (lf 12685107373) (lf 102259413696564) (lf 12685107373) (lf 12685107373)) (node (lf 59930430971973) (lf 1130525561388253192) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506485) (lf 8191246156226359771144) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 128649974415384) (lf 999903583229689918) (lf 11208532131)) (node (lf 15235375299) (lf 8486367065097252634678) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 1130534358689366042) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 6272568606372032331796) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 12214951990) (lf 828752501456273430) (lf 1335435)) (node (lf 97318390243469) (lf 119859653066816) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623764) (lf 1026926274868330560) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 981884783653765174) (lf 891809493980594224) (lf 385041)) (node (lf 11437512784544503578646) (lf 837764093523214380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 125352782102614) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 1044923083607834632) (lf 3211535) (lf 3211535))) (node (node (lf 6107389979) (lf 1053962166686400523) (lf 855785095410728998) (lf 6107389979)) (node (lf 96114251522628260181950494) (lf 105561572507700) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099005867796758692) (lf 1103500665357533196) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375425) (lf 7010429357724455305228) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565667) (lf 1026937269984591896) (lf 1071984267011932264) (lf 125905692565667)) (node (lf 56630151028807) (lf 1053942375477067830) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 134704671227992) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 765699907515662356) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 1138814) (lf 8191210135125922136086) (lf 10000343173)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 981901273039798344) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521933496) (lf 5682227753418909384712) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812111379) (lf 1053944576446644282) (lf 972885282389688388) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1035922479140896812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 9150639028225121796196) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 8191102041038283653128) (lf 3375389) (lf 3375389))) (node (node (lf 156132396138508) (lf 126453166358630) (lf 8191246172719034187814) (lf 156132396138508)) (node (lf 175926223028272) (lf 119852807929908) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 1103503964429336596) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 765699906978791436) (lf 3162443) (lf 3162443))) (node (node (lf 127005875364007) (lf 100067101294636) (lf 8560262136579375169606) (lf 127005875364007)) (node (lf 48933166964745) (lf 864793388808405050) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958065) (lf 1130496976098770982) (lf 1958065) (lf 1958065)) (node (lf 3219847) (lf 7969732111551181389844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 94566456066059) (lf 972865490777735194) (lf 1237127)) (node (lf 1369129474381430828) (lf 126459138850916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5973401625) (lf 1117018059967332424) (lf 5973401625) (lf 5973401625)) (node (lf 2007229) (lf 7969660047360073564168) (lf 2007229) (lf 2007229))) (node (node (lf 3556974613) (lf 9060728904) (lf 828755800930730020) (lf 3556974613)) (node (lf 11585104751532957909018) (lf 981879285223211052) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 972878683709308936) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 704536) (lf 8191264189316566958122) (lf 12819095703)) (node (lf 869299194036617376) (lf 1117021358502264884) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500755017) (lf 1130531059885998102) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 828755799320117260) (lf 3359067) (lf 3359067))) (node (node (lf 102816082665643) (lf 14227767348) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772246211) (lf 8634031091878768312378) (lf 15772246211) (lf 15772246211)) (node (lf 2023669) (lf 1130511270018580522) (lf 2023669) (lf 2023669)) (node (lf 1105944) (lf 972878684514615316) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 548899) (lf 128649974185995) (lf 747685509140365334) (lf 548899)) (node (lf 59926672416805) (lf 12482838586) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1116994970625966138) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 1130512370872401982) (lf 958517) (lf 958517))) (node (node (lf 1155211) (lf 136348502523956) (lf 909817295420342308) (lf 1155211)) (node (lf 1387172460461703188) (lf 94566456131628) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 9150621005030519259220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7453178234893030866952) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 128651921014870) (lf 7453376408669798318116) (lf 86871553228934)) (node (lf 35738356244535) (lf 1035930175722176564) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280644) (lf 1130484879725854732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 8781559980984648679432) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 954865381221548056) (lf 972885284000301124) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 954863182198407222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 109412288176132714901618730) (lf 138000119103530) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359079) (lf 7305586274501646270484) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 1105992) (lf 7453232285785140805654) (lf 1597603)) (node (lf 792728653582860428) (lf 136352327729216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 105561572687936) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 1130534361642156102) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 107764488863812) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 837764097147093036) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 128651317035094) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 828752500516749320) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 119855223881735) (lf 972878685722574886) (lf 120407194820755)) (node (lf 106115691372719) (lf 125351037042740) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616103) (lf 1130485979774369812) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 7969660049559096819724) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 116556688949272) (lf 7453376422963449479230) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 8634058111277509328950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324271) (lf 1130494776941264932) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424627) (lf 891800697082265620) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 837764092583575559) (lf 8560181045397803286550) (lf 11074117765)) (node (lf 11879702695) (lf 14228111444) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907479) (lf 1117009263874179144) (lf 65427317907479) (lf 65427317907479)) (node (lf 1040507) (lf 6493884492663606050824) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 1116994971498381370) (lf 999907979665588294) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8412670155297269645356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 1117021358905032810) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490077) (lf 7010528434717234380808) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 128651317035019) (lf 8191327237512327004198) (lf 4228112411)) (node (lf 106115691421873) (lf 136347495612468) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 134700913049622) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 909815095054909452) (lf 3293515) (lf 3293515))) (node (node (lf 1035927981531652230) (lf 116559775957036) (lf 8560289168072744091736) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 9150449853951027707962) (lf 57729259970569) (lf 57729259970569)) (node (lf 958547) (lf 101166210834470) (lf 958547) (lf 958547)) (node (lf 3441021) (lf 7231871355800711905300) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13745036271621) (lf 102263909990452) (lf 828755800259641370) (lf 13745036271621)) (node (lf 106114751783085) (lf 128658296356966) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901717) (lf 136347898544200) (lf 8120901717) (lf 8120901717)) (node (lf 69826975096895) (lf 720658412878348296) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10000416900) (lf 981901273039798283) (lf 828759099465662500) (lf 10000416900)) (node (lf 105016045559963) (lf 9150638997438796218412) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772459235) (lf 1130494775062216712) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 7231979435594699227144) (lf 3375405) (lf 3375405))) (node (node (lf 12886220958) (lf 15704342552) (lf 972878686393663536) (lf 12886220958)) (node (lf 5033730115) (lf 837769591081353270) (lf 5033730115) (lf 5033730115)) (node (lf 16712016103) (lf 1130494776270176282) (lf 16712016103) (lf 16712016103)) (node (lf 3490139) (lf 828759097855049740) (lf 3490139) (lf 3490139))) (node (node (lf 129205167038635) (lf 15435874356) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663173) (lf 1026922976333447226) (lf 1663173) (lf 1663173)) (node (lf 2007219) (lf 1130525563669954602) (lf 2007219) (lf 2007219)) (node (lf 9328558104) (lf 7969849205141493235732) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 1204357) (lf 9060728856) (lf 882793497961725974) (lf 1204357)) (node (lf 11068532857727317475340) (lf 125356808634426) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 1026926274868215872) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1130534361105285182) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 9060728884) (lf 891803996422455334) (lf 1155085)) (node (lf 34638307680295) (lf 7822239236948668891180) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844702937114) (lf 1117009264277127252) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293449) (lf 792721504474628104) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 136347495612427) (lf 8781623046772594769956) (lf 13745439023113)) (node (lf 69823350956063) (lf 105557948629044) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108474425541) (lf 1130493675819008012) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506491) (lf 5534689831825006821388) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 105558888153112) (lf 909835988728627270) (lf 15235113123)) (node (lf 125908377182403) (lf 1053942375476953142) (lf 125908377182403) (lf 125908377182403)) (node (lf 1126030764498763946) (lf 138001461280830) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3391851) (lf 8559964871516177481748) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 14630871130) (lf 7453250300183650320406) (lf 1409359877)) (node (lf 1433647) (lf 14630469704) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 8634103152771341254720) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583272) (lf 1130534361910591562) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433735) (lf 102260353220619) (lf 122058140024926) (lf 1433735)) (node (lf 135802102669463) (lf 8412580083304722071596) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087639) (lf 9150612001129799385178) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 7969732104954111623176) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 1053967666459263076) (lf 7305766428382346068006) (lf 981871590588432522)) (node (lf 7084410014100092207262) (lf 8456306740) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 56631493189671) (lf 1103472078591655956) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342661) (lf 720658413146783756) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 136347495612440) (lf 8191327250706466537534) (lf 1368103)) (node (lf 13356253318) (lf 9150611981338590085174) (lf 13356253318) (lf 13356253318)) (node (lf 13503584176538449985582) (lf 101166076616740) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375481) (lf 1044923084413141012) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 94563771711499) (lf 8191327228716233981974) (lf 13221798021)) (node (lf 12819226795) (lf 15704342614) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215052822) (lf 128649974693960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 5534689829625983565832) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 954868679756480523) (lf 1071967772726902858) (lf 10403111059)) (node (lf 136352328261814) (lf 954857687458938924) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826974) (lf 138001460928574) (lf 1826974) (lf 1826974)) (node (lf 3162407) (lf 828759097586614280) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 136348771008632) (lf 7453277332776530870314) (lf 6375858207)) (node (lf 106115691323553) (lf 1117012562409111604) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 1130500273559961622) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 828752500785184780) (lf 3424597) (lf 3424597))) (node (node (lf 32438613270563) (lf 126455380754476) (lf 32438613270563) (lf 32438613270563)) (node (lf 1663051) (lf 981886979388538938) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1130512369261789222) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 6494019607249497178132) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205138888510980100) (lf 9328721972) (lf 891813891624452122) (lf 9740205138888510980100)) (node (lf 105564995961004) (lf 15704506474) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865689) (lf 1117009263874195540) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902398014) (lf 7231799291609604079624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 116558232961156) (lf 1053958870097805396) (lf 882806693040783396) (lf 116558232961156)) (node (lf 105015911211163) (lf 864791188308672564) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 138001058430984) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 8191210127429340741640) (lf 3211569) (lf 3211569))) (node (node (lf 1573025) (lf 954857684640038936) (lf 7969885249331675054128) (lf 1573025)) (node (lf 13356277955) (lf 8412553067204515938358) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084387) (lf 1130507970409906202) (lf 61030211084387) (lf 61030211084387)) (node (lf 3375457) (lf 972878683977744396) (lf 3375457) (lf 3375457))) (node (node (lf 6862972516324592599178) (lf 102266795671606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832722061) (lf 8412697184591615311930) (lf 14832722061) (lf 14832722061)) (node (lf 2023603) (lf 1130507971886301232) (lf 2023603) (lf 2023603)) (node (lf 105557411430411) (lf 8781532965983954173972) (lf 105557411430411) (lf 105557411430411)))))) (node (node (node (node (node (lf 286725) (lf 5771558923) (lf 8191327227616722354196) (lf 286725)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (node (lf 120959836651660) (lf 9150611983537613340730) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859763) (lf 1130534360165761072) (lf 1859763) (lf 1859763))) (node (node (lf 9195012228) (lf 9328836660) (lf 7453367395972985421850) (lf 9195012228)) (node (lf 3959873587) (lf 954857684640104492) (lf 3959873587) (lf 3959873587)) (node (lf 1777876) (lf 9150566961834990714964) (lf 1777876) (lf 1777876)) (node (lf 3227907) (lf 720660611901636616) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 116557293273172) (lf 1044936279626416164) (lf 84022336846697872777953286)) (node (lf 9224218816401005428890) (lf 1053942375476805684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 1130514566271811592) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8560172030501967134728) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 5771788312) (lf 891817192172601406) (lf 2886000675)) (node (lf 14161600707) (lf 864791188845625398) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801067) (lf 999883787524096026) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539297) (lf 5682272796012252938260) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335431) (lf 1138740) (lf 1044923084547358742) (lf 1335431)) (node (lf 95119232770189) (lf 12885491776) (lf 95119232770189) (lf 95119232770189)) (node (lf 981901281160872082) (lf 8634031095177303195712) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 1130525565414785092) (lf 8523800679) (lf 8523800679))) (node (node (lf 94567463469188) (lf 954863185889493046) (lf 891806195445710890) (lf 94567463469188)) (node (lf 65425170161687) (lf 8633895976193365557292) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245001371) (lf 1035953265466703958) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 909815094786473992) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 828759099599880230) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 1035933474257109044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099005867797004452) (lf 1130507969470382092) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309887) (lf 6272559594774731063308) (lf 3309887) (lf 3309887))) (node (node (lf 10773132750418740527108) (lf 136347495497752) (lf 999917876880851032) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 8634031089679745056822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742765) (lf 134703731703882) (lf 7315742765) (lf 7315742765)) (node (lf 3162479) (lf 8191048004439824875540) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630618117) (lf 15704612970) (lf 999900282413105174) (lf 4630618117)) (node (lf 3154468903) (lf 1032264) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1053947874377547840) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775325369) (lf 1130534363923857512) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 972881983854805054) (lf 3288473609)) (node (lf 135802505322663) (lf 94563771940908) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604055) (lf 1053962168028708954) (lf 8523604055) (lf 8523604055)) (node (lf 3244315) (lf 7305658325498614562824) (lf 3244315) (lf 3244315))) (node (node (lf 156132396138508) (lf 1117019160754192486) (lf 7969876236634862157862) (lf 156132396138508)) (node (lf 860289795624386718) (lf 1053958868151468084) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798886) (lf 1103489670777962516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 7969669056758351577100) (lf 3293511) (lf 3293511))) (node (node (lf 100617059360931) (lf 125352782102552) (lf 8781623064364780814404) (lf 100617059360931)) (node (lf 57729259987013) (lf 1116992771602710582) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 1103503965503078436) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506553) (lf 7010501419716539875348) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 1053936880133685292) (lf 855771900465889306) (lf 319495)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603545) (lf 1117012562409111624) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056413) (lf 828743704423596040) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 9060401224) (lf 828753601907441700) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 8412697176895033917484) (lf 34638576115739) (lf 34638576115739)) (node (lf 23623090264) (lf 1103463281693196296) (lf 23623090264) (lf 23623090264)) (node (lf 3326247) (lf 882806691161735176) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 12885426200) (lf 7453376411968333201450) (lf 10671579287)) (node (lf 869299194305118384) (lf 125352782102580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 1130514567211335702) (lf 1908841) (lf 1908841)) (node (lf 3408215) (lf 8781388846397831544844) (lf 3408215) (lf 3408215))) (node (node (lf 90068884478223274941366282) (lf 12482723892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519692063694858) (lf 954865381355978810) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 811059) (lf 1130500274902138922) (lf 811059) (lf 811059)) (node (lf 3506559) (lf 882806691967041556) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 125351036649483) (lf 7453178242589612261398) (lf 548875)) (node (lf 24741897609229) (lf 136351656640566) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1035930177333149754) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 138003608961118) (lf 991349) (lf 991349))) (node (node (lf 221195) (lf 125351036878859) (lf 765702107344224292) (lf 221195)) (node (lf 12550824099) (lf 1035922479140732972) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 9150611997831264501844) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 828747002958528520) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 119856096297046) (lf 7305793448880598712356) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 954865381221548084) (lf 12953559213) (lf 12953559213)) (node (lf 59930430971941) (lf 1130531058946473992) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522869) (lf 8560181037701221892104) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 136347495333912) (lf 1044939579503476798) (lf 11476967587)) (node (lf 1613893) (lf 8633941017687197483062) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609002) (lf 137999716450340) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 828744804740546580) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 12483354682) (lf 7453223278585886048278) (lf 1597579)) (node (lf 103915728511117) (lf 125357211287616) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308434414017740820) (lf 1035933474257289280) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 1103500669249847366) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 1026920779927552054) (lf 909823892490108976) (lf 385055)) (node (lf 101717107957927) (lf 8043618180232095678508) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1117019159478976598) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 6125057697579801018376) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 1053962168901124186) (lf 882806693175001126) (lf 50031738740763)) (node (lf 106115691405495) (lf 116553870278708) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7231790286609372577804) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565637) (lf 1035944469373550616) (lf 7305793463174249873470) (lf 125905692565637)) (node (lf 56630687899719) (lf 1116992771199778870) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 138003608764510) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 792721505279934484) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 94561490010123) (lf 7453367393773962166294) (lf 11074084997)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 1026937269984591944) (lf 52232641470487) (lf 52232641470487)) (node (lf 1121531563521802424) (lf 720652915320127496) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 1053944574500093963) (lf 1044942876427747396) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1116987273641525292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451359) (lf 1053967665586847844) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391773) (lf 8781397851398063046664) (lf 3391773) (lf 3391773))) (node (node (lf 19059081228) (lf 1117021358502264843) (lf 8191264187117543702566) (lf 19059081228)) (node (lf 21475369022) (lf 125351037157428) (lf 21475369022) (lf 21475369022)) (node (lf 131407277777063) (lf 1103509461987557396) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 101165808320524) (lf 3195211) (lf 3195211))) (node (node (lf 819750800901554310) (lf 102266124582956) (lf 8781623065464292442182) (lf 819750800901554310)) (node (lf 57729259986953) (lf 8043645209526441345082) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908913) (lf 1130500274633703462) (lf 1908913) (lf 1908913)) (node (lf 3375485) (lf 6272640663966070390804) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 100059182432267) (lf 7453223280784909303834) (lf 1368199)) (node (lf 1369121227842879504) (lf 128658162139236) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882121) (lf 125352782102600) (lf 66526426882121) (lf 66526426882121)) (node (lf 1810621) (lf 8559955857719852957704) (lf 1810621) (lf 1810621))) (node (node (lf 5704458261) (lf 9329164360) (lf 7453250307880231714852) (lf 5704458261)) (node (lf 11585104751532957843482) (lf 8486529189186280128556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 137999447818248) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 999900281473581064) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 14630469656) (lf 8560199070791429079082) (lf 14966579351)) (node (lf 869298094524989600) (lf 128651317035060) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500738633) (lf 1130534358420930582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 7453250294686092181516) (lf 3391835) (lf 3391835))) (node (node (lf 129204361732267) (lf 704564) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772377291) (lf 9150539925943575281722) (lf 15772377291) (lf 15772377291)) (node (lf 2056437) (lf 1130512369530224682) (lf 2056437) (lf 2056437)) (node (lf 196619) (lf 999900282278887444) (lf 196619) (lf 196619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 128652189450264) (lf 765699907649880086) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 116560715481146) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 954868679756546112) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 1130514569895690302) (lf 2040053) (lf 2040053))) (node (node (lf 1269899) (lf 136347495333899) (lf 972867690203643940) (lf 1269899)) (node (lf 11363716796102272647188) (lf 6863008545114027376684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 50033349713947) (lf 1035944470984310868) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 8191047997842755108872) (lf 3211529) (lf 3211529))) (node (node (lf 100065692762246) (lf 128649974693899) (lf 7969885242734605287460) (lf 100065692762246)) (node (lf 35738356244527) (lf 1053944574500094004) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678076773038304280612) (lf 1130485979237498892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 8191327221019652587528) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 1026922976333217816) (lf 999906881764573252) (lf 12013854883)) (node (lf 11953940565910847266820) (lf 100061330079798) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 131407411962027) (lf 138000521756720) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424615) (lf 7453160227091591118868) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 1106006) (lf 7969741119849947774998) (lf 7158066364012550996100)) (node (lf 846773498580123788) (lf 12885934144) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 117112149942421) (lf 8634058116775067467840) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1103500669518282826) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 864793387331960843) (lf 108864000491590) (lf 1302667)) (node (lf 135802505339063) (lf 864785691287486508) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810651) (lf 136347898544214) (lf 1810651) (lf 1810651)) (node (lf 3162391) (lf 7010501413119470108680) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 119855828156506) (lf 999900283486847014) (lf 120409073901723)) (node (lf 106115691372703) (lf 126450682888244) (lf 106115691372703) (lf 106115691372703)) (node (lf 65427989127207) (lf 134700913033236) (lf 65427989127207) (lf 65427989127207)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 125355399856260) (lf 119852807929880) (lf 7969885257028256448574) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 981884782781349942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 1130496975964553252) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473779) (lf 909815095591780372) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221601413) (lf 837764098019508268) (lf 8191264178321450680342) (lf 13221601413)) (node (lf 12819243183) (lf 14630469718) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 116556688949320) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007723) (lf 828739306377019400) (lf 1007723) (lf 1007723))) (node (node (lf 10403094675) (lf 102263642112058) (lf 1044943975939375174) (lf 10403094675)) (node (lf 136902151184567) (lf 8486457131592242069548) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827034) (lf 137999045009434) (lf 1827034) (lf 1827034)) (node (lf 3522845) (lf 7305676339897124077576) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 128652189614186) (lf 8560289140584953397286) (lf 6375596059)) (node (lf 106115691421857) (lf 8456421428) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805726941383) (lf 137999447932950) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342667) (lf 972865489838211084) (lf 3342667) (lf 3342667))) (node (node (lf 8486322024707295297670) (lf 11543429164) (lf 8781650096957661364312) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 864793391492759610) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007735) (lf 138001058676774) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 7453232284685629177876) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40133852274697) (lf 105557411659787) (lf 7453250302382673575962) (lf 40133852274697)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 981901273039814740) (lf 5973385241) (lf 5973385241)) (node (lf 69826438225983) (lf 6272568599774962565128) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 1026937272333533268) (lf 7969786163542802956324) (lf 116558232961156)) (node (lf 103916399648939) (lf 1053936879261270060) (lf 103916399648939) (lf 103916399648939)) (node (lf 15369789635) (lf 1130496974085505032) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 7305766411889671651336) (lf 3457325) (lf 3457325))) (node (node (lf 1319070) (lf 16643981336) (lf 7453340386469849055280) (lf 1319070)) (node (lf 5033746499) (lf 7822257256844736544822) (lf 5033746499) (lf 5033746499)) (node (lf 16712016101) (lf 1130496975293464602) (lf 16712016101) (lf 16712016101)) (node (lf 3539291) (lf 7453277316283856453644) (lf 3539291) (lf 3539291))) (node (node (lf 102816082649251) (lf 15704342580) (lf 102816082649251) (lf 102816082649251)) (node (lf 1810635) (lf 1053944574500323386) (lf 1810635) (lf 1810635)) (node (lf 2056439) (lf 1130531061228175402) (lf 2056439) (lf 2056439)) (node (lf 100064886702104) (lf 7305793440084505690132) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 891800697216483350) (lf 1335429)) (node (lf 97318390292645) (lf 126456320278586) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1116998268757803072) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1103490773510832196) (lf 8523817079) (lf 8523817079))) (node (node (lf 3020038157) (lf 8456142859) (lf 909818394931970086) (lf 3020038157)) (node (lf 34638307680279) (lf 819749695953223724) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696388194831515674) (lf 1026940568519524438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 101165808287752) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 136348770959446) (lf 8781650068370359042084) (lf 48929945346069)) (node (lf 34638576148527) (lf 954868679756480564) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474425509) (lf 1130494775330652172) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522875) (lf 5682263784414951669772) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 1116998268757737496) (lf 972886383511928902) (lf 8338730055520019054755)) (node (lf 15369674949) (lf 1116992771199664182) (lf 15369674949) (lf 15369674949)) (node (lf 1126030764498567338) (lf 134703329050692) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3441003) (lf 720660612706942996) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 15301640203) (lf 7453277321781414592534) (lf 2483101701)) (node (lf 3288719403) (lf 15301640264) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1026926276613275712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264583256) (lf 1103503968992739416) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 102263910219834) (lf 127555698163816) (lf 1433759)) (node (lf 105015642841255) (lf 8633941012189639344172) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087631) (lf 1026940570264436826) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 8191093033839028895752) (lf 3293463) (lf 3293463))) (node (node (lf 981886983952621706) (lf 1117018059967332363) (lf 7453340380972290916390) (lf 981886983952621706)) (node (lf 864796144299327662) (lf 116554004594740) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 65428391780423) (lf 738671711003901972) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 6051207673089068548108) (lf 3162439) (lf 3162439))) (node (node (lf 10846928735012479320070) (lf 8456421400) (lf 7969885260326791331908) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 1026920779055136822) (lf 126457193447558) (lf 126457193447558)) (node (lf 13503584176538181550126) (lf 138001058660388) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408249) (lf 1071944682177413140) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7231862348606289805445) (lf 94567328825388) (lf 8560262110191096102934) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 16643981398) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 136347495612488) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 5682263782215928414216) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 105562445103168) (lf 999917875270238296) (lf 12013723795)) (node (lf 16644513974) (lf 1026915279752052780) (lf 16644513974) (lf 16644513974)) (node (lf 14967062686) (lf 138002266234954) (lf 14967062686) (lf 14967062686)) (node (lf 3211559) (lf 7010555456314998652936) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 11543085080) (lf 8560081977201117233194) (lf 10805829787)) (node (lf 106115557171377) (lf 119855223881780) (lf 106115557171377) (lf 106115557171377)) (node (lf 8781695141208057757862) (lf 138001058545686) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473749) (lf 7305649320498383061004) (lf 3473749) (lf 3473749))) (node (node (lf 58827831877675) (lf 128654404042796) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1026922976333332538) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007715) (lf 1130514568285077542) (lf 1007715) (lf 1007715)) (node (lf 3383707) (lf 7231889370199221420052) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 116557292929076) (lf 909828290133966874) (lf 9740205143286557491204)) (node (lf 1466419) (lf 16644030584) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 116556688965716) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 7305586267904576503816) (lf 3162371) (lf 3162371))) (node (node (lf 14228299908) (lf 1053958870366240852) (lf 891813892295540772) (lf 14228299908)) (node (lf 102816351084699) (lf 100060390408244) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 1130507969201946632) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 8781505937789120135176) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 94563771711512) (lf 8560181059691454447664) (lf 1335331)) (node (lf 13624713411) (lf 8486340043499488362550) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 1130511268944838682) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408225) (lf 7453340366678639755276) (lf 3408225) (lf 3408225))) (node (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1810629) (lf 8486484160886587736122) (lf 1810629) (lf 1810629)) (node (lf 2056419) (lf 1130512369932877872) (lf 2056419) (lf 2056419)) (node (lf 9328721944) (lf 7453376399873705295892) (lf 9328721944) (lf 9328721944)))))) (node (node (node (node (node (lf 548869) (lf 9328836632) (lf 8560262109091584475156) (lf 548869)) (node (lf 26941055131685) (lf 125356540198966) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1026922978078392378) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 138001461477438) (lf 1728691) (lf 1728691))) (node (node (lf 1122438) (lf 119852807651339) (lf 8191264180520473935898) (lf 1122438)) (node (lf 12550856883) (lf 94563771777068) (lf 12550856883) (lf 12550856883)) (node (lf 16644776148) (lf 981901275455766612) (lf 16644776148) (lf 16644776148)) (node (lf 3252619) (lf 6125012661583527231496) (lf 3252619) (lf 3252619))) (node (node (lf 84023517438318590189256710) (lf 116556688949259) (lf 1071957877390688292) (lf 84023517438318590189256710)) (node (lf 9224227823600260169882) (lf 100064014286900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930162520133) (lf 1103500665089097736) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424565) (lf 7453376393276635529224) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 125351036878872) (lf 909831590682116158) (lf 3422871587)) (node (lf 15235342531) (lf 864791189785149494) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 720658413683654676) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 12214919222) (lf 6272631657866327261206) (lf 1597575)) (node (lf 103915460059277) (lf 116561118134336) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 1130531062973005892) (lf 8523800663) (lf 8523800663))) (node (node (lf 139275) (lf 100064886964278) (lf 909820593955225642) (lf 139275)) (node (lf 65424633159703) (lf 9150404810258172526636) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 1053967664244621398) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 972865489569775624) (lf 3326221) (lf 3326221))) (node (node (lf 3959676955) (lf 1035947770123173978) (lf 7453277330577507614758) (lf 3959676955)) (node (lf 96114251527134608856825886) (lf 1053947873035026484) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003056068993060733092) (lf 1130512367516958732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326271) (lf 6493920523659648335884) (lf 3326271) (lf 3326271))) (node (node (lf 10773348923200854310916) (lf 8456306712) (lf 1044953873154637912) (lf 10773348923200854310916)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 138002266587210) (lf 7315693613) (lf 7315693613)) (node (lf 3285391) (lf 738678309751390228) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 1044936278686892054) (lf 2483200005)) (node (lf 4228243499) (lf 14227783764) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 1116998269160849472) (lf 52232775721031) (lf 52232775721031)) (node (lf 136904835801273) (lf 5460866824533992112136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 1035930177937129530) (lf 891820489096872004) (lf 1204243)) (node (lf 135802505322647) (lf 981879282807144492) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909938767) (lf 1117012562812010586) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 7453232278088559411208) (lf 3277083) (lf 3277083))) (node (node (lf 19059130388) (lf 126452897923174) (lf 7453376409769309945894) (lf 19059130388)) (node (lf 1581121) (lf 1117009263874179124) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 1103490770289606676) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 6051225687487578062860) (lf 3342663) (lf 3342663))) (node (node (lf 127005338427555) (lf 128651317035032) (lf 8781560015069509140550) (lf 127005338427555)) (node (lf 40136939708425) (lf 864793387868880954) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958121) (lf 1130525563267301412) (lf 1958121) (lf 1958121)) (node (lf 3539321) (lf 7231862348601457147924) (lf 3539321) (lf 3539321)))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 891800697484918810) (lf 581639)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (node (lf 5973401673) (lf 119855223881800) (lf 5973401673) (lf 5973401673)) (node (lf 2056381) (lf 7305577260705321746440) (lf 2056381) (lf 2056381))) (node (node (lf 1220629) (lf 126452897726536) (lf 7453232293481722200100) (lf 1220629)) (node (lf 34638576050203) (lf 8486484153190006341676) (lf 34638576050203) (lf 34638576050203)) (node (lf 2883672) (lf 1130484879457419272) (lf 2883672) (lf 2883672)) (node (lf 3162411) (lf 891813890416492552) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 589848) (lf 7969885246033140170794) (lf 12819095707)) (node (lf 869299194305118368) (lf 1053968763756265524) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500755045) (lf 1130522263792844822) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 828753600296828940) (lf 3424599) (lf 3424599))) (node (node (lf 90068884532267570048622602) (lf 12885426228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 8043735281518988918842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 138001058709546) (lf 679987) (lf 679987)) (node (lf 3539327) (lf 891813891221798932) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 125353654517784) (lf 8191048005539336503318) (lf 286739)) (node (lf 59926403964941) (lf 12214845494) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731143) (lf 9150639005135377612858) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 138004682702958) (lf 958565) (lf 958565))) (node (node (lf 352267) (lf 126453166161972) (lf 101166076919844) (lf 352267)) (node (lf 12550824083) (lf 1053936877918650412) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 1026937271729553492) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 7010456377123196321800) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 125353386082390) (lf 7453367401470543560740) (lf 100615985488019)) (node (lf 105565801365676) (lf 981886979388424244) (lf 105565801365676) (lf 105565801365676)) (node (lf 57731139018789) (lf 1130534357481406472) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 8781541966586139164680) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 8456142872) (lf 891820490707484740) (lf 12013838499)) (node (lf 55531042054213) (lf 9150449851752004452406) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261412394) (lf 134701315784742) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506533) (lf 7010438369321756573716) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 12483387450) (lf 7969732112650693017622) (lf 1335443)) (node (lf 103915460010125) (lf 126456722931776) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486509076) (lf 1053947873035206720) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 1130525565549002822) (lf 7986667575) (lf 7986667575))) (node (node (lf 647199) (lf 1035927979182309430) (lf 972874287273410608) (lf 647199)) (node (lf 101717107957911) (lf 8633913990591875072044) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 126452293746774) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 6272631650169745866760) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 891813892429758502) (lf 85232590957989897410068490)) (node (lf 106115691405487) (lf 5771952180) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273482279) (lf 1130534357749841932) (lf 57731273482279) (lf 57731273482279)) (node (lf 3440961) (lf 7305577262904345001996) (lf 3440961) (lf 3440961))) (node (node (lf 94569074278532) (lf 1053958868151468056) (lf 7453367415764194721854) (lf 94569074278532)) (node (lf 56630151012419) (lf 100064014549046) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030076833839) (lf 138004279853160) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359091) (lf 101165808386068) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 94567328546860) (lf 7453376400973216923670) (lf 13221568645)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1035944469373550664) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121530463204868280) (lf 6051162634893771505672) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3422773267) (lf 1053944576715079738) (lf 909835987118014534) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 94566456295468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364418639) (lf 1117018060370149476) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 6494019600652427411464) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 1117021359777448042) (lf 8560199068592405823526) (lf 1302559)) (node (lf 175926223028272) (lf 126450683002932) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 1130534358286712852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 855771899526365196) (lf 3244363) (lf 3244363))) (node (node (lf 1035923583015338118) (lf 105564659515436) (lf 8560289158177139441734) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 8486367067296275890234) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973810352) (lf 101166210785318) (lf 15973810352) (lf 15973810352)) (node (lf 3391869) (lf 6494001592850987663380) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 100064886702132) (lf 828753601236353050) (lf 1630343)) (node (lf 11215908654132681342992) (lf 136354743648356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 126452293746760) (lf 48934106505241) (lf 48934106505241)) (node (lf 137455329837244) (lf 8781316786604770230280) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 46732801155093) (lf 116557292945492) (lf 7969759141945038684196) (lf 46732801155093)) (node (lf 11585104749883086422042) (lf 9150611975841031946284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 1130493675550572552) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 1044936277747367944) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 15301640216) (lf 8191327239711350259754) (lf 14966841503)) (node (lf 1597507) (lf 136347898544180) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 137999447965722) (lf 15638257893) (lf 15638257893)) (node (lf 3440987) (lf 7969759128750899150860) (lf 3440987) (lf 3440987))) (node (node (lf 102815948431523) (lf 14630469684) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 954865384040333370) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 1103492970789290026) (lf 2007267) (lf 2007267)) (node (lf 1138712) (lf 1044936278552674324) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 792721505414152214) (lf 1106053)) (node (lf 59926403915789) (lf 12482953274) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 105558888218688) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 1400971) (lf 136348770959412) (lf 1071946882005975076) (lf 1400971)) (node (lf 1387172460461588500) (lf 7084369473998944649260) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002698) (lf 9150639019429028773972) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227913) (lf 738678308946083848) (lf 3227913) (lf 3227913))) (node (node (lf 100066162565254) (lf 128652189450326) (lf 8560181053094384680996) (lf 100066162565254)) (node (lf 69823350956091) (lf 1116994970222805044) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678058756990325784612) (lf 1130488178260787212) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 8560262102494514708488) (lf 3440955) (lf 3440955))) (node (node (lf 15235080355) (lf 1053944574500093976) (lf 1044942878038360132) (lf 15235080355)) (node (lf 14295802051) (lf 981884780365283382) (lf 14295802051) (lf 14295802051)) (node (lf 131407411765419) (lf 16845832352) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457383) (lf 7969669061156398088212) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 704523) (lf 6494019608349008805910) (lf 1089541)) (node (lf 846771849111306380) (lf 14227767368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510599237829) (lf 9150566950839874437184) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 864793392365174842) (lf 111063023747146) (lf 1433739)) (node (lf 101717107859607) (lf 7822284272944942678060) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810645) (lf 8486529214475047567450) (lf 1810645) (lf 1810645)) (node (lf 3211543) (lf 7305649318299359805448) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 119855223881739) (lf 1044936279760633894) (lf 120409073868947)) (node (lf 105015911309487) (lf 128649974579252) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273252903) (lf 87970863341588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 8559955859918876213260) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 125351037157400) (lf 8560181067388035842110) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 8486529194683838267446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 1130500274499485732) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506547) (lf 972865490375082004) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 954857688062918700) (lf 8560199059796312801302) (lf 11074183301)) (node (lf 16040468655) (lf 15301640278) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 119852807929928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 7010393326728413020168) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 102263037575179) (lf 999910178688843850) (lf 12013707411)) (node (lf 12886417590) (lf 8634031084182186917932) (lf 12886417590) (lf 12886417590)) (node (lf 14967062686) (lf 16845635701) (lf 14967062686) (lf 14967062686)) (node (lf 3195173) (lf 7453250292487068925960) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 136348502573176) (lf 8781650069469870669862) (lf 4228112407)) (node (lf 106115691389105) (lf 1026940568519524404) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 1130494776001740822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 6125057699778824273932) (lf 3375445) (lf 3375445))) (node (node (lf 1400875) (lf 119858310889516) (lf 8781695136252470034526) (lf 1400875)) (node (lf 12101460469257547055112) (lf 954865381221662778) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974947) (lf 1130507971215212582) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 7969741118750436147220) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9739988966106397196292) (lf 9060286516) (lf 7453277323980437848090) (lf 9739988966106397196292)) (node (lf 12953460911) (lf 15436071014) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865737) (lf 1026937269984608340) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 828744803935240200) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14228299922) (lf 1026937272601968724) (lf 8560081973902582349860) (lf 14228299922)) (node (lf 103916399648923) (lf 1116987274044571692) (lf 103916399648923) (lf 103916399648923)) (node (lf 15369789603) (lf 1130500272620437512) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 7453340364479616499720) (lf 3522861) (lf 3522861))) (node (node (lf 12886220958) (lf 1032216) (lf 7969849220534656024624) (lf 12886220958)) (node (lf 5570650179) (lf 837769592020877366) (lf 5570650179) (lf 5570650179)) (node (lf 136355080093924) (lf 1130500273828397082) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277151) (lf 8560081960708442816524) (lf 3277151) (lf 3277151))) (node (node (lf 129205167055019) (lf 16643981364) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663117) (lf 1116994970223034426) (lf 1663117) (lf 1663117)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651)) (node (lf 102258473893899) (lf 7453367392674450538516) (lf 102258473893899) (lf 102258473893899))))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 909815095725998102) (lf 1597573)) (node (lf 103915728511147) (lf 128655343566906) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 105561572573248) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130512371275055172) (lf 8121147495) (lf 8121147495))) (node (node (lf 3020005381) (lf 9329164340) (lf 972868789715271718) (lf 3020005381)) (node (lf 30239992635415) (lf 8043600165833586163756) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 1053962166686400598) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 855771899257929736) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 8456421387) (lf 828755801064947750) (lf 48929945346057)) (node (lf 34638576148511) (lf 105558888153140) (lf 34638576148511) (lf 34638576148511)) (node (lf 125909316706469) (lf 1130496974353940492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211583) (lf 720657313635139596) (lf 3211583) (lf 3211583))) (node (node (lf 1351717) (lf 116553870278680) (lf 999907981276201030) (lf 1351717)) (node (lf 14295801989) (lf 100064014434358) (lf 14295801989) (lf 14295801989)) (node (lf 1126029114627145898) (lf 138001863934020) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3457387) (lf 6125012668180596998164) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 7969786155846221561878) (lf 4630585349)) (node (lf 3288719399) (lf 15435874376) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 9150620994035402981440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988130267224) (lf 1130531064315183192) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 95668115947654) (lf 981886982408585274) (lf 130854233047150) (lf 95668115947654)) (node (lf 105015642841239) (lf 9150449846254446313516) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523604059) (lf 8634112174264247173210) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 6272640657369000624136) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 125353386295396) (lf 7969849215037097885734) (lf 981886983751221386)) (node (lf 864796144299327646) (lf 981901273039798324) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 65428391780391) (lf 1103473178103300116) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211591) (lf 6272568601973985820684) (lf 3211591) (lf 3211591))) (node (node (lf 10847144907794593103878) (lf 1026940568519524376) (lf 8560181070686570725444) (lf 10847144907794593103878)) (node (lf 15436669062) (lf 8634112154473037873206) (lf 15436669062) (lf 15436669062)) (node (lf 16040943847) (lf 1103486373316771876) (lf 16040943847) (lf 16040943847)) (node (lf 3424633) (lf 6272631656766815633428) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 981879286095626284) (lf 747685509408800794) (lf 1105927)) (node (lf 12819226791) (lf 1032278) (lf 12819226791) (lf 12819226791)) (node (lf 5973401685) (lf 8456421448) (lf 5973401685) (lf 5973401685)) (node (lf 2056379) (lf 720657313366704136) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 981890277923356683) (lf 1044953871544025176) (lf 14161207443)) (node (lf 136352328261814) (lf 1053936877918928940) (lf 136352328261814) (lf 136352328261814)) (node (lf 23623090264) (lf 138003608412254) (lf 23623090264) (lf 23623090264)) (node (lf 3227943) (lf 7453277314084833198088) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 426008) (lf 909828291207708714) (lf 10805829783)) (node (lf 106115557171361) (lf 1035953265466703924) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 1130507970141470742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490133) (lf 7453223273088327909388) (lf 3490133) (lf 3490133))) (node (node (lf 58827831894059) (lf 136350985551916) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 1053944574500208698) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007699) (lf 1130525563401519142) (lf 1007699) (lf 1007699)) (node (lf 3408255) (lf 7453250299084138692628) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205143287027277830) (lf 116557561364532) (lf 999900282681540634) (lf 9740205143287027277830)) (node (lf 3691421747) (lf 819749693805723692) (lf 3691421747) (lf 3691421747)) (node (lf 5973286937) (lf 8412697198885266473044) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 7453160220494521352200) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 909828290805055524) (lf 1237015)) (node (lf 9224227824150620029098) (lf 954863182198259764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772442819) (lf 1130511267736879112) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 7305793433487435923464) (lf 3260721) (lf 3260721))) (node (node (lf 2617548835) (lf 100059182432280) (lf 8191264192615101841456) (lf 2617548835)) (node (lf 14161584323) (lf 8633913996089433210934) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084331) (lf 1130512368456482842) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440993) (lf 7453367388276404027404) (lf 3440993) (lf 3440993))) (node (node (lf 8633913991695816810634) (lf 12214403126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1613965) (lf 8634058113476532584506) (lf 1613965) (lf 1613965)) (node (lf 2056403) (lf 1130514568956166192) (lf 2056403) (lf 2056403)) (node (lf 116553869885451) (lf 7969885233938512265236) (lf 116553869885451) (lf 116553869885451)))))) (node (node (node (node (node (lf 286727) (lf 119852807421963) (lf 828747003898052630) (lf 286727)) (node (lf 26941055131661) (lf 126456051843126) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8634112156672061128762) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 138001998348358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1138699) (lf 119856096297012) (lf 8560199061995336056858) (lf 1138699)) (node (lf 12282388643) (lf 981879282806980652) (lf 12282388643) (lf 12282388643)) (node (lf 2031833) (lf 8486529211176512684116) (lf 2031833) (lf 2031833)) (node (lf 3293443) (lf 6272586614173472079880) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 119855827861590) (lf 7453340379872779288612) (lf 84023517546404981246148614)) (node (lf 12953559227) (lf 864793387331960884) (lf 12953559227) (lf 12953559227)) (node (lf 59930162520101) (lf 1130522262853320712) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473717) (lf 7969885227341442498568) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 126450682724376) (lf 972881985465417790) (lf 6644097059)) (node (lf 14161633475) (lf 8043645207327418089526) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 1130531060154433562) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 6124994653782087483412) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 12214255627) (lf 6493992586751244533782) (lf 1204363)) (node (lf 103915728511141) (lf 12885606464) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308436063486623812) (lf 954868682575216704) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 1130534361507938372) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 981884780365135883) (lf 101166882226224) (lf 253969)) (node (lf 11437512784544503578662) (lf 819749698637578284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675210) (lf 1117018059967332438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 999887087334047752) (lf 3162383) (lf 3162383))) (node (node (lf 3959644179) (lf 1035947770391609434) (lf 7969786164642314584102) (lf 3959644179)) (node (lf 96114251527134608588390430) (lf 1116998268757737524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 1130514566540247052) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 828743704692031500) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 116554004594712) (lf 1071975470918910040) (lf 10773348927598900822020)) (node (lf 56629748359235) (lf 954863185017077814) (lf 56629748359235) (lf 56629748359235)) (node (lf 1639370194860933164) (lf 118757994176600) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3309935) (lf 747685509006147604) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 7453340372176197894166) (lf 9463472261)) (node (lf 7449468971) (lf 119860995244116) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 116554004594760) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521933528) (lf 5534653800828964536328) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1543675923) (lf 1035930178205564986) (lf 909834887606386756) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1026915279751938092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 1035953267077333092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 7969741112153366380552) (lf 3293467) (lf 3293467))) (node (node (lf 19059130380) (lf 126452293746699) (lf 7969885243834116915238) (lf 19059130380)) (node (lf 175926223028272) (lf 116556688949300) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 1130512368053829652) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424585) (lf 7453178237092054122508) (lf 3424585) (lf 3424585))) (node (node (lf 127005875298467) (lf 11543150636) (lf 8191327255104513048646) (lf 127005875298467)) (node (lf 57730333745223) (lf 7822284280641524072506) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927409) (lf 1130534359360454692) (lf 16040927409) (lf 16040927409)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 909815095994433562) (lf 1122439)) (node (lf 11215908654132681342992) (lf 14630764634) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901719) (lf 1035953265466703944) (lf 8120901719) (lf 8120901719)) (node (lf 2007261) (lf 7453151213295266594824) (lf 2007261) (lf 2007261))) (node (node (lf 3556941843) (lf 136347495497739) (lf 7969741127546529169444) (lf 3556941843)) (node (lf 11585104751532957909034) (lf 8634058105779951190060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 909828288926007304) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 14227767320) (lf 7969903260431649685546) (lf 14966579355)) (node (lf 869299194305052832) (lf 126452293746740) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731273498697) (lf 1130525562327777302) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 7453232280287582666764) (lf 3490135) (lf 3490135))) (node (node (lf 90068884532267569981440010) (lf 589876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698504387) (lf 8412670162993851039802) (lf 14698504387) (lf 14698504387)) (node (lf 111830139851395718072385586) (lf 1130507971483648042) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 119856096296967) (lf 909828289731313684) (lf 119856096296967) (lf 119856096296967))))) (node (node (node (node (lf 548883) (lf 126453166161944) (lf 738678309885607958) (lf 548883)) (node (lf 26941055082509) (lf 105565599039546) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1053944575842664506) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 1130511271360757822) (lf 958549) (lf 958549))) (node (node (lf 614411) (lf 128651921014836) (lf 891802896910827556) (lf 614411)) (node (lf 1387172460461703204) (lf 1116987273641361452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905947) (lf 8634112170965712289876) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 7305604282303086018568) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 125353654517846) (lf 7969876235535350530084) (lf 819742003734659206)) (node (lf 1564735) (lf 1026922976333217844) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 1103463281961631756) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424567) (lf 8191264170624869285896) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 102259413696536) (lf 909834889216999492) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 864791192469504054) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 109412288167125515646877738) (lf 137999850668070) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539301) (lf 7231799298206673846292) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 12886040640) (lf 828753600967917590) (lf 1597587)) (node (lf 846773498580123812) (lf 128655746220096) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510599237843) (lf 1116998268757917760) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130791) (lf 1130531063107223622) (lf 16712130791) (lf 16712130791))) (node (node (lf 647215) (lf 1053942377691824182) (lf 104465953980478) (lf 647215)) (node (lf 105015777091751) (lf 9150422824656682041388) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 1117021358502264918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 6493992579054663139336) (lf 3293455) (lf 3293455))) (node (node (lf 102815008776339) (lf 1117012563684425818) (lf 909828290939273254) (lf 102815008776339)) (node (lf 106115691405471) (lf 119852807815220) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616135) (lf 1103464382010146836) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506497) (lf 7453151215494289850380) (lf 3506497) (lf 3506497))) (node (node (lf 125355869642914) (lf 1117009263874179096) (lf 7969876249829001691198) (lf 125355869642914)) (node (lf 56630687883331) (lf 8486484158687564480566) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324303) (lf 138004682506350) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 855771900063236116) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 819749699509993516) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1053958868151468104) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056315) (lf 6272523563778688778248) (lf 2056315) (lf 2056315))) (node (node (lf 5570256915) (lf 1116994970222805003) (lf 972886381901316166) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 954857684774584364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418591) (lf 1117019159881777254) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473693) (lf 828755799051681800) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 128651921178730) (lf 8781559997477323096102) (lf 2080595991)) (node (lf 21475369008) (lf 128649974693940) (lf 21475369008) (lf 21475369008)) (node (lf 128108608413863) (lf 1130488178931875862) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260747) (lf 891800696545394700) (lf 3260747) (lf 3260747))) (node (node (lf 1035927981061849222) (lf 11543314476) (lf 8781650087062056714310) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 8633941019886220738618) (lf 48933166948361) (lf 48933166948361)) (node (lf 958563) (lf 134702523793446) (lf 958563) (lf 958563)) (node (lf 3416479) (lf 828753600833699860) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 102258474123275) (lf 7453232287984164061210) (lf 1122313)) (node (lf 1369129474381430800) (lf 15301853284) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5973385289) (lf 128651317035080) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227967) (lf 5682272789415183171592) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5704687637) (lf 116557561380948) (lf 8560054952304818077732) (lf 5704687637)) (node (lf 105016045559979) (lf 1026915281496997932) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504023779) (lf 747672312786239496) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 1071957875511640072) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627843104918) (lf 15435874328) (lf 909828291610361904) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 7084387493895012302902) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 1130493676758532122) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473755) (lf 8560054939110678544396) (lf 3473755) (lf 3473755))) (node (node (lf 129204227498147) (lf 15301640244) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173196812426) (lf 981886979388653626) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007251) (lf 1130514568553513002) (lf 2007251) (lf 2007251)) (node (lf 94567328481304) (lf 7453340371076686266388) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1138821) (lf 136347495104523) (lf 101165808402454) (lf 1138821)) (node (lf 11068532859376786292772) (lf 119859250413626) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 981890277923422272) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 1130531062570352702) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 8456142855) (lf 101166211137574) (lf 1663115)) (node (lf 1499191) (lf 819749695013699628) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 1053958869493825620) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260681) (lf 747685508200841224) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 136348502523990) (lf 8191327236412815376420) (lf 819742003734659206)) (node (lf 69823350956087) (lf 102263037575220) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076771388835266596) (lf 137999447851020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 8781623031379431981064) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 105557948629016) (lf 1071964475802632260) (lf 12013887651)) (node (lf 15369543875) (lf 1026920777310076982) (lf 15369543875) (lf 15369543875)) (node (lf 1126030764498763978) (lf 134702926397502) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3359083) (lf 8191029990041315360788) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 1138774) (lf 828755799991205910) (lf 872488965)) (node (lf 846773498580074636) (lf 704584) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510599237781) (lf 981890280339488832) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543863466164312) (lf 1130531063375659082) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302663) (lf 954865384912748602) (lf 118759605141592) (lf 1302663)) (node (lf 135802102669479) (lf 864785692227010604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 8634103167064992415834) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7453223270889304653832) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 119856096591962) (lf 1071957877524906022) (lf 837756402512576650)) (node (lf 105015911309471) (lf 136347495497780) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808365607) (lf 137999447916564) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195205) (lf 8781316788803793485836) (lf 3195205) (lf 3195205))) (node (node (lf 125355869642884) (lf 128649974693912) (lf 8560199081786545356862) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 8634103147273783115830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 134702523777060) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3252619) (lf 999887088139354132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 954857688331354156) (lf 8781559988681230073878) (lf 13221666949)) (node (lf 11745452199) (lf 15435874390) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 125351037157448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 7453115184498247565320) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 102263910547514) (lf 1044946174962630730) (lf 14161191059)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967062686) (lf 138000118751274) (lf 14967062686) (lf 14967062686)) (node (lf 3227941) (lf 8191120055436793167880) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 136347898544139) (lf 828759099868315690) (lf 6375596055)) (node (lf 106115691389089) (lf 1053962166686400564) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266394310) (lf 1130496975025029142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391829) (lf 6272631652368769122316) (lf 3391829) (lf 3391829))) (node (node (lf 32438747504683) (lf 125355869110316) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527523827993837576) (lf 102260353335354) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974931) (lf 1130511269750145062) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 8781397857995132813332) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760533807327459983364) (lf 4832264203) (lf 882806692369694746) (lf 79791760533807327459983364)) (node (lf 12953460909) (lf 136355146301546) (lf 12953460909) (lf 12953460909)) (node (lf 48933972287513) (lf 1053958868151484500) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544902529086) (lf 7010438362724686807048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558232961156) (lf 1035944471856726100) (lf 855785095276511268) (lf 116558232961156)) (node (lf 103916399583387) (lf 837769590141796404) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772475619) (lf 134702523547656) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 7969849198544423469064) (lf 3178801) (lf 3178801))) (node (node (lf 12886220958) (lf 94561490010136) (lf 7453376415266868084784) (lf 12886220958)) (node (lf 6644392003) (lf 8043618185729653817398) (lf 6644392003) (lf 6644392003)) (node (lf 1925227) (lf 138001058578458) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 909828289194442764) (lf 3318163) (lf 3318163))) (node (node (lf 129205167022243) (lf 1032244) (lf 129205167022243) (lf 129205167022243)) (node (lf 13624713357) (lf 102263037804602) (lf 13624713357) (lf 13624713357)) (node (lf 2023635) (lf 138001058758704) (lf 2023635) (lf 2023635)) (node (lf 102263909990424) (lf 7969876226739257507860) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 1138823) (lf 11543863340) (lf 972865490509299734) (lf 1138823)) (node (lf 97318390292621) (lf 136351925076026) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 8412670166292385923136) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1130514570298343492) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 837769590141796363) (lf 1044926383753330726) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1117012562409111638) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 882793497022201864) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 9329164374) (lf 7453250308979743342630) (lf 48929945329673)) (node (lf 69823216705591) (lf 981890277923356724) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 1130500272888872972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 6051198665889813790732) (lf 3244351) (lf 3244351))) (node (node (lf 55528894341157) (lf 5771952152) (lf 1044943977549987910) (lf 55528894341157)) (node (lf 15369543813) (lf 8043735279319965663286) (lf 15369543813) (lf 15369543813)) (node (lf 9224444022773874507946) (lf 134703463268422) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3506539) (lf 7231817312605183361044) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 909828289865531414) (lf 1409392645)) (node (lf 4228259887) (lf 15704342600) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1035933475868033088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775456473) (lf 1130531064717836382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140957193) (lf 981886979388424203) (lf 891817190561988670) (lf 1140957193)) (node (lf 100617327796375) (lf 864785694911365164) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087583) (lf 1035947769519194202) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 828753600028393480) (lf 3408153) (lf 3408153))) (node (node (lf 8043618172539877081226) (lf 125353654730852) (lf 8560145025396877279270) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 1026937269984591924) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 1130496974890811412) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 6493929530858903093260) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912193109417990) (lf 119855223881752) (lf 8191327254005001420868) (lf 10847144912193109417990)) (node (lf 126457193447558) (lf 1035927978309894198) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943791) (lf 1130507971080994852) (lf 16040943791) (lf 16040943791)) (node (lf 3449251) (lf 6493992585651732906004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 765699907918315546) (lf 73735)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 1026940568519524424) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007725) (lf 6124985639985762959368) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 1116998270033264704) (lf 1044957170078908510) (lf 12013756563)) (node (lf 16644571321) (lf 1116987273641639980) (lf 16644571321) (lf 16644571321)) (node (lf 23623090264) (lf 138004682154094) (lf 23623090264) (lf 23623090264)) (node (lf 3260711) (lf 8191147077034557440008) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 12214255640) (lf 7453340383171314171946) (lf 12819112095)) (node (lf 106115557105825) (lf 1053967664244621364) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266164902) (lf 1130511268676403222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539285) (lf 7969732107153134878732) (lf 3539285) (lf 3539285))) (node (node (lf 58827831861283) (lf 11543756844) (lf 58827831861283) (lf 58827831861283)) (node (lf 12175256455500754599946) (lf 1116994970222919738) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007667) (lf 1130531060959739942) (lf 1007667) (lf 1007667)) (node (lf 3441023) (lf 7231916391796985692180) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9195012228) (lf 9060401204) (lf 7453340374375221149722) (lf 9195012228)) (node (lf 3959857203) (lf 864785690750517292) (lf 3959857203) (lf 3959857203)) (node (lf 8120901657) (lf 8486484175180238897236) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 7969669054559328321544) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 1117009263874179083) (lf 972878685588357156) (lf 47830836387863)) (node (lf 9224227824150620029082) (lf 1026920777309929524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772442787) (lf 891787500862357512) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 7453367386077380771848) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 102258474123288) (lf 8191327243009885143088) (lf 2885984291)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 59930564976683) (lf 1103492969715548186) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490145) (lf 7453376395475658784780) (lf 3490145) (lf 3490145))) (node (node (lf 8633913990596238000266) (lf 116560447045686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1810573) (lf 981886981804605498) (lf 1810573) (lf 1810573)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371)) (node (lf 116557561364504) (lf 8191246162823429537812) (lf 116557561364504) (lf 116557561364504)))))))
set_option maxRecDepth 524288 in
private def p36466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa435586810d0a1d2c36e81bd00220f7a9adc08d00c6060c99c935983c64d5e36d93558f921b9a98ed31d0db94d4e0319338a6a3376c6819339018648b29a7c6a70f8e1a729a6c20f04d54d2e048804701451a2e204840d1c511a263a280b10d161ac2002c6d90dc219f434486910e8600129a4c685268f1aac058534581621a9c355867d0d0a1a4439f8005800a01e29a1c7b70e7d4d0636c9338a67f018c0328dd8a67b05ec100533b9b564ac47055339830606f299bc373089e0eda99ac65b09b54cce0168200a663196c32c8409081a4cbe6fe92331bf54cb62c2837309220f92954c09325514c1604682070182001a97dd2331c59218e97d92e325824bbc98288631bc94cae32d840f240637c2991c0c501964b3c6b94863a5de4bec98288631b2934866be92331b01218e99192ef25f64c14971825d02be218c690532980ea0004081532780960202431c06b040e02f432c809710c6161470453258f921be2991d2ef25f64c146fb531b809201fa985c09701794c1697192c104ba01ac32e865b0cb20abc96a8343039602cc0b68165006206241f78d931b2236949828205040e346297dc25d00d64bec0c4930b2636057c6ca53218f6e1ada98fc6b7263b1edc355531b84ba024403580bca6331a2437f5317a62a36140ab8d4ea62b053c0a98d66800b00141d940078482196c32c8267254e1bdc003806100ca19f46ab8d610dca48cc0f185851ac54c4e045808d1ae54c4602881aca5f70974048806b25f602f2984c5ab15154bf66b9814f1aad4a8e04892a28d671f1c35952fb82be362c0af8d9325de097404892fb25fa4c240af816502da19941178205260a0fd46d2530f889e042a986c25d00d64c2e15781caa613097403581cb055e3792983c7a50d894c1632d86590b0a2b9c6b69303892236aa980c65d03b628842d58a1aa5ff19644ed89df0b56276297ec01b0cca097404892fb045e028a97dc65d0cb2064410052f98a560eda97bc65d06aa0abc19d52e9852e0d1497452f5a53a02f2979c04701014bc611e80630cba02c495386ab068a1a1419d86dd052e06ea977d2ef02be36ba977ce0d1b5e4bb61ab8170a5874b0c36c41b78cb64a9c95081b6a5d7053c08152e984ce48ac0dd52e78f8e1b62972c7c90d814b8e332865d0cb208cc11b809504b24b7a970c23725bf062c10052dd8f8e1cea96dc7c90d514b660af865d04a60d6419f529d8bfe17cc034806b059a4a7296bc35504f14b5632e815f06ae0cfa969c05125a3024405152cf82ca4a12966c05101454b2e068810ea5931ae436fc7a50dbd4b1e0818075258b1acc961c7c70d214b0632e86592567025495952bf812e0fba95ec6890dc14aee023807ea5731f743ccc7cf0f314ade158810ea56b1b8405886890d5d4aa632e865b25514ace12c81fc836f480c72041af835e006c0db52b18cba0ac41ab833aa55f197432d92ad812604ea955c18303754aa606c813ea54f099c952c0b10dee1f1c35352a3809e028a950c65b0cb2102c203929f9c6248cc71c529d8cba02dc05c8342a537158c2e65299a526371a94bc9df252b275426389d2a52706240e55291887203da947c61b0cee4a368f58636a51712f426e5289803a00c40d65287809a0202347c7d90d1e1f2e3e58660a50b197432d91ed812604fa19ec61b23d90cee19e80bb067506560c981950c0d4a0e30e85690c6d4a060948144a4ff186c3825253a4a61c4293ec7bb24f71f3c38152798c520eac22a52698cc2138493487cca4ef18c430982d30c9549463099250a4eb063c019527382da1362938c6270cf11ca63478729069549be1a582a924db1ca4386c7db0e1949ae26e875724d31f3c3bd47058ca219e2346c70506961a3439652678fb21f6c38052658522487e330921f0e09498e305863aa4c312cc336525f88ca0eac8e5525d82020aa23d8c7b10bcd1d663df87588ed31da43ed86c8a4b71dc43c08718a4b31d5492bc7db0ed149563b492538fb61ee2928c5710c8d1c3e346870f0551493e22a924d8eaa1d863ed8760a4971b34924c7bf0e09491e13a80bca48b00b40178500a487066412d81faa48318b4234810108ad48fe12c81f8a47b095c0fd523b89ba1ef43df877c8a43185429052398c1e117c2098426a46f0bfc9138095031609640fd5235831608840fc5233812e0e041f7523181a203c2917c0f1005a06ca916c26b24571b64914c7c70ded0c0e32e83090605489e32e8302a44b0c2c33652238e8215363d286b88a8b0eec2a2854d0c0d48863308789243f1efc3e8418f831a063c303521d80da0ee290dc0970cb20fba90cc15d02e1485e06b84229f2f400c7cb84491ffd485625e84e0a42705740b952118916480c904520f816e05d2326c6130c99483605d8174a417196432e8c0ea413340c2488d08a40f05840b9520580da0de41dd520382c2135a040c0670101480633083490f9a1f3c39551ff8c4247f623f863aa3f712548fcc6610ed247de3ed87caa3eb096c0fe51f3832207e28f8c60b0c72144c3dd87878f9e1e1a8f7c6050bee058c0b282caa3db18e433b91eb8f7247a63ed87d8a3cf038409c51e58c16188431d51e38836107401951e18c1618ec2ec828ea3bf195c141831105cd477632a84b9082e12528edc46708f630528ecc46708f62e4a8ebcc2f08ca306a31bc60b0c6d) (ReplayFast.packedGroup 6 0x1baa94bd2971a6d4fde3228486a7eb01b49f9c37907714fc602a80f0a7df1ddc35153ed82c205d29f5c22904f14fa6048822925994f9e96c8d74a7cb1c0c39653e38322095c10053e1a7be26240758b42a7bf03a407789aca7bb0f146bd53db8dda004c9ecc7770d0d4f5e6b386731ad54f5612881caa7a718e49e8c6610f761f3c3e653cf80fe006409e53cd816e4c6a9e5c0692793034408953c784a24a4a9e0c65d06aa0cea9bcc61b0c71356e9bc8dca8f7b1f743b5c7cf0ed51ca62638b4e8e234c8437446798b52173231dc7290e2104ee32e8659143a04ec5178a79062a0d2c9e0872a827719e431d813b1af20d5c6bb413b8cf2196c32c88430cba04ea31dcd5b01fa19e432c865d143a196c53c88430bfe17cc187831f14120b2c169836114ee27cc31d813b82b604ea381c7bf0f7918ee32c865d143a09fc53c861b0c1619943278d75278e18ec3dd87cf0e061c4c14782ed033a08140ea822f13b54f1e32c847f12e147f635780b09ab719644f986590cba2874308827f1ab64f1c1484d5b9ab6196453c865d143a09fc32787010fb61c441748315145e206c504870b0e661f1430882d314ee25c430d91fc8cf3196432e8a1d14f2199433c830f062a0c7c5178a0906ca0b4c53b89f312e2182c30d827f27920a4438587330f8a47f29e4c659278f03a44b84d5b9ab64f169548d768fb31d9c3c087e28cf3196432e8a1d0cb6298c53c864f14b2189426386790fba1f3c38987d88eaf1f3c3ab53c18f9e1c4c9e053c38c2209fc14853c18cb2197450e864f0fb14efe1f78e12a76b08046f353b3868a196432e93b52766482a914c6e52452099a9ddc6590cba4eea9dec18326b34d6495553bba76a2f3a9dcc0630cb2197495581bb267a35ca9dbc3551aed4ed632c93b506220c7c62153b58cb22f0418a8b8aa7670c5c5be53b183ce1ba437387b70f921b7437c93afa5560c5c13753ad8c4a130c33c53ab84fe0a3a9d4ce13081238629d3c16506854e6e1e8803d00f14bfe0ad92aea553058c95452978126196c32e8a7181a604f240dc283063e0ba23ecc2e904fe27ca2fec7db0fb249fa095c265061e196c2fd85f30c9e196432e8a71252e4bbc431824113be272c4ea89db103a206c97f939b0b5e15642b089dd0ac648cc305861b0ada275c2d084eb0bfa04ac4e3935f8c1609fc17487110fb61ee431c412b82564a94061935ea61f35cc2c28d808bfb196c4ea865d13964a7433185eb0c9e17f40418049009a271c220827f13a210548fb5209a41233a2265c12b0996361294bc65d04c24c3c19f8a710cca09941b59323252d4e9605e9381802e0202991c65b24054a5e32d9296a61f29c432d816d252f4a5c70552ed847608f46e452cf80c237c46f5932302ae4c3a958c40b080e4e02538c26514e24de413092d50cba4ac40b28343055e363a958c65b13aa19744e5812925aa35b2538d2b114e2098496a92cea56f01a40b492b6a5634b04538826125aa4ddc6c88261047a018c32c85c30a5648b499c4a7194e20534958806725da4a149bac01900fd4bb6033814d0102006497692b726494ac632c89db25de08f40dc80632582196c2fd85f30cb24ac49d28d90a64b4dd46a952b194e24bbc96092b1274e4c9497e53a7847a06e4031865b0bf617cc32c93a58b0a4bfc29593518ac248cc9a84a7184ca29c29ccc0b125b61b9a9cbc7c70dc934669cc8d191a394e0e03380848d0b196c32c8def246637aa33ec063048202c435586850dba1a9c33e86f7270529c69bc806325de0904431865b0cb217ec2f9939727124ddc9d28da5246615846d0840d0a7e20fc53892f11b224c0495253a580c60904047840901621a9c355867d0d0a1bdc36e93a51b224bc604a82590cba19640fe8201040605ec97853a580c609049c1c65d27064aaa9d1c1830a7e07029d0c063255606fc29f8deaa73f1edc36e539d81860304670539b8bf617cc97f85710ab14e6610782071b654e5e9c492cf80ce01fc00c804700924b3c9cacd171a6e05046b6539382d24e46158938ca71f1edc34a538d80d204529c5c65b0cb2340c9198d00a6df018c9b7537990c64de49588d8ea713057c97653878b0a376a9bcc86326f2372412c936d1b1d4de64318d5526f2363a9c1c29706760d1413753819bb648cc6ec5379811a218c9bc92ef0482197432d815f25aa0d5c05c833b052e4e0c9c09389270a103c9c353898cb6055c9c3d2031bb94e1603080b1263e042a9c0c65b0cb24e0426d8dd91bba48cc6ed858514c6131c53c53838186030467892bb1a354de606280cb26f14e0632d844f09b637729bfc7db0e214df6298853f1c5d4dee06180c107ea33829bcd2cf1ae1349632d865924660fd46925377818633aa992c165255d1a7e992869ea6eb053c6b653738dce4c96992826a9a33081468c5371809202029b7c03900e94db632e85ff0be6057c96a82cd06854dae6ed853f1c514da63e4869ea54b4a94135536787ea346a9b2c29725554d8e32d86591ae2360429f92331af947de2f3866123ee1eb2347c68f0cf14d86305868f24fd4d7e9088ceaa6bb023c9af806302d24cd46f8865d02a64d7405892a70d560d14342833b0dba0a5c0df535f80d2030c0608cf3257634729aec169266a37c42488153011e018c10186810162030c0608cf326963472340c08f00c6)) (q (ReplayFast.packedGroup 6 0x6e46bc808b276a03f40a680bb00be196c32c824b081e48aca22940b037a1b843bb86af0e8602c41bb80bf1c26348c2489425186651f62c28de6a817196c32c853f1c224c169198e13092228a2915c24b00be030ca294cd9837235e404593b5029a02ec059805f0cb219741b09445018608f436f8e19081e4a9c10181fd1bce4c141028d23259a36fa36fc23d017619642e1852b037a1a1e915826e868f02ec07e82a5291e0a745e581b926da35b436f8347047a090c6c98d9104ee4b021a3c1b91ada022c0a680bb0166017c32c865d1b2a0d546c980c3068e36bc2e1852b04de1bec3db86dd037a4ce499e4375840236421a3cd93081e4bc433e8d90853b03f40dc80bb291a0a9414e8d7926da35b2152c16102da366214ec0bb01fa5234a478345179617fc2f986df05a2518c14e823d0496502ca22429da8c60a9414e93b50196017c1ba81bd0dc21ddc3a183771c26101c1a343778166196c32c923307de38441b6844f08160eda1bac0bb016e196429585c31c3214fc1de8e1085b3191416c434799b2022c0a6805f0c9e1abc34380b1018651f41a380130e560dd41bb87af8f9e1ebc2f35463a76a032c0a6805f0cb61964a3181bb0dc21ddc35d810b089e38449198e130922130c5d95463847a092c6fc940b8b92386236fcbcb01fa02ec32e936d06760a5c35c823d0496518c6c946b980be032c35c8da5080e022c0a680b700de519c37087770d5e1a1c35d80b12812042c9bb8071089e3684a05817d07720db400946b9829a02ec059865b0cb2197491983ef1b4200c422782010216364435c82430dbe4aaaa47ce1526da36aaa46cbcb01fa17fc2f9830f053e0b44a4553efa7de1b82a45c65d141a522618a89f8a90f36140b08d6ca90b19745c084c716e92f2e07e81b9017602cc32d85ff0be6196432e8d711b1e4db40b082d11baa37745e5945f0922376c91983ef1bb200c422782011b920b945ba831717ed517e32d865d28be0c4418b8bfe9797363c0b08ddd256202ec07e936d1baa17fc2f982d1037235c4045814d0166017c32d86590cba52146e4820103fa00c410183ef1bb612445c382771b96030c11f92a6970f196c32e8b87186e0c7c5e554859b1e05846ee80bb01fa4db46ea81b91ae2196c32e82e5290a2f4c5e584c71791521605d80fd1b1e4db46ea824502c2377495894851b960d846e95485837235c4045814d0166017c06192a72907080c10382051b63346c9668db0a8df017ca374db39a3a4fa46d9548184ee0d9aa3fc2e5064551f601b803d1a460ff470753b5817602cc32c865d02f6060c9da54798cb6134aa37c03b00e9513e6fa94151b8d4a5e2e18e02837306e40ad80bb0cb25064a3c944f252e103c20592a10b8615546d0544f811a02240478d1d28270fd46f75297a832056c94b8d90a81f17246f1529782b64aa4a079413252d503ea379479281e513c0b2814d017602dc059805f0cb6196432e813d005a00bc06283ef02061ae43d286ad0e8202c41228247039a384c70c852b0aaa4cdc708546f82b601bc9bb80bf28de364aa3dc245047637e2a37c1230276056c68b83f528de3692a3cc15b02ce36aaa3bc0bb0cb210142048e2d1c8251d62aa85c2a8e7161471a540fa81e06e60dc815b1b1d4ac632d8659256151c61268df4a8df1614a31546da8324a4c6d952f9817602dc059865b0cb2384c91983ef1c2200c41b6844f25f2074aa07c297017602dc059865b0cba503c0e5546b889e2fda949c0bb016e4a4a94cc297017602dc94c5469817602dc059805f0cb6196491983ef1ac200c41b6837b03a6357c2959461878a0ecaa26c52b0399511e33985ba94e302ec32c854b0b8506e6954944d02b601bc0dc8a7126ee364a538d44702b64aa40a680b30cb61974a308249258e504c5385467817602cc32c865d255606ec99ed33d1b214b1e02f93290eee1b840dd800d00064b1a0dcc15b02ce06e46d5532980be1a6435d9328a8cb103c95041b9a8c2511c95481650bfe17cc0dc82d128ca283298ed31d037d51960ad867328c717246d7546182ca056c6cc545f8cb619745d9831516ed51762e58e3ea8b736949198da0a8b302c419394578d5a51563d28720a88f511ca27545381621a9c3e386f704dd51461018278a89f4aa4a26c15b1aa5512ea128d12a893196c32c84070816358c9198d60a88f056c0b2829f1b3151166fc829f1ab1510e32e8253274d4b6e00980b125b619faa20c6af03c250fe3bb86eca87b196432e8db51bc64b7e04a92dea87701549185435a86a3622a0ac18b282950e60348112a86f01a40b58110a86b0b946fa543387de37f2a14c06901a250a2a18c1af0366062c119542f849e3722a16c0d1256d50ae034942982ba0442a13c6b1076a1d163938744a84b024432c865d043e07f2a11c72328431ddc363534fa69e02c2a0fc18b0359507635480b0a837378c1728df8a833025469b5417a7ca0d3aa0ac6590cba025410d81fea82704646a9541184be1732a07c02d0279503613b8232a61b0624986540b817e364c6c593e91a2d50260658102a80f0b940f05405882e12e424b54038cba500a9e3c06b278d500e0b28253067d500604681e0a6f3182c9bc53ff862a0d229fec6650cb2197411b823527c7093c1004d378cb219749f14a7194e234da9fdc7dd0e271f3c38953f98f4a) (q (ReplayFast.packedGroup 6 0x17aca25815d26560a8c20b8bf6a8975064332865d2526362c117943d840a2ac2995c11328d2358a151c2a3053647da2f5c0b30bd6196c2fd86590cba183466d8c0525260fbc1cb852688a34c4c0a6864f0cba36446b98cd7265605740b080b11aae37c435486ab0d5a032c33987c90f6e1e9436086b70eea112c342844f02160c445fb444b8ce6032c24885810af604b426882e308a2112c8fb53b3a626053432d865902764ecc14b943d1b224cac0ae81611aae37c406593850ce6113c66184910d0950f6172943ca89310340b0922aa88b48cc71a543d8cb2197450e52f9a8324c4c0a68cd9854a36646bc8e191bce38540ae92fb1aba02c406586a90f921d2c66c92f8841308248fb52f9829a4bec05886ab0f6e1cfc32d86591c264be491982971c22502e2279384a77f16149df468b8d1638c42028e38a6db38540b58d5c9a431a9c058434787ea384a0dbd47b047e379a089c1b702ba363c0db815d068e36ac0db815d0372044c6b64bcba62635cc0c1873a86eb196c32c840708163482089cbcb0176196408985c30a5606dc0ae814d00be196c0458375267a1cec203840b28b54cf606185c91b250dd605d80b30cb219740bd818306e94bee32d8659080e102c7098d55a46638425e5c1b702ba05a45e582491b312f2e0db815d1b1d044e0db816902260dde1bb824b049a37521bbcde104923862089c1b702ba36bc1bb81b702d20d1c0dc865b0cb2044c6ee8e151b0a2f2c6f882e51aaa1024206922ba5f638d26aacbcb1be2060c0dc8d8501160534059805f0cb6196405886a90d561f243db86e70e7e079c2c28e3524660fbc716836d06f614fc61bd4611c452f2e0dc8d850116053405d80b70166017c32d86590cba0804018817b07de38d4204873b0a5614fc1dd8e2c82270ddc0db815d029a017c207811317964db404580b10d561edc39f8d551b1e30dc0ae80bb0166196432e933c986f103c0a6805f011602c435587b70dba19940b4815d06ce1cec0dd853f052e48ac3398c371b4a1244a2f522b8a5602ec05b80b30cb219747088de7040200c41df4c378116103c32d8c3724564ee62488dfca6db06dc0ae81b91ad92f2e0db815d03722f2c6b64113881e0ddc0dc814d0166017c32d8659022604ec6b8936d262635cc98780b10b0a48cc1f786ab26c635f41b6837b0f6e35ec39f9460a6db06e40a680bb016e02cc02f86590cba0804a12803102f63454044873b0a5614fc1dd8d7c8227103c1bb81b702ba053405d80b70166017c32c865d011602c435587b70dba2f2c6c78d91040200b4a33829702254ad61de85cb0ab136ce32d8de71bde19cc2488cbe9aab02ec059805f0cb6196432e83d907de00c41b6837b040237a46e48d310d092f2e2078377029a017c04580b10d5a1e9439086ab0f6e1cfc35487c90e9606dc0ae81690166196c32c8bcb24660fbc1b6837b00be363c6d08d9d1a6314fca304bcb8116103c0a68bcb1c26336624883e38b0a0f8a5e5c65b0c9e196432e867305ca2ffc1948c0f0922123c2c1857d1bb6336c150c2a1053247da14ec65b0cb2197414e8d98899b16145fe4377836e05740b48347037202ec32d86590cba030c05f8d6d1b3236ac6d78d931a2e50941fa8d91053b3694172858509222ff20dbc347036e06e40a680bb0166017c32c865d1a9e35546b3808b053a51241bb8d57040200c42668d6b04962f2c39d80c3017e512c6ac4bcb816e14ac29f83bf1ac113360db81b91a9e0d1c6b3865901763554a24829d0116053402f85c30a561ae439d823d09991cee95a81bc86ef06dc1a38d672892355414e81b91a9e022c0a680bb00be196412183771ad6170c29581bd0dc21ddc35780b10d73030c266c5c91ab10dde0db8d55068e359ca2481b91a9e02ec32d865906ee358c2488585198619cc6ae936d1aa50dde14e81b91a9e022c059805f0cb6196491983ef1ac200bc00e836d06f614fc6af803d078a0ecc39d873d0f8e1f2439a867f071e004c21280c901e634c21a3c1b702d605846a9429d817602cc32c865d02f6060c1008d56836f17fc2f980fd17960a741a3830f053e0b4466c81b7099a02fca3c829f01fa1ae4065829f049202ec059805f0cb219741bb82e50dbe06ec0bd817d040236cca1e46df829a1b8436e87770f6e1aec38f810b09860c9a266c29f19b2032c0458249061e03f40dc814d00be51e40b786b90dbe05f40dd86e10dba1ddc3db86af0d761c7c058810b099a0c9a6ddc65b0cb21024206945a8d730c3c0dc865d02de382c6ff8361170e04a45b741b797960a741a3829f01fa17fc2f9830f05a23364124805f018636ec0db94791c82022c124865d0d7237c417289f88d73053405d80b30cb6196432e820103fa00c410183ef254e102471a41b780be092414f80c31b76336404581b9029a02ec05986b906ee06dc339840f28b14c16a2b80b0836f196432e81b7286a080c0fe4dbb817619642e1852b0d0e06fa66cc2490372053405d80b3290e4ee436c86dd0f8e1edc37b871f064e19cc6c485c91aea030c13746df81760ddc172943d0dbe0d840948b868dbf3794a0a8dba86ef196c32e948516ed0d1e0dc83471af236645e593b501fa17fc2f982d101760a94a47829d00be518c7028cd906ee3864982944501861b7a982c6590176170c32d85fb0be6171c982855c86ef) (ReplayFast.packedGroup 6 0x36ac079865b0cb21244a2d53dd8cb619642e494651c5a51dca22529f8cb6196494f53458cb619647088e15246612447094dad8d0a12446f840f38372044ca0c9313029a017c6b48dad01e636246b99345048e02c2996c5851c2503ce9ee932d01e635a408994190cb619640af8cd91bce3864a198d5d089e384c2c2849119394db66f382471c314cb60798dad1ad206e408994192626053402f80fd02d24db46f38e19048e02c435487c90e9650cc9968e12a86706e40899419262636b40a6805f01e635a470c8de7048e02c405d80b70166196c32c83ef186e0dec70753dda7ba001c0899427a5ee36529eec0f31b314f5e989865b0cba4f745ff812d01964f5a9eed43505ca355c6f88673089e13429d9c67306514d166d68d69022606e405d80b70166196c32c929907de30dc1bd8d7aa5f310e42444dbb8afa160c15140f38372044ca0c93131b5a053402f8d691abe02c435687a50eea03cc94c92f91bea37bc6dd9292a6570f1403c52f99ad203cc94c81b9022650649898dad029a017c6af80b10d521f2437382e52656078410192f8a65735a408983a5000e02ec05b817b0bf617cc99581cca5f335a4079929905ca06e40899419262636b40a6805f1abe02c435687a50e420e9400380bb016e17ec2f992f92657172c2ab52f983a209e414b834506454a8632d865d17fe2fdc248844f1ac54a66089941903724a5e09d930f1b110f962c283e4a527044ca0c8d909b7705340ae81611aae37c42278673092213426afc24528e103ce6d68d690372044ca0c9313029a02ec05b80b300be196c32c83d907de0fc41fa80f31bea37a41268c37016103ce1b6801d005e00c46d68d690372044ca0c9313029a02ec05b805f048a02c40798c371c4e35ec33982e51abe05746ce4d5f8cba51ac6af4c378d561edc39f836d0062017c1e2944d076503ce0dc811328324c4c6d6814d00be091405886ab0f6e1cfc05d80b701e60584a268c3681e706e40899419262636b40a6805f048a02c435387c70e6a367401e83c5071e109407993949b5b35a4206840b1c8205846d74d698b92001a66cc2a51c2a057c6d54689a5ee382a003c0070d1237e40af8d928d13044c00380bb0d124cc470183dd1bf6102c6ff81611b251a260899419000e378c12281b91aea4c4c0a680bb00be196c32c80b10d521f2436086e70e961a246fd92331bfa003c1ee8e0314e316141f043dd8cb251d2007c24505ca003c008812d07ba079a344c1b90226506498980071bc609140a6805f01621aac3db873f0166196c32c86891c020f2c53883b306da0dcca194a7181761964295852f252d1a260dc80071aea044ca0c8de305ca29c470186891b252f4e01881ca8d1319740ae81611ab237fc228c44f0ce62fda003c1b902265064989814d017602cc02f865b0cb2001c2e18a710a561554228823f17a605740b0868901621aac3db873f19b234fc71f8d69266e113c71b83b706da0fba69fc3cb0bd533660dc811328324c4c11f814d00be02c435487c90d8235f47168deb1ac20b94065812d254a12441038d251c511a2608994190372199432e86891afa38b46f58e2f080e0b947148d2507ea0fc410382331c3a0f445544689822650640dc86650cba102c20294871be238fc71a82e507960fd469582330d112f4e228823f0cb202ec003811314e2170c2aa852b03725064989814d0cca19746b68d911b5a368417283cb0bd610146d283f50466345c344c207155117ae02f934488a3001c08980bb0cb2170c2aa852b14e206e4a0c9313029a017c15284511b2236646d68da11b5608ec0b483cb0816354c058844f284d11461528007022602ec32c85c30aaa14ac53881b928324c4c0a6805f02ba057c6ae81b71c2e384470a83cb089e102c34483b4800f06e408994192626053402f8863036e336422881132832218c0db81b92626053402f86650cb2197494c85eb0162001c3558d6d1b220d9c3db82e517a62f3c39f8585265517ae2048dba800f05840898863283206dc228929903724c4c0a6805f01621a9c35687c70f4a1bdc39080070ce6521c6f882e506460a5c94985eb1b89001e0dc811328324c4c43181b7029a017c05886ad0f4a1c840ae8451064a001c6ab82e51a9d001e0dc811328324c4c43181b7029a017c05886ad0f4a1c842288327052e0c9435387c70dee1a440ae92990cca001ca369293007608bc13380751a3204649518d3e800f06e4089941926260534172813b03b6001a94cc1b902265064989814d00be36bc6fa943502c2390495080b10d4e1ab43e387a50dee1c8419192990bd7081413344518226506443181b703724c4c0a680b300be196c32c92f908a236246d7943502ba05846b58e4101964a8405886a90d561f243db86c10e7e04b42488e3924660fbc718836d06f6113c1d883c51c4d114602f81b90226218ca0c81b725f24c4c0a680b30cb619649d984510afa16142c18dbb01621aac3db873f265617ac6b694871b02057491983ef1a9e35f41b6837b089e4f741d8532b9b7602cc02f865b0cb219cc2d58c3702c2369491983ef1b420db41bd83b3078a367261bc0b300be196c32c8e3524660fbc716836d06f630da6ddc65b0cb236ec20794488bd70b9432e865b17fe06e408994192626053402f864f01621aac35687b70f4a1cfc3908329052e)))) (q (q (ReplayFast.packedGroup 6 0x382e10481290116017c71a8e0b0472095412f826104b637fc6ee8e151be2030c0c181511c3a38b470f83db2762482a70fc05f01621cec353852b0f8e481434885c51c464e6c71f4e1d880a1cec29a85c51c7d382e1048e350252022c003865d0b9217146ff8dbb1c7e37c4705931500d220b405e4e0b8476030c32c85c30a56017c6eb8e2d07ba37740c193390e761b741ed87b70dd2079a6ebc0c3080a34fa343c68725551bfe1aa8e0a8413022c0a986ff0472095412f826104124d146fc8dd525ee171470b42098dfe123c24881530252022c32d8659041248cc1f885c52526375c70e83d11c5d375e1e583c51c4914ce02f840b269214ca372c0c3017e347a299c05f0e7e1b741d983c52672375a296c49102a6022c02f8bd30d0a37a405f803708164a82104c25b04be095411c805f0c9e336c6f78dfd1bb6030c0c185c10b8a38dc97b8e29240a387c01e83d100f21a443e386d90dca4ce40dd81e10a6614b414c8208a5ef030c20585351a7d4a861e280f381e602c2415c3c50bd51bfe24881530116001c02f86590cba20ac2e185c90a5636ec94c8e131bde37f419f80c304760d1413786fb0dfe1edc3bb86dd0d5e4ce40588ddb08160f7471452998cb619645ee52938cba12f45f04853a5b237f2415c4910252001c32d86590b8617142958dbb25262f7400385c91b761974429882b0179214e6fe86650cba214a949c49102a6022c3428bd3281e37cc20580bf047e34fa6ddc6590cba02546cec20100463472429c0911a4e08cc10388529a3b025405e4bdd812e1ae61f780250179112e102812a8773197404a865904b60804018865b07dd0a762fd85f30cb2025469b81b984b6044e2e185c50ab903ce355938f00f1001e0dc8007018602fc0798d751a2a0fd42e4929881e7001c05f80c3022602ec32d86590cba03cc0af81610896349414e845107721ae470a8e351c820b9426646b9853a197432d86b917fe130c5f746b981e6057c05d8113000e030c225845107720b9470c80bf1a4a384c2c28d232832506c14e865b0cb231841fe85cb1c1e0f4470b43b98176044c00380c30896114414e80f302c2057ca0c80b70cb6379c6f58df11bea19cc63283b9077a0de42a78de907a237ca228c3dd0b9237ea14ec44b01e605840898007018602fc14e929f02be4d1469284511c6a19cc6938dfd283236b4172865d17c20ff42e58e1f07a238da228c44b01e605840898007018602fc14e929f283236b40af934505ca12442c2800702c202fc69580c31bfe196432e8bdd07fa172c71183d11c7d112e079816102be057400380bf0226506432d86590cba1ae42258d131b3a0b945fe8bef17fe36ec2c286731a3a11446b34dbb9c82113c6b54d9d8cb6196470a8d5d1c32348c22783f5265a3272689c65b1bce355c6f88df5089e19cc650444b8d7203cc0b0815d02be001c05f80c3022650645e98d13068e0b942288d1d0922112c6ff44519ad211446c5c3f51a55114632e84509ad30fd46964d1d9c7238d433992a08897044ca0c8007017e03cc0b08bd302be0d1c172815d1a26032c35c80a903724c4c1b984911c8234ac2c2844b27d237121a3ce151a4612441a34d13a89a0fd46894bd39be2347424894128d7303cc0b0815d02be001c06181132832196c32e86b917a61724a0d8dff089e2fba5e9c007018603cc0b080bf053b172468f8dff07ea4ee2079c0070186044c6c99427000e02fc68b83f51b4a03cc1b883fd1b3903ce00380bf1a2e0fd46d28113283236440798daf0b0a030c6c980a903724c4c6cc829d05ca36ac0b58d530196112c6c5818904524c42225c05f007605fc9ed81e681e74cf4003c113037202ec32d865901e6001c6be923307ba4a62003c0f3000e06e408994192626053405d805f17a635a40ae815f02c2512c9ee80b10d521ab43e487a50d821b9c3a587751b760f7432c865b1b7648cc2258da125ee032c09682e5286536866b58da11c31112e32d864f0cb2335c6f386851aae37c46fa86730896330a6ddcd611bd638446d0c0cb05ca04b26b4cd691b7605b45e980f30cb6196432e92932892368491993a905ca2ffc5fe85af1b5d51269498d690176044c0798dbb02da512c0b58bd303725064989814d00be196c32c80b10d521f2436086e70e9636bc6d0923325ee032c09682e51b314bde6ae8d63001e0f926ddc113283236ec6b480bb01e6512c9778247000e4bdc6f24dbb9ad2044c00380f327ba2f4c0dc94192626053402f80b11b764bdc977945b28b2196432d92330372044ca0c9313029a017c05886a90f921d2c5e9944907ca3822a24c0b72891516e0798e06a8b3044ca0c8de49b771aa43e4874b2626196c32c8d911b5e36ec7089457a46650ce1f18e129b77196c32c865d05ca36845ff8bfd246619cca3946b18d6202c25e9c0f3000e06e408994192626053405d80b70166017c32d8659286605740af8161268a512c6d693dd01621aa435687c90f4a1b04373874b0e4235a45e99233253e5134172864f14e238d466d848f0ce6482c6dd8328a89b359c2488d62a53f3904248929e97a750646d682e50cb619647188e2d092219cc714832907de0a5c5e9544ba89609141238e1107ba3862a25d4191bce37ac1ee8d5ea8930db41dc54358d0a10246fa536d9abe4db2a19d479286529c60078a70a867) (ReplayFast.packedGroup 6 0x390412386590cb648cc716840d00be02c435387c70d3a14cc6ff83f50a5a34aa299c6590cb648cc7208e2d081a091c02f80b10d561edc36e85331c82091c716800700be17ec2f9865d1bba15840c1853f0382231414b829f022a359a151c2090362390432c865b054248cc716840d012e022c6f88d371bba092c29f85eb054638540a885368bd706c46f882a10186382c1278dfe8a6f14dc32c865b246617ac71645378cb2196c9198e2d078a0fc471142a1841206c4720808b000e196432e8e350542030c05f8dab1bfe34ac96c80911c2a0d1c6f8858505ca232429b853d84a202f229bc0c31bfe02fc69583471be202a47208ddd0306079c37487b70dba14dc298945c8a6f02a402f93388997377472085fb0be6196432e8e2d0ac214fc6034347849e5092150c2090362390471a8409054238541518df10b0a0d1c247cddd0d12218a1a3c209036239041518df10116048c32c865d068e37fc53c867d099628721a3c0070cba094c37f833e8547001c02f86590cba025469b8259258237741008343067e080c125817b052e0d140dd86d90f8e1bdc1338dff25b236aa150c20903623904204808b00be054412680b10d521f2436086e70e960a84a0c8a711be10a8610481b11c821024045815100be093405886a90f921b9c6ee82a11be21614172818303cd0a860d88ddd04123904204808b02a2017c12680b109260a846ff8095049a02c435587b70dba337432786590cba4a9410181ff02f6062c39d81bb1b8a14f429b8299042247da150c0950d4e1f1c34e81b10116196432e824f284a07f469582030b0506c61048007054206c4151848f0d7202fc1a3825d25311ae60d8820905420a8c2478391048e51940a9808b00be02c435387c70d3a1ae44318df90a5a0d1a35cc2a1054614ce00382512531123e0a9808b05ca123c1288e1f012e196c32c848f07de00c4128824528ca017c05885330d5a1abc33987a50eee1c843d383290b760a5c035852b039d14cea32824500be02c435387c70d3a380c6b4852d840e160a151c1b10542082429682a30a6602fc1a382531c3d14ce10482a1036214b41518391012e196c32c83ef06f60db411c923328ca054c045805f01621aac3db873f17a6094c35c85330a7e1cd25e9c2090722017c9a28dd51a62383a151c0970cb619641f7837b06da08e42f992330bf61584a3281530116017c32e82e5054602c405f8d251ad219cc605853f26cd0a8e32e82a30ce62882415cdd90a5e172c6ef42a38d561edc39f946500be38c471382a3078a131c1d847359ab6374a35cc3911c22376433e8dfa8a5b0a84247c6590cb6025c00386b88547197451041b18cb20a84104946502a6022c003865d03620e4415194191b5a379c12e83431c160a5c1608d570196113c9c2812917e616c45fb42a3841206c41c882a1012e51940a9808b0cb61964151848f0472096412783ef268a37546fc837b0a7e030c4158e0e891f0a8c150865b0cb2025c32e8cda87234bbc70c42a3841237d46e4824b0542025c32d865907de0dec29641b18542025c104946502a6022c02f86650cb61964151823907de00c400e836d06f6123ca0c82511b5a37a46f1803d078a030c5e980b101321a9c11987c70d3a1cd404f83911a32140c0d8448f85420a8c11c848f049e357c70fc3f50dc9357e10486590cb60a84919809707de0deca3281530116017c32e80b10d4e1f1c3488c370ce604a425c8bf6986f017c7188e27007a4caa247c2091bea123c05f8bd285470a8404b820928ca054c045805f0cb6196470582a300d650646d68d5f01620fc46f48c3707dd382e04b80070cb2197405f8d9d17a50a8e104830f06ee196432d82a1012e51940a9808b00be197405886a70f8e1a74151848f19b7080401883ee8b0700dc04f448f8ce60824a32808b02a60c3c1bb805f01621abc3bb87a71b5a372429f85ba8547025c04586590cba37d40fe82010406062c6e383f50076027c69642a189220824a328153011638e41508e0b1bde0a8c709825d04a6214c71442a38922382c6f782a1047202e41048e3919b6123ca3281530116001c02f864f0cb219741728673181e15f42c18e1f04a237f406180b10d5a1e943908329052e0a8c7174e1f8412124471c86731c1637bc17282a1047202e40a980071bb6060c70f8297053e38be08a944c9c3f017c194871f0f6e1b740dd4e0b841251940458153054208e402f8491049e37f406180b51a6e38e412c8e130ce602e4469852b077a4daa469c0b10d5e1ddc3d385ba854308242488e39091e51940a9808b000e017c70f8def048e234c709885301621aa435586ad0f921edc3d286e70dba1c8470582a090a7030c4298da491a737bc32e82e50ce6235c46980bc9c17382c4314e259c7217ec2f9865d1c49387e10484911c7251940a9808b1c3e030c05f8dfd284a349a714cddb0cfa37f2712c56126d6302a705d2d91b490a8612380070cba376c1508e1306860a5c70542a19bb6060c1238cdb02a6022c32782e50ce607840f383290b46160c1504e1f80be196432e80951a6e08046ed8023006205ec125873b0a560eec9b54e0b80be4aaa104c08b000e017c32d865902520824705809724660ee41f78e2d1be20dec711803d078a0fd469580bf253208e412a825f1bfe3774103818303c201e470ed38f0dd1)) (q (ReplayFast.packedGroup 6 0xa8c6f3429d8226003c045800700be08fc05886a70f8e1bdc6ac826f068a05dc6c8411382a2356c493400180020334a3d800f0362022c02f865b0cba02c435487c90d821b9c0898dd505ca2304096800d29060782089c6ab0f6e1b7435387c70dee017c9559339052e14d42e2826f28be385a000c3a5001e0a740898de702a200041e585c51be511460bd82031c3d003e06681b1000e196c32c800f08a2380c6e58e231bf736ec6f18df78b0a298a6ddc2591b75372e4318dcb1c06196c2fd85f3074a14fc2b08a60891f0fd41194451801e0334045800700be196432e82611b760d0c2e18de3052e14ac24784511b960a841218dff02a619f2247c00704c219642e1865d068617142fd85f3074a15741578df6801f0334045805f1bf205440078e03049a02c435787770f4e123c6fd806d1bf2380c12682a11bfe34de33985bb0a560ef2247c0cd1bf2054400781b1091e0a8469b400f819a37e40a8800f091f5064247400f819a37e40a881b10116001c02f853701621aa43e486c10dce1d2c7168e230546003c6f14e2d819a37e40a883a5053a123e2478de29c4f0b9414f8b769c47196c32c932e9c3f022c02f80b10d561edc36e81b1254e06ec14b945e9ab3001c1514d37874a17cc2fd85610cb637e46e58e031bfe3376339853f197d123e045805f019a51ec05886a90f921b040ea81b1000e196c32e941b117a04b406280cb091d0006045805f01621aac3db86dd0d521f2436086a70f8e1bdc34881b11b92379c03c8001000604b40dd831104dd24ce1d28df11bde355c1b992cf089e1af43a283b08b5f0ddc66e92ee891f04446ac40cd8362001c32d865904ca0334035941904a2123c49984511a6e0e4405e89370b5e24aa69bd4651c3d24ce12883a525321724345448f819a0944003848f02a234dc96c9323124d123e0668251283201ac13281b1000e196c32c848f12664b6422892ef1b224a6405e892b0b0a3692499c48f019a0944a0c806b04ca06c400384511266388c7148e2692670e4494c8933017938a632d865d1c51389e32d8df51bce36563398937017916c632d865d05ca19cc5ff448f819a0944a0c81b1000e196c32e8d9506860a5c2e492ef1c4e16c426d848e994332840584e279b2a033400382510cba0d0c16094190362022c02f8d572532091c6b180b11c1632866ef86a88b63022c32d86590196113c64e8ca10b624e126cac0cd04a250640d8808b000e017c2e4936d01621aa43e4874b1c4e022c02f80cd283209442e4936d016201ac0d880070cb619746ca8e2985ca230405e4e279bce0e4494c8e0b1c25365635487c90e96033412894190362022c00392991b2a37ba499c9331c25388ea0c8e1f8362001c70cc65b09b6133632d86590cba38b46f88e4124660b942668e348a67136c0d8808b1c8237c42998e351c170dcc1f2448f891e37c2704ccc309863272703ce1128ae0e426cac37307bd249e0a881531c290336066865d04a6001c19f8355253a06c432d8659124e4a642e480bd1bb64bbc04a892b0b0a3722493c0cd03621724977865d04a6001c19f8355253a196c32c89271c0e48cc70480bd012a24ac2c28de4924f033432e8253000e0cfc1aa929d0362196c2fd85f3074a1ae497785610a7e249c05e4d55800e094c32e833f06aa4b646ca467da63a02c21f1c243255503360d880070cb6196406683e30b924ea433e8d5487c70334003865b07c6337e26d8e1487c703340d8808b000e017c32d865902a617241bb839101621aa43e4874b0cfa384403692331c2624cc05e824f07c524ce32d8659012a51f4495467d8722375432d85fb0be6196432e83a50a7e15844928927197a2fec05e824f1bce09cc0ed8ae4819b06c4003865b019a136c32d86590b925194720840d081251146e240cd85420332338c27703f903360d880070cb619742e480cd1bba37843398bff126624dc05e82e5285d03360a8808b00be17241bb80b1019a01b42e485fb0be64ad2066c3770362001c32d85fb0be619742b08dc5019a14fc4928bfb197e0b9429cc673019f34746f840cd8d521f2437386c102a206c4045865b0c9e196432e8e4119be19f4172818317fa2ffc09681e117f619c406780cd0b4614e48fb4d8b8ce6362c65f83ab18c9003e00783de9bd31cf46efc7c90e95371632d865d1c5a38c43398bff12660b946f58d1d849e34726d5c05f01621a9c3e3869100f2000c39d43e387c6379a6c5c67309a1346e1b08170868f37241a38d1a9ad3348c1a38de69abf02c498f81049ab7196c6ad41138bf617cc32c82390225356e9018d989a6f048c32e93251b320b041a14d318cb6486a66ec2410496372a5e9c29f0b0a2df229ec06b0a7929c632d92031b25232632d92031b220d1c68b48c59bea0d1c69646b98bf617cc32c86b88e6b097c1ee46ff80be14ac39d420982a2022c10446b984aa170c2e3855c8d13196c9018d9083630a840d8467d8d561edc36e8df5012a34dc6f0830f06ee001c02f86590cba513c127817d040206ec011802d052e0a7c0878d6a8bd70a7c9634537847e09246e542a384b636ea150c65b000e136a104c0cb053e4e120d8c65b0cb208240d882a1246638b415185370a663854247933b2629123e720848f048e1034045805f030614fc39d45338a6e022c0a882e50a6514de05f8d8a8a67) (q (ReplayFast.packedGroup 6 0xf6404b83ef005e0db41bd92851af636246c29363078a103433983b3128e1cfc3db86ab016202fc1fa8d148a73172400392af0a71153e00392ae8a7317cc2fd83a50ac200040038d891ae2361429986730a7e02541278945017914ce00092968a5b000409d80071b124a6498743478b0a355a0d8cdf50a7e3722067c735255e35f2057d2dd0d21028e00080070cb6196432e8d791bce024c999813e801f05540ac8d6725523612000c0070cb619640d880010186003c05186e51b2602441fa8853015e37ec97740af84c24b5497a40a39aaa003e05181b1000202fc007865b0cb202bc691839107ea37dc70940cd9baa0e4432d85fb0be619642b08e110a7e32f2057c65d0cb606c434280a383620004061800f0cb6028c5388df91c0602bc6ff40a38362000405f800f0cb623144648d69014650640578df08147000405f83471192003c46280070362196c0518dc500da033c057c67314cd028e32d85fb0be60e9429f8561124a14e465f400f8b92000406180070cba196c0d8800f0d0a37e2037d2e50e7900060d88007019a000405780a30a5a4bbc431854f081a36ec03794348a5b028c00080cd0362001c32d865d04c20cfc1a18345052e14cc94c852d015e0a84343829d25623772343cdfd080e37fa299c261000e0a8c94c85331bdd028e00080070cb6028c97d8cde8d0b0b9450b40a381460b9432e81b10cb6285a340c207155516bea2f8b868147000400380a328ca16bc2068409266a196c32c922a8b5f196c72092031b5d153e9988e028147000400382a301461a14299c407054237c2051c40b0d1237c2007c2a31bc5000606681b1001e000405192ef10c616bc299806f80be01bc32d85fb0be6196432e8a1714ce298c2d581db0b0a4d445304533819a000405188630b5e4bbc00781b10116048c003805f0cb617ec2f986591b7637245338a630b5629842b083a50d0a4d7497e86810161028e00081b1000e196c13080a30a5b01ac41c80bc8147000413080070cba003c051823b0a5a0cfc1a2808b00be0a846ee815328a514b600780a30476001c00083e58cba0f761308343052e0cfc1a2829d80be1a1a051c007000219741308343052e017c2e292991b7637cc05183dd05824cd46f583cb1265028e0078007000209846dd86590b8614ac94c8def0cba0d0c14b808b0246017c6e482a125da19f49ae93168003003c06681b10116001c02f865b0cb2044c0009419036e02c435487c90d821b9c3a5829d07ca14b470381b70226022c32d865d05ca2304096800d019207841018207040a028c2d88e188a5b0f9414e81130116017c00780cd000250640db80b10d521f243a586a70f8e1a740d885330722382c70983f50a5a348a299c3e5053a044c045805f001e03340009419036e02c435487c90e961b9c36081b1000e196c32e82e5118204b400680c903c2080c1038205014616c429940a39a9a34b46e3805501450f9614e80cd000250646f283e51bd61734228c06b0a9e0ef21f2c0012832379c14e81130116017c00780cd036e02c435687a50eea1aa43e486c100d606c409180070cca196c1f2945f170e0d9c901811527ad0f96a0c865b056a136c689429d8226022c00780cd000250640db865904be0a741f285c30e6a14ac2a58e111a7e385a1f2c25f00d606c40038e28853b097ca0c86590b861cd4295854b1bd634fc6f940018226003c0d8808b00be196c32c800106ee02c435386a90d561f1c3e487b70dee1b04373874b0dba114414e88bd1c2237541c892331c264ce41f2852b06e2481470748bd83620ddc089808b0cb6196432e82e517fa04b400681e1040e349445e93871bc122f6089808b03620b9409680c50cba196c45e8bff000e017c9559339052e36540878da0853b1144089808b00be00041bb800f053a38446ea8de700da0ef404a86590cba14ac6ac429d88a2044c045805f00020ddc05886af0eee1e9c14e8de11bb20a840368d371bb90a7622881130116017c000837701621a9c3e386f7001e06c432d8d5b053a30dc05c852b1b16299c6cac65b0cb219742d58bfd062a09ba6c5c3bd1c61356e2288001019a06c4003865b04c637d46f5806d054236542664c37812a02c435387c70dee196432e867d0e760a5c0bd945f03fe080c133429d812a003c32c865d05391146089808b00be00041bb80b10d561edc36e86a90f921b9c36086a70f8e1a4400783a508a230dc1728dd5072214fc99c4c378be617ec2b081b10116196c32c865d17fa2ffc460812d17f6003406485ab03c2353461b8203040e015c0518d2c88a300041bb8113001e022c02f86590cba11446ea8de70722025429f8d598e761bfe0bd81ff04064a92228c1b1000217cc2fd83a50ac2044c045805f06ee02c435687a50eea196c2288de10542362c6ee4451836200042f985fb074a1584089808b00be0ddc05886ab0f6e1b7435387c70dee003c32c865d08a20254952826f0406517c0ff829702f606ea228c3a50cb619746fa93a10a7e2fec18f8cbe853b080422881fc8003044c066808b00be000414e947b01621a9c3e386911ab238446ea81830dfe48142e28e0f2736385a6acc08b00be02c435487c90dce1b0400781b10cb619741728bff118204b400681e10406081c1028db1124f017c05886ab0f6e1b7435387c70dee4eba14ec007053a) (ReplayFast.packedGroup 6 0xa8e0ae8d98814717cc05586b90bf6158405d80b30bfe196432e80a31bb638e49b5854f0d7238e49b585f30bf6158432d816b1c6a19cc7128129197d028e05586b90be617ec2b085ff0a720b44051816107ba0a8c6c7829f1aa50a8e151882b0546172c9be42a38cb6197415143dd8be617ec2b0865b0cba37846b58e310b960a7c721853505472dec0948bae814702ac35c80bb016e02cc32c865d05460f7405182990401153e1688d63053e2dec5df82e5062a37bc3388b888997000467982e5099514e605586b9017602cc32c865d02d60f74151852d0147028c6f8452d868e0802055c65d0156196404a824f1b390b8e171866f23ed0f762f985fb0ac2000432d8cf11a1a34049048cdd1a110d1e0118299803601fa0d8d34f013d02ae05585c9252e06c41ee82991c0a346c024c00119f601b40418049008e4e5214cc5ff0be60b4432d865d05ca0d1c6ed8d631c720a7c14c8b8087cb1ddc35d810a868f0b942ff85f305a2196c32c865d07ca14b45fe83470b0a0a7c6f0452d87ca196c26d852c8a6714b426685af0b620d84706452d8922513414f8ddc87cb0b9432d86590cba2ddc5be84910b0a136c72043dd8362172494b85f30bf6196432e856107ca0f7470943e58be617242fd856103624a5c2ff80ab05a2197417283e51bb6358c71c936b053e2dea1f2c1b10b920f9494b44cb8002196432e8cf119ce2f4c68641b18b924a5c2ff85f301560b4432d8de71bde37246ab8df5053e06c41d284db07df196c6f88dad036f19cc5d941b19bea335c32d85fb0be6193c32c865d1bd615840d88b7b175e2efc5de82e3092619bc2c0857b23ed033e2ff85f305a2000432d865d19e2339c67d92091c4d02ae05585c9252e033c0db42998ce60a621f2c65b09b60a8e17286590cba0a8c2c28c0f0ce6132a151c5f30bf615847188e410922172c15143dd9baa38441c8853f0b0a03360668129180d0a8e32d865d05ca16c45fd8de10a6a390a0dbc0010cb6196432e8cfb1a063434172858517fa4cd4904413fa6ea043a067c06926ea0442055c00119e601a404240a39bea17ec2f98deb0ac206c46d94007808e01a404140018a9e028c1f7854f036e025c05180010cb6196432e80071ae6096466d4007819e00046ba8d710cb2196c0db923307b2028c09d85fb0be6001c977856126c64c044ec83f525c5001e09f80a70156028c00383e4836f153c067813f014e02ac0518001000e017c32c865d1ae235d40db8095258209641008203067e0d0c0bd92e8836f000409f80a70156028c003865d0a660f746b9413f800e4abc00380a3036e0a8c2a7813f019e196432d92330146000402f85fb0be635c46be8d75047a14b49778561081a14fc5e5883f25e104fe00392af014604fc1f7c0070547197412e8343055e00046bb413f827e06de2a781b68543500ca218355059906de06180a300024f9c6b6413f800e04fc957865d0146001c11c833f000235c411e93b71ae904fe2a780cf000235d46c08d71027e101c1508d84827f00046c0808f0146001c02f865d01624bc435585331ae61edc13086dd26ca0d0a067c0a30002001c2ff85f30cba094c19f834306aa4f1416640a38002028c2a78d788147028c00080070cb6033c09f806b283206dc1f782a30cb2196c91980970002001c32e8687000e14e49578001000e017c32d8d751a9e4c4c6c480c3081a02c435587b70e7e34c41b6837b1af60f141d8844f09b6361229cc0071a6200bc08843ef80d6097c985413f8cb60004003813f0547136c007413f814614dc32c865b019e48cc04b83d90002001c32e83ef1c4635f46ec80c3255204fc06982a287df028c06786590cb6025c003865d0a7204fc01783ee8a7314dc29683d90002017c6c48d751ae24d8c20680c31a620dec6bd83c51b56001400481bc8a5b196432d92330002001c02f83b91a6200bc1bd92851af635d46be8d711ae600f41e280c300f21a443e386d9267214d4296429989b638d2067c0cf0a72033c1bb80a30532153c00080071b1214cc6ba8d811afa35c404784090b0e4cd4007458781860254000805f0cb2197405886a70d561f1c3db86f70dba161c6a7829f0dfe06ea2c3c0c3012a196432e8587005a07fc342c20304d5161e003806d02210a6606782990a7350642a78532868f0d1c6b54299819e153c1d285f30bf615840008d891ae214fc00082a11b0a19cc53a40cf8002001c29c80cf053112364e689cb062a277a14cc0a30a9e0a62151cd610d0a351a14cc5370002001c32d8d811ae2136c0008007054635cc0c1813b0afe161c0478d750186334c02f865b0c9e19740078d8506ea1cec05889270d561edc36e92a52556076c315829917fe12348fb4539800e4abc29c4685853e046496345398146000432d86591aea360411f808f0a72097c2e1852b0a96361c6eb800f240635b229cc0a3000235d4003865b09b600046b8808f047e003c6c292f70a5b17146c341b7a8f606dc6f140a3800204ec003865b0cb219742e4852d1af20e44049813f005e4efc29680a3049e379a296c5c9000e14e4a0c8251255e14b229cc001000e196c32c865d0a721a1404b92330d0f0fbc6be802f027d1a1629c85c9000e4abc00080071afa14cc0368d1c8a73001c32d84db0be617242fd83a50ac20ddc000800700be196c32c800f0a72))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc38f42a1a25e0a6614f903e83c305549634085801e17fc2f9808525520a82042c299001e021417192d9253a0782171c00f253a4aea152c7270ea50a660418085801e4b64129865d06aa0cfc05982a50cba003c1298355067e02dc04292bb001e094c1aa829904f10216042800f0cba094c1aa833f02da0004904865b0cb2298a042c00f0cba094c1aa833f01664b6404282a589960132042c65d001e094c1aa833f010a09e405b92bb053319949938234810b000404240a380264f64370408599e617242c28d0c809b196432e93e2801f003c97f804c8107000467c407f81a600ca026c00f019a019c049865b0cba4f3a007c00f283201346c092970e6a35f40328405010635b46ba8d791aee000467494191ae60914989806b264e01fc6b78019006a011c10280a31a2a353c06081550361020e026800f2832172494b404d809a003c000808319f501360268085001d028e035815d056a043a026c04d05ca028c32d865d142e0004908404d801e50640358001009a33ca0dbc15d0179028e00780cd010701ac026c0830cc6011c0268402810b01ac0424049a732079a007c2a52646028c6c0808f009235e46b88537001e35d40008ce90cca197499382e31ade35cc11782050919003e6bc800f1aea018c6c28375000233a40338345264e35bc0db8298854b028c6b642a3812a47d214cd2bb1a29028e024865b0146384c14c92031c2a12440008cfb264e0b8c6fc8dbf0cca196c6f3822f040a275214cc0a31b31045612d85c28147196c1519203014502ae24991f6814702ac02480010146340c71c8e350ce60b8c0008d03264e0a62051c1150546000405182a51a120b8e03380950cb2197499383db00fd0a962ff85f3092216bc90c82d0822b02ac024853702a2022c0008345022a340c6ed8dfd1c6a019c993806328ca37040db92bb1a4d0a666e08dfd0cca19746f7822f05ca50f208ac049068a02ac000865b01460b8c14c8cf11bba019c248867312624aec08a429985c60d14031811525e600049048d090ce6196c533411588120a9404a853702a2022c33286590cba05bc05c80bb022a4c9c11b829903fd06de10780c1254d04560008d09273a19cc05886ad0f4a1c841938297022a06da171c2a5068a14dc0a8808b000234347208067264e519417192bb1a590b8e6e380c1041e0b8a152c0950002196432e8cf5264e0a941edc01b008e4ff40ff42a58002020467a40a3854a012433282a3015617fc2f9815d05a2028c0db9327045e4d2a152c0ab0bfe17cc15283db05a24bcc0db43db854a0244055804904c601a405e42a58546484c05142a39b4a0f6c332804906ce02ac2ff85f3054605ac1688d8f19aa36bc6a9829f29160a92171cde100c64a9a152c5af0926193c32e82e327750a8e15182a487b7369415183ee85c716042bd8b6f05c62e3a151c04905464bcc06642a382de02e406681e1a6364e520b7c0950cca196432e92e103f9033e04880bc8157033c33280490cb202ac04a825b0cba07f4100818b046e05bc0bd80230a6e17fc2f9815d0b860b4429592bb02c205740008cf124123424673806328be06f4065829f0dbd033e32c80cf015505be32c80ab012a096c32e84cc819f025412d865d1b3902ae0a885ff0be619641ed80bb0b8614ac0558ddb1bde36940ae816105a2358c1ee8e3481570f6c05b816f02ba058405182a32576033a051c049014602ac29640a38cca08cc2ff85f305a2000432d8cf31bc637246f88d5709220a7c0518a9c82df0f6c05b816f257603320b7c04907b6196405d85c30a5614dc0458d9105ca364c6c780632672060c36e87b70dd205bc0f043db809214dc0a8808b00020f6c6818ddb1bde018c0c182e51b4a4bcc6f78dfd0cca196c32e82331a4e081c0608aab03c22ac437387c90d5202c426492031c690f6e0b983ee81570b94024853702a2022c332865b0cb2197411985330156081c0608aab10a22ab424883db1bba02c40c194408a67000432d865d24121a04670452d85ca196c90180010cca197467a8dff00ce1244993822f1b6a2aac10592bb1a3d0fbe32d84db05490f9635680b0854b012406692f30cca08cc6c882e51b264c0c32d865d155605be1038d1681571994119865b0cba347c69584911556028e9938d188093000432c865d015602cc05d804919d21724296929680930f9405580a30bfe17cc02482d1054a05bc702836105a901260ae804887cb0f9400093831a050f9605580bb0166196432e83e502c20fbc266c20109970d1c06643ef81560f940b085ff0be6133416885c9016e132c95d85ff0be60b4426593cd27290f962ff85f3099a0b442e480a3074a02ac05d80b30cb219740b783e504020d1c0dbc0010cb633c46738d0d2412342414f81b687cb0fbc172853307c90fbe6fa8dc91aae0a7c1f744cd8b92028c1d280ab017602cc32c865d02ba05ac0668539003608042664539816e020a266cd91260613342d88dae87cb196c32c865d16fa2ddc2c2929e87bb0a7c065824900c6196c32e82e503062ddc5c081c1098e0f9437042a3816e000495d8cf2819b000467540a3811602ac99f86b90d16028c7098dd5072238449da83730a7e0a8c6ae80cb019a16146f38d69282a36fc02080130cfe1f2439e933719b103362f98dd50d720e44708853f0bf6158432c865d0199) (ReplayFast.packedGroup 6 0x1ecc2f346838f5a179a2d3c7a10b4d004e34180128cff19fc009467b8cf6004a45ec2e502a2091419143e380c60f8a429c0cb00c24baa428c06b27a920ae30893aa8ea71954a02474b8ca24eb239fc09524851cd604a923c8e47025491f4721812a48d2291c6150a45072e03581ca8b3319642cc41d380d6074a0e7c06b039d073603581cc83a301ac0e84201812a08020fcc09503f107ee04a81fa83fb02540fe471f812a47ca0ffc09503fd0bfe32e82fe8c8f184c323443d8c2e10f2254c65b0951167632c859c8957196c25544ad8cb612b2253c65b094d045e0348116822301a408845298c2a14a2292c6150a49149e30a85268887185c221443f8c2e10fa21dc6170875110630b84408b3719642cd459f8cb2167a2cbc6590b2d192630986488c97184c32543058cba0c12180c65d06010bf632e82fc8dff024c8f34139812604e209bc093026d04f6049813c895f196c25743bd80da0ef2042c3d90109013604a804c8de700049c546ed8c5e4942373c38124391b960008d0c8dc3000468446df8002341a36ec0011a051b660008d008d8f000467e46c5800233d2360c00119e51ae60008cf08d6f000467646af8002339a356c00119c91aae0008ce08d53000467446a7800233ea34ac0011a15043e13080bc816302c4087813f21811a2e73381411cad1a267b381411fa51a1e0ae80692595043e058810f242642aa087c0b1021e04fc852453789fa00ca1ddc7ab0de5043e08780b10a6e426c833806907764f247d943bb847e02340c182e503ce1ba43db86dd0d2a1a0c03180c91d46030c01c9339002601e4295836d074e0eec866468181864dba338c30b045d19be9ef8b128a6f02c409fc15d2719043e058813f000e419c29b8069021e4f34266453781a213367a881411f6504fe034815d027d099e0f186e70f921be429b826687b7081c1028f5c816302c41ed913b22e641fc8af92f31ef608f40458183040e078c37387c90df2030413543db87b641d489291592076022c0a882e50196018c1248183053e079c24686e90dce1edc3e486b70e3a042ca3f8329068a131c85593ed22f90f6e11f92f3099a0f6c81c8f6b053e14ce299932721d514ce060806302fa083c91681ba87b708fc04681830a66402c7a082e503ce1b9c3e486f9207e081c06083db04cd16c691481e28b5f0b5485a4533853e060c0468063047e14cc7a3820726b1161e040804b20d514ce14f8183011a018c11f82e50a651336033906f1ece050498d8fd2864f0544031829f281102c619380b1227645cc83f915f1dea030c0c1808b047a132c26643bf80c6161c1df86910a561f1c9a0458780ea00f49f991ac8a5b008401783ba899702441018205259a441a246c08b091902c619380b1224a447c762906f206202341728151019614b4096909b0916023411f84c9099614e6901914a89971b9c3e4871d0d52132a264c08d099114b6172808d047e1b143d286eb0993079c0f2817b02fe080c98890e48413032c0a880c300be0b94046823f041204b4262914b240e426a262c4c5270a042c26486bb07ba0ca2262c4c7098a4c14194420980be023436186c50f6e1e9435b86eb2812079408c820325463f4a058c32700c60924104829f201640ec73e903901160544172818303ce1ba437386ed0f6e1f243bb86950dba1aa436381bd0a5614b424580b120a6480c80e4537868a05c2058c0c30162102c207904d20ae4814825803d00f20f442e290548a5b022c09680c501923e4c1f7c04f01e10826124806304123a4483a90732016030c046818302aa4aac96386dd02321edc7d086e92546080c0f142098492018c045853904110f6e1a282d484130544124915920723b5406190a5258e04649038537041205e2193c52d064e0f6c892911f1d8a41bc7b3823f011a0b94061820703ca1b9c3e486f921360fbc11f826c8997030c02f823f0162132419283ef868a05e21edc29f07de402a193c52d099614b41ed808b02a20c9c892911f1ece08fc172820703ca1b9c3e4871d28fe16061a2817921350c9e0a8808b00c609241938edd22b240ec7b982e50306032c05f803703ce1ba437387b70f921a0c36e86a900260704058836d075a14ac8bb854f80da0efa193c24900c6022c193853985ca060c299c1e70dd21edc36e92aa864f122c81c8ed5214a480c8b480c30a65082624583450412480c8b4420981960924031815101160824193871f0e461edc3bb86b70d5e042c26280b08413092426484c7041114ce12484b909760822296d13b22e641fc8af8ef51ef608f404581830186081c266d37303c50f6e26683db099741bc83a8f4720e6018c1248089040e4ef21edc4cd011605442658151011609241ed915920760b940c180cb091b04b424681e687b709240a883db068a14cc06182e30a5a4b1c8528119240e14de7ee8a03095e108420c80f48a6705440458ed51cfa0b94a3f80cb284604b21edc52d01960f6c0bc90a487b70924031815101160b941ed452d8492018c04590391e820b94955820726ae0792266c4cd20de0a7c80544cd811605441f784cba24a447c8188f67047e0b940658207025a0794246d3f90d890fbe0458249053e40ec73e90391e82030c1728183040e4dcc0f343dd8eee1c8a171c24900c60544a3f82e325550f6e955812d06eb508437042e38dba)) (q (ReplayFast.packedGroup 6 0x166c4ca44c9a13602c4837911f0d12132489d8bb386b22512264cec527d2439401d824505ca1324374938f00f62ecc2e5914c99eb08ac3364bb387a22eca344d06f25e64dc43444cf3865e02f2104c16d021d06960bf81e304120692133c36f076102c6058826722dd33c60b48069021d00d612187bf26a6080c95e92d10d3200d403d4ced822233ae017921c858b29c41d142bd858a0af43034ce9847a14c42db4ce789e21672672c169126533869b88fa099bf09fc1734cdda85a3cba66dc4b5087902c60588267271242aa66cd2c90381099e05882670b624292669c15f2721301e116866c977b184c3364947847a14c491681bc8b5f113c08543db9eee0b3e0a08fe684cf251c0c183db018616bc13382cf1ea12e0603a80371eed24960c192e7272e06ec0f3829705c20ce2133c5af07b6251c058815f0306334c061823b011a081c13345af87b6030c4a380b1180e16bc4928fb317022ef2492c119203a4e4c85a45af980e0f6c2d7892499af0dbc8664cd587fa431a2d7c5af212200046d18051254603ec1168c37896a19b2492cc0707b616bc8488051128e060c11d8fb30d021a449cb892503c5301e05885b182be05ca2d7c0c3047608145b743db928e060c11d808d016230dc1ed8f51040e03042d743db8b62030472b8f77030608ec1ab932707b6078c374939f19a916c60c1823b011a301c72b82070b6133560dd829705a916c60f185b10dd20d149cf81bb052e0b547734cd3a7123dda61bcc37197f4bcc7514c3781624bcc9c48ee68b5f078c2d886e9068a4e7c0dd82970b5d301e9938c06859f081c1674c0783060f6c1674bff84c20d025e9d2210a2d2f2e1f192c910a52ef60c182cf84760b3a5d9c3fd22812ebe3b385e6971f05a49c64b8787fe19b24a3c94721352e0610192a296df05fc01d81e31c3a01d2558ce1d00f12aae3308731069529c61bf837d0c0d251e8979389016125160af817087df08ec102817f059f4dcc0f142098dae1ba2058c00f01620824167907522b245cc0c1824505ca0a5c49342cf859e0fbc85246f78f9a14ce3bf84dc89974dc426642cf801e02c410483ef20e60b3c7b584cb128a14cc06092e70dee08f49a64945847a0a5c0dd817d0a6714cc875493381a20442299c14128763f72265d15f058e40e414b80c1047a05442998ed5258e04748b384cb02f114ce11e853287df08240c1823d059e003c058829707de3d1c10381e312631ba49cf83e287df060c11e83ef03ce078c17282071ef50b3e104800f01620a5c167917320ea456412282e50306249e0f383ef8dd24e7c0dd42cfa5e6082400780b1059e41cc76a83ef2149249610192d087df08f4061921307dd132e169848687df457c0a8808b052e40e406592c702323f74903916907de00bc14482d10c66153c8b1840b28150b3e10492f3001e02c416784cb218116060f393550e39132e0c1823d052e0f8c36d935503ce0b9483342cf830608f414b82cf07c61b6c9aa84cb03c50b3e14b9213030608f41f186db257a4d540f381e305ca080c748900b2546030c0aa932902323e82163c2c70bf20b3a104c00f01620a5c837913b223e4494172824504123d9c10381e50dd651542c088bc841344ec88f9125001e02c414b92f31d8a426c8378209206205740a882e5048a05c426483450dd6515419144c582b21312464c40f288d16c611d85b0836302240d8473b80c61cea33ec0630cf91a3e328868e918b18849af454580da151240dc08f1bad0a7611e829c800b019400247db811a501a3ebc06527451f5620393368fa719449b0433d8ca20cf23e8c055245d1f3e32e92368f93476c8eb47c780da02f22c1c0890b051efe121935a8f6f195c40d47b5800248223d8c05503591eae328928e8f531944938407980be01e203ac05f00e901ee02f807a80ef017c03b407d80be01f22c8c6530b211636329858c8b1f194c2c7458b8ca6162a2c4c6530b11127632a849c8933195424c44958caa125228ac60d0a29145e30685168377018c0dd409f8112027a0f1c08d03c504b6045812c876701941d943e1811e0f821d8c06507610ede03283b6876b01941da41c180c607020dec063037906fe03181be82170184085410580c20412083c061020d042603081088207018408143df811e0f7a149c61105250a463088290852b184414a442d8c1e10b2215c60f085510a63078428851f184414741e7811a079a31cc60b0c7119d6328867485cf195c173449b8caa126a24bc655092d0bb632b82ec85d7195c17542e98cae0ba231ec60b0c79109e30784268cef194433b41e5811a0792288c60d0a21144e30685128f4f01a498d47a38f7e1ec23c9c7bf0f251d963df87648e8f1efc3a347898f7e1e223cec7cf0f691b2e3e786ca80271edc00946d78f6e1b5a3c0c7c71a4119ee3e3867a8e931f1c3d147338f8e1d22398c7330e611c6e399871a8e171ccc38546f58e661bd2369c7330da51dfe3c0877e8ee31e043b847678f021d9a3aec7810eb91b463c086d08f2f1eac3ce47958f561e523c5c7ab0f151a0e3ed86828f231f6c3cb47278fb61e422d3c7270b4d1e9639387a88e731c9c39c47778eee1e9a3bac7a50ee919fe3e4867e8e6f1f2439b46d58f921b52330c7d70cc11f363ea86608f6b1f3433047b38fa619823d6c7d10cc1179e3da85e68f43) (q (ReplayFast.packedGroup 6 0x40740b48924859f0f4466a40358306018c03d80350d2214ac359867b020a0db41d783a884e301f400381e503060294054806304e243047d982e5019200e40f386e9271e4e7c009836d00f64d4c1d3852b075109c603e8007014a02a40f280b104e23f9c0648039059e4612171c35f0cd90b3e0c1806305ca079c374938f273e004c03d935306da0e9c295854f233109c63d380a9014a09c40648039059e0b8c05280a90a72007402991ad128a060c03183d100f61a44973867b26a60dbc68045398a7225162e591b68a7302a4968820307fa069428691ac859f060c03182e503ce1ba49c79321273e004c03d832726a60db41d3852b0a9e4132138cfef04e23e4a003c00727063a42003c0b1059e001c29c87bfa6e23a8a388c3e3052e50e229cc0070162079403e85390d274dc4773453981524dc43d38710800f079403e80a90162001c264ccbf0999001e26486930a723ddc0038ee68a73060c29c87108d27060c3d3871125e63dec3498f408e23060c77a8e7d0d270b94193871103cd14e67bb934b0406078c37491850a7240fa138c29f179501f6058807d04e245741aa8945214909c603e915d00fa079413880b122be092483981510bd640e43d390a4875b013c918427180fa3b54839937104573f7497981411ed501f60f280b1045609c403e83ad1e8e00dc03a86910f7e41ea1d6c07d20f6094c121835527d641aca3783ad0d22053449243ad84a6090c046806328de1a443c0892519fa05b4842439386b205d203ec07d029a094c1218183075a0e4c7a8803700ea1a44973939707c6079c14b82e106850ea62a790cc87270eb41c983a8875b0e4c03e8693029a094c121946f0d2224941ac90b4872701f40a7814d04a6090c1aa89250d2251bc03a803700720e4c66e8f4087270d5412993eb2056334c848407d80fa0eb41c990b4875b01f41c983a984a6090c1ac815f124a1a445c043938306090c1d683a880fb0e4c03e90b496df01a40b480bc80fb01f434887bf8486060c9cb83a983c6080c12992d680fb51bc03e83a90d274fa487e43a984a6090c0c1808d00c60d549f582790406078c3df93550a5650741d483bd22210e4e0af809104a61fa405e4271816209c41c9814d20ce346c83d4393845609c405881e507261a4a39bc02d01e11a4e83f8f47006e090c0c183ad00ea079c34892e707c60c4483d906706c2258a1c9c24303064fa48358b6f28de080c34992d10daa1cdc02780531f42420c1c985cb210d34261ad866c872700ec28683d1034e03bc1c94d07852e4e321dfc3bf0f4e0f6a681c57305bd1e9e0ae8d1a877f3d040a08f9285c74fa48834271845607941218183016209c40a883bf1ef600dc17143bf82a2090c0c187a725463fbc01c82e380ea1a449cb812503cd09c605881e5045609c4121818305c60eb40f382e51ef600dc03a869125ce0f8c14b81411fde1a1c86043ad8486023403186e926aa4e3c9cf941d00ea01f49a9803d006e0ea42958f7d240a3dfa171c0b103ca08ac13882e304861e9c03482430306023403192a31fde032401c80750d224b9c3c0867b26a60db41d683bf23610b8e1218183011a018c17281e70dd24d549f4938f273e5074a37807500fa4d4c01e83a90a564434902911084e3090c0c18271208e0b940f386e9271e51bc03a902b006e340a138c24304e24b1c14f9185052e0b8c16a4d018a56153c8d842e3868a340482382e305320d8480e4d03a7d23d02680c243258e0a7c8c2836121811e9e101822916de441a115c0b104560b3c74887a720cd33f620785c921111e9e033825302be4e92167c2cf1dce3a8c1aa89448b0f1e9ca0e42cf859e161a265c01901010b3e16784ca99c313c429044cb8132132a167d38926e20b3a2c3c58719c133ee0b4825306aa0ac419c4ce1a5e6132a4cac14f2039161e0af82532712161c7bb47a784f24d5410181e28b0f019c067422b83ca02c4115907f1d22419c9798f470b0e402c90c868986c241ea2c3c29f02aa33841218183018e040c35a935503c6082c2c3422b83ca02c411584c90132090c0c184cd1d46430417281e70dd24c8419387a72039132604c8243030605042648ef50d160b940f386e90dd64c84a2a832719f2486473e44c989924dc47f744c98486060c17281e70dd21bac9909455064e132490c836119f23f9a264d3711f2508ae05881e50486060c04680630456132438e86891dea395c172809103ce1ba49aa9321283a0c9c73e8069017a05ac787840f0b923c42344c24303064bcc3448f7a899308ac0f282430306132477a8e5705ca02440f386e926420c9c73e81b780d206da264c1e50486060c058806725e63dec17281e70dd24c841938f4102ba486405e87f706be0c02138c151029e411a115c0b104aa09c467d8ef51cae0b94264822b132933ee265827326951c760a890c08d13133417287a703ce3d043748539a6420c9a264d34b1d4509c6058920d04e20d847bb934b1dcd079605881e51766426a0f2d06f2276447c17282450d123b142648f67017e02c40a0909b1fa614e438e827904061a8c0f2471d8162426c1b0912e8a7344ec02f80bb0a7233e40b84539a2760544172824501161c74a2a92e526aa0f940f38539001a122c09646a3a87e1a8c2c14cf9868a0d8445e82970d0e0a8229cc255229e103c29c49958602) (ReplayFast.packedGroup 6 0x8f41208fd69b2712441ef4d9180aa03da6c7c58507c1362e12982789b0b1dfc3e64d7f8b0a16e26bdc09504b202f26bcc3f11e5d35de12e81ca9aeb031c0658f1a9abf01846af4d6f840e060ca004d6d80b2147c0d94d6b80b200ca6b4c17f041650026b3c4f91ac718cc3034d61847605fc10281e29abb058c06c81169ab70c3c0ea82fc9ab349243964d5786560a1417e4d5589d2144a6a9c41308ba10a2393c7270f09351e2098d469a9f137c6a6c77f0fc5351e22e874b08521d643ef40fb81a604da07ac0fb003203d269fc6cb0ef534de30085209a5b09641a04d2b883210ea693c25b0e4134961c0854e9a4715cc3234d218ae6161a68fc27d0e160a3a68ec75d0f993466258841908790db62d0836c893b131c24e4d178832110268ac31505d5344e32c866c9a1b13c41f585210b8a165a685c41907361102680c47b24c533f6261846709bd33ee3d987970b1d1bc63c886f099f30e6c2934ceda4924f0a672c1f106053376369814899af13c42cb4cd5861e0bfa669c4b307d6129a65fc7571797130c5c0c77b09b9265627a8032928b12f424c49278eba24963e192628f8f022c047835f0f7f10543d3c76d0f431d6421447438bca0bb238ec61b24c51c4612c833e8dff13d427980328dd7106425346e984e602f236bc3090cd91a4e9f2834a8d1303bc0a446878f2e1eca33dd37f0d91161e27885228b031f2c13f937f05d9154e0f882fc8aa309fc1764539831607ea1b6c08f011a0db229bc7030f3513fe9e8926289931eec262c6cb091b022c044814687b71d4c3b683af8e06498a1b6c4eb0b1d0d7e20a849a8653096417c93a68013018c3a19343257a4d1c00481bc864f023c2048780855b00640d642a1896612b214cc5430f2a1e82115c2e5065102be115814f015d08ae115900902ae4202115c15502a2056480640af82a605448244079876602bc03c41a582c202f20d1c061089e1f54911810a81a300f406183d100f1032627b85968163030402181b080fb3e0429f8f7e80e3058c06c81368093128437f403582aa0a7c08140078162001c852835f22b9001e00380b100fa00d40248071017e08ac7a890b520ce090c0c180630192068c80e942d01a2430417281e70dd24e7c38841a3809e090c0d190c104a60d542e593eb21ae4244968820307fa069428690c68347090c0c182e5053e249a064d06700020c9c7d980c921824adc67d801901b60c0c96840c98192368c04682e503ce03a437493e90dae004c84881a304064b4400c805303ca335c863422b86be41ec1af800104563ddc138c36d02f108ae1af82a11eee057414c809104a62dba024c04920ce01243df84c8845333d49684049845201243494229809241ec02482291dcd00d61159067045609c403e800701620ab401a927319ca0eba0b4c16902210ebe4ca82430306023486a85cb21ae172486c840f0a621cea1d4c437090500d6058807d04560ea438e818300c6430486a8035081e172486c43a984561c74058800700fa09c415683af02d60ea21dfc4ff0a6d0ebe499871d07530ea486043ad891613521d4c18304860b9480e80cb091a0d6624584d2859f15442a98606855b0c9c85a9393064e090c0c1806321820b940f386e9271e0d640b585cb055a00e40a090d71ea20b3c03c42ad8306090c86082e503ce1ba49cf8063055a4d4c1c9c52b07790d6638e90c1006a0b941938069072605047a883590122435405e840f04aa43621c9c71d21820b94193835919da0ab21acd43709aa0314245848c864f407408c8fb2845701f4058822b0d1205c405d815f02ba058483f900b210a33f4121818300c602340aa8586845702c4003807d04e20c9c0bc824303060d641b0822b23090db602780fb096a185c171432786be0a840ae839306be0a840ae8299a30a0a640b842ad9fde40047fd8151081600d2150c2a1207d0a660c1824305ca079c375945502a20d14191921305310a8608c8fe684e309c4751937120ce4bcc266427180fa090c0c180b105424dc4748827102e2090c0c18063011a05340af815d02c23bd473e8f0f05ca032c14f84c509190a86150835f1dcd0a86150835f20f50a861af822884e30d6477a822b85ca160467c4229a5e60f6a03ec07d21350796a1c921d055a0ae4054c3850706181a03ed12f00930d7c0584035811a09141728048800f02c40f2807d0152001c6f68def20e600d476a80bf214a3dac11592a307fe08a4171817721d6057c0ae817d22be029481c422ba0e608ac9f490ea84573f7401c809102fa08ac129815f0f8e458c13885cb22d509c61e5853500f64b0c0de422b82fa457c05290390f4e4572052c29f064e4b240dd4035a6e2001c1159072800f01f40588007000202fc01a8d7f20ce3d1c1ff82e302f100d603e8007017e02a40f280b1006a3d44052827103060b940f386e926420c9ca148f40814b0294138cbb31ef502960c182e503ce1ba49908327077d00d603e8007014a029c05481e5016209c41508bb3216a094c1aa942d27d6407484880cb007600d2150c27100fa07940c180a901620a8486082e503ce1ba49908327075a4072150c1832546080c0f186e9273e0f8c14b868706be0a848c2435f86c205e2138c07d000e07940588271014a029c0548bb31f6642d401c80c9006b094c1aa85cb21ae0b3c03d80350d22)))) (q (q (ReplayFast.packedGroup 6 0x120a412c2d310493d1e18383669e8337fc9e148258fd220cc08088249e6313bc2ae4f11802a008c0d94baf8c522ebc93c4edd8ec21de2721c0ed1aa5390611e873a800b00140de4e398c0218140cd4e35850a38c618482fe9c5f058c0884e2d86de0f041d84e29849606f221fc01d004a00ac01891e3087d389e12080c1268d38960ca81ca8b6f0f842db87770ea1388e248812c9c3f056412693b28217053c065810a9c3b01840ab91fc9c33006c0784e05848607026f2c53f0b0a37260c181bd0dc61e942db4d838f661e5c2c44d578f2e1dba693c3071aad24fe49f80e901de26a249fc98501d62cfa3b4c769028d24e632e83070cd924de2f1829292470e3448fc4eb0a21242e2eb85d91c0923be0af8d7a9157186c31b48a989e2339c693859690bb0fac201485b89e207ac2cc484f897a1252426c317069520268cb8eef078a46823f9c611126d1fbe75f912b078a44b23f3d11d225e161489b45e79bde001a26ac0e505251306305847b09fd001e003882c863718ac27691f6800f0c6c003884683b3183c141831f1b9102761078f68800f001c04e87f303b2201426041d9800e02743f981d9098302cc049890b09aa22a20ecc7f30fdd001e04b8093096e001c25984aa800f02743f981d91216229404b8093012a001c24880b3012621320ecc90b10b6025404981db025241c20ebc90b097a247a093c62f0c910276059884f09aa179c3f98df70056024c90e817311562024080900702a6025c0488087012a04a4093885d0fce13048098f39203a406c0eb81d9013602741b992da901312e440448ab812641f44558129101122ae0809042915304a483e48a5816a21b601481ca909f1fcc40287ef8d0e19242598097012200ac00b85730746100a343c0b3012e024c2fb84d9095d179e32b884f1bca179c45488051146183c3e6875d114a354c077886c8c5b34746a945e78252122c4278de50cae02cc04984d5114a1d4c25c87711b061f32270c19f05250c762f3875d084d0c6e316860b0cae1fbc18d8de511461f2c4029257115204a43a988a486371fbc316860b0cae1fcc6fb831b0b4a1e743dd831d23ca119c477431d9bee1fcc31687ef0c16195c18d85a50f3a1eec330871b0506201418e82e902524794233890a863b201418e88050d0e0c7c6fb87f30c5a1fbc3058657063616943e592570ea6247a18ec1290d0d0c6e310860b0cae025c0488087012a024c45587cd0f3a1dfc3dd91ff24c6119c18d891519ce243a18dc28303b6372483890371ed2457418e831b013636c420384e09157025c04880950b4622ac67388fb096a0e6c20148ab8166024c47a88051246135c49f8129097a41f23f7c62d0c16195c04b809508e21fbc70c862124c61eec3dc879d23d2168c2d289390b3624fc45585a90ced3866238860b1bca1e743dd92630c3e22923f7c4710c16195c3f7879d0f76479441447ef812e025467385a3108518b66fb884f0c5a213c3f98df7100a217404987ef0252401c080885a909b05cc830462d909a1fbc1418027002e0254049885701ee03b414887010e1a18b442d4e178522385638587c524c5384e0d982349c23144c707c78b0e0d37be1858dee9c1b09f407482909c1709f41484dfd8c160c7c19e48ab91560c7c49f4cdd99ba198249bd21f105522ee30a866c910f1eec93d882a907b208c0cf883c90e3025449b887102823ea2438c091012a3d223ffc4730fef105421447f38fe61fb407488228c5b0a0c31647f38fe62014013801701e202d401481cb1bee20a43ff8e0d0fed201604b8093096237f23ffc82d1052009c00b80f11bee025404987ff020220da3f9c7f1100a22843f9886d114609fc14887090eba382c45247ff9c223e141ab8f8c8fe321c43f880ef0ffd21c607580e910f920164028027002e03c46fb809501261ffc45b887d05060a44380870d11de18b631681011c220aa2402c80510e209f414887090eba354c45d4805804e005c07880b50052072c6fb88051c1a0a0c04a8093110e0a443808e0f1c22040414f890b02523e72708cf8905ca3e0a443c093110e220c09481011f05383e141870d26fe0ba4094890b0c5a4972706c28301261fc4404829102521c047c18f9d26fe0a7c1744805812e024c25984ad08220a0c41182910e121d746a9842908e62012705c41308c610a2703c62d0202118c0758457249a10a2702c4291c070a446ffc70b0ebd37f620c84ac9bf7005c01481ac9bf3024404a82349bef02cc01381169beb1e5c38b4df18f661e2c2884937812a024c82f4687926e0c7c454458b8d0e162a6f7c091012a50326f6c6570f39372632b8dc89bd7418c7d781411e991c3e38787de9bb31c2c6ec4de5812e02542d185a51bca22ba6f3c4bd092d379667388aa9bc71884141831124dd378607788708f431e843d64ddd9a3a109a6edc66b06d537663e286389baf05047a94dd584ae06440e64dcb87a2143451d4dbb84a236ea10ac61124f61e7410a82949b93168c0ed87cb26fe0b9a6e3c1970332181a6e2d1dd08ce370625c8b818ed62e026dfc08d047647f26ddc189039936d61b082789b6710241b9853f076d36c60658d5e9b5f03047254dad82ca0be409b4dab8c4619da6d2c15f0179368e0c581f88bfb17f43dc4da189d6145a6cecf31023a3c623dec7bd092d366616a864a9b2b) (ReplayFast.packedGroup 6 0x2fc80a900f041e08f434f4e6580d23dec80c4e61896a110272fc411084d20ce20a84268d0b1a1401a84871066209272dc7571ca71dec2724e278cea47ac9314de582fa390234fc69f013d36166c284e49b3f06b42934d958c2e184c2404cf587e619b2492c4b302711fa621186068d67209440a46858d0a061c08c87e88d0b061c342803502363f32351c4e50efe1cba342c0671ef63a92340c5f70c0a0b422afc157089e041201acf7b0abe061c03690b3006a42a4340806d1b3e019c36c83ff19e91a060368f4f017e01a480d806b2132039481890390d0242fc0aa85ea8d03008405b813705c202e403683551b5a428ca28806b00da42640c18243017e1a8ca004035830e01b4034901b018e01ac84c80e50abe40c405b80210d0208f434893970d6600d485f86851e9e40e46d6813721460b846b74685830e157c03680e5206201ac84c86810d324c6411e80c3002a1a1496847678c3e11543b3892499ef1484404c6010881171e1cd8db28b6f17242ad455f80da019c7bd8ea0830f01b40338e69030e16dc2af8d9500ce171c7bd8e9e8b8f4fdc0338021002a0f0c0788e6a8abf16dc0c3855f00da01ac034806700ba020c67b8ee51d7e39d4771840b1fb6055c227836f0b8a172c2e388091db214fc1db87451c4e394c1ff83f50cda3b9c7fc8de5044a3b3a713c089047a03043584d95a0123992483c23d1b291abe25b80b700d2019c01280210cb61abc6989285089e1ed44834d9584863b322dbce2707a216dc734806d1cb64fdc6ca4e5b8b6e01b47bd90b2813f083c04f4e278b6e061c03690091fe536ce27785208b6f0f2c1e281871cd216dc9fb8f9e8b6f3dec85841879cd2008400a929100ce1ab47c08ff50716157c0348187089e39641e585b71f31061e03386ad0abe3e047fa838b030e0f2c2db8f8e99eb02e46848cf504f1061e033840b016e01ac034805d0042396472f818707e20ff40ab8e671c8a0dcc6d98e6b0a6a1f5439e8ddf07be122c24881391cb536ce033806b1cbe01742e285cb1cda39846d993431c4d3f460be81ba9f0339a47c08f7b1fa1410e38582949f273e4c77283cf23193e4e1e483c11dc53e4630f92629cd301a47348f9107923e4c8048f949f27157c7c88833889e20ca7c8c06d00d23e4c8048f909f27157c7c99042a08f18e493e8290a08701b4010801501e23ff27c9c447106539a68048e689dfb0f1c1e68efc9cd3019c7c98e6887a7410c8dd83d32379410e1e783d1239140fe1e283cb0792470281dc1830e75403612193528bfb17f49bc4fff841e4a92781cf0b07823c0a7fcc01525a13fd601280150c2e18541d1444b88961b027efc0850db9385670a93c29f0310e47c04fdb9dda0f0c7714fd78bb20a427e9c7bb24f6382a7e8c06d1f61061e044808f1c8a0fdc7334185830e06143414fcd889220022afc0670abe209481d9009090e39a27e5c4eb0b42144a7d5c4ef0a45211627485108bd709242f5455f904a40342af882510893e7e7bd90ca9b2b3dec869455f8abe01b46ca8f9f07a60f447d58f7b219d3eae412806d25f23dec8624f9f904a40340368825090e47226cac825078a0f2c1e48d95090e47026cac3c90796157c41292f91ef643722afcd950abe0f2c7c7cf7b1f713e1e93d82948abf02dc03684d91ffd156e2af85f50ab53656412900d108b158c4228861a47618f22dbc5cb0b8a01ac00a802310c23f447fc8fdf01863e1c2db8ff507e60fd433689391e560c249078d95041e06b47e245b780d63f4429f824b081a01a47c780b9016e01740108023011e0dcc2db85770b0a3f6c0fd820306124a947bf814f02723e7a7c3c06b1fa23fe429f824b081a02e40118f871fea0dcc2db85770b0a08047ed4f8780d63f442e58fdf01863fe412580b900460fcc1fa866d1e563e1c0fc8fdb040e4d4c9f7858290c3172c1f883fd07f619b482188611f0e3dec81f4f87816e080c18581751f563656061823d04d61be49b485831e39218605b806b00d201740108fcd1f0e3f4c79080c31b2a101401b886104060c2c0d8813702ea053c82e486180d63f5c7e980b9004607e42cd8fcb040e16144305043816e01ac184830702ea3e9c81fcfbb1f6614fc125840d0172008c1b985b70aee16140fd8fa8a07720948064f118a3e3c4281cd06502823d3a81bc5e50bb21152818c06d00d240ae80d81191f61407630d8674a0270fac2cb500d88f6119448b4de99bd20f7a805c37307bd36c60a78db0a013008400a80f0a00f135c37050018f763fee93d828e9c97392c0a08e828b8f092c11e8eef0b8e3b627f7c68d27853f9e008800300f12ebe2768bae86d70c2c13b836a9fbb18c416986489f3b03b42164f8d8826109a7c4ce0f051d20967c4882490630c3c16848259f1a20c40348f9320b220944188f93016e05dc86d4f93906611a43f44f0980da01a40338f131d0211247844f8d80ce3e2477588311f1201a403691a3233a410c1e4844911c53e2605b84d8906302dc26c88309f073eb408c90169f03008400a80f69eff196c93048319efe19147bd8f7d00da20c27bfcf7b217120c686f883121a13df60338ea690630f2c4184f7b816e05ca7bbceeb208604647f54f739ee6454c8a4852f22a93dce7b991cd0a62473a7b9c5350a7e47527b4c6310c913d4639887e49e9b14d472f4f498736)) (q (ReplayFast.packedGroup 6 0xd443a487f96be2cd41c690ca8f3f130c5a74537a4960a52299c0ef0439129649f905327bd08762168dff0529069e01a88e081bf1834829405d87ea129409184b307ce196c0ea809707b201746d683f1034e037c2f485f5243a19b418582210d0a149c447821d0c2214dc240853310fe18cc3cf9053191a31d447e8be68f3f2fa46448c95189e2e8c2b5879e911f18c4317848320c221fe30885370a6621fc3298dfd191a321c63a8be718960eac18a90be90ff2fa464b8c4f191e31dc18a83ab236514ce29986531bfa31d42328c4a8a67313c2328c7681bf34bc48188f91b5a01c432d80df0c2a19b46e3830b0442080434285270a52096c30184ef0ae61514168808105ae120444c8f83133a26b44d889ab20c6269a06fcdad1a5e240c47c80710246196c2998d3d0d0a21fc3348dc7040202e401980df01020b4416b848111323e0c4ce89ad135226bc4d386530b42187c260487f83aa0874697865b0cda48741018081111e21ea29bc611183e308c8348bc6843b38a459f8b4316562d1430685a108f636120d3c05d1a5e240c1f888f9012e36b403883f5024612cc1f3865b03aa21fc2f485f50cda0c2c10e82210d0a149c0d384831222183c237845d18ae31648348bd6863711bc22e8c14834f17e430783d9063623cc240853712fa0a5c8648e291b0a3d4c8569093213a430c7cf8509008608fc0d3497d8c1e25f218dc60f0c6218bc18d894f12fb38a42728d850ef61c4c581494f88de1174596431b9c5e0c6a43fcd2f120623e404b8dad00e2196c4a786150cda0c2c11086850a4e14a430184ef0ae60b4404082d711e6120443f897d01de3fa24bec97d1311253e697890311f2025c6d68071094a196c29986851a7a35144798d490cd2371c10080b90066037c16882d7129d352632d866d090236a26a2c1d5012e240c69e8e231c521a143078d2f00e2048c6a2866d1b8e087410080bb04b6173409b856301be3e7c6c24d459c46183c2f882d10be238a46cd8d971aa236346c2829f1f3e142457f453796322c845938e2f0ad614da69ec6130cda371c69e821d040215c46a0c25b0b9914ce13b85329a7f139469f81449a6703bc6994d3d9b8e080428080b90c0e037c0194d2f8322095c100494f81de3eb2488c0ef1f6921ee6878d2f00c221ea299c30b0a65240e00d8019040202ec09b48fd862a130c8dc48f981a603e2479c46f08e2117462d48c588de11744cf48999ef626bc23389a6911f184407493df127e41a44c8487f88e63e0a3cfc31111891a160ad81748a6708dc0c581b280bb0fd4259865b03aa025c1018309026a0be433690670c2a184c30483d9002a03e41f8853311f2194c342806d00d6019c02e879f01de21ee6a48d411a8634f46a28ce302b2010c124840b017e06c23cfc0ef1a1d14ce43d88891c0e2264711888f10fe13ac2c784c30a661e7a342c8fd11e6240c342861b0b4213fa47cc8f9129e244407784c31a9137d66fa8590a0d316842c0506783d204cc05e50638b56497a830cb0b16862d045a38afd0c4616ac18f87b727f619da6d6c2591b5a059482fc0210179417659f8b431c5218346fe50538ca637f62d0905292fb158c2b982d7010212047c1898b130e25fc4be898d0b5637f282bc42920ab179414845818cae1602829c4eb19f5337630780ef19b94136328903f8c3613fa803d3d10c793fd630d862116093e7e7348f9f0c36188430c82d116093e7e7178e690c6e1eec3898f9f0b422c3c68a8b629f3f2c4c68a8b6a96072c0c2d08b0f23be2bfa581cb1323be2c0a734cb610b422da2717cb250b422c82714c6570ca62c4a583c6510ca62daa29bcb27164a2c8459488ab09d614dc2c74af98e0622aa18dc60f164a2c1c58e8b2315f2194c14184130635388e23884731315381e44485a1111d231632b88c48347055c0d1422b848a08aa052c24901490a76061829c813f180c7cf40418082027a1e9d03f07a536be0a98e2292471684491485d896621726d0c4131c0d127620b849c8fb709143ed47d7848e1f5a3eac0650fa90cf6305833c9b13059c7344d818b4236826bec0d91c5d35ce0618dae9ae30c5c3d44bff82da2ffa2c1c0bf0b050ee604586590cb6023c6c092331afa02346b994191ae20ee46c485fb0be63fd209ec65b0cba04f40178659255a4afc0b2800e8d5f02dc033806d0db2196c35790068e7f151c714404982ce01222c9c5930e7d1c7e12b871ea0970dec22050498a7e0012818c5e10935406e2548605244d4066045808d0aa13fe612d80bc9feb14fc2b0883e9fe711742134219833e08627f3c7030c713f6e0c481ca9f9b00b400c81b29f3f0bfc18283090e7d3e660c481ce9f1f180c2ae40059fce0012702c1831c09375e6eb90689f073e0c7744f818c52187c3128cce9ef73e0c74d4f4f8c6613bc2ab4d4781de351a79cc17d049206ea788c41909513b660b380fa9d9f181c5388e6d89f600ca735c61b251a19d21a1c34306820c1c913473583221cd2734c4a309ad399e27e83e90b2d39960f8822e9c5317d42f685fb0c02065436ac2510399069e0be81bb034e1b5436d48ed80a64b4234fd22502e11a16238846711d9061e29f8e28806b1a1401a806900ce3dec0c383c51ce1061e7bd806900ce1a1401a81871ce20f2c01c806900d63dec73283fd2022408c79c85cb1e22) (q (ReplayFast.packedGroup 6 0x197413b822f04660fe460392bf0be200bc181848f85fa059409c40238966008c30a86d6804700fc184848f07ea00540118e129b53194c27585a11b0748842894d5784fa4002247c03f0612025c259901b02661ba42474ced8b42223a660c65309d616846c1467b8cf64062445c0df111532f625a83f10876106c20c92be996f1eec3b591dc990315a45344c75896a185c36bc65d0dad30ce93e863c980b19446c24c03812e00cc078904a934311ec23f89a09803175c382407f812e10ec21e837b00fd2ff62618c9a97f332a46e28cba97d300741bd8b12875f186c1d74be786162ef2589c4411313034c078479b8c1618345b04793a4c61dbe5e387c28d5b196c25a86170dad173e18b86928b2304a42a844a581ca0a42012c025257d1276a0b92628637119c63a42eb8c4e0c5c33b405d805e007407b403f80ba0c6c175861103aa0f6401f849d20a616442528be7191a04a42a887190ee22512252c03f093a0f640ea861120a616441ec81d50c22414c077876f082a0f6460285cf094a300a2e7c1d507b21ab42b1857118022f6c27686230b561e4c61445918b2234bc91981d507b231f45fc8cbb01de173c65c93c30ba21c1c2b187970ab630a465a45cf97f207541ec86ad0ae232d46148ced0f35127601f81d507b2173c4c48be9192e04a42a887190ee212724c4c03f1312173a587d25319bd26260ea83d9143a1dbe094835f24b61542356c5910b9a093c6d445cf8b2234bc91981d517fa320465b8cc301de173c66085d10ac615942ad8cbc8ba34f0c93e93788b9f09fc148870126fe337c1878315063e30cc5d8830b04ee0b4c1b1459184b636a2175c31b00ba00fc17542218442173c2e8858f1aae126a110c7cb1132495c818403f8c2a34bc91982031b5202ec11c8259049e096c95692bf005e00741c4837b01f20204293822304420fcc33686a90d5a1b8499f86c50d564deca328113007e06c2175cd2f03aa0f6482e860f1312414c5878b5516c604a41af876f0ee61e5c38d8c2905d60bb43db8b5d061e178c13d8aff0c661644168867300e203d449f8fa293132c4c5ab8dad02521dcc369814501d626226d6cb1316ae04a41af4da9840200c495f449d893a31da4d4c9a90fbd058e0b180d90271366e23884fe9b2f498c6c6c7bb24f61d5c82b4d51a3ba49646a94d4ba00218f247cc68d1c151e9e32888f8894b129420a84710f4d35167f3879a9a871e743d687bb24923f5c31c4d338ade13bc46247bf88de1efc2524cfb8ade36ca671cd1d085531ce8fc84a48f271e6c3ac8793085610a41e0854098c3191474d4c4b894a31825d7cc9717e632c2462c62f0aad21fe25e84c318e51cb623988c48c13119c23d8c46894b1054427431b80ba129462583f3257e0dec1c4821b0a4e0094017801d01f20e1c05c83090cba07541ec8bbd0cda172c30485f10bd20204718830f11de0c6c3969053127e34e46a18ce31b96352a396cbaf0e590c6e18d89f290f7131c8c444a580ba4afc017801d01f20dec1c483090cba48cc0ea83d904060be409c816302b6312c10f821b0a4e33ec43f861107e6172c2e4866d010217a42ab8dd5094a21ea43fc37b07b2172c18d887f168533ee1f98bbc989701740f683090cba0fd411b8c4b191f185467a4c4b83724afa5d7cd330c0d0c6e481905316aa2d846e28b4a837300740d940b9861207a404b8277257e009401780b907e6197405e9225065e17c471840b985f204e40ad836680bb12cc02e84a9082217bc2fb8601084233ec18d84b307ce196c91280b91a8a184432d84b31a5e0f9c0ea83d90cda0884647921d037215846a890530ca618446468be7190e312c2618465175d35468298c749a8b196c259922503aa2fa464b8c7718460c5466f871b0f571f943a540b983aa025c1ec8b0b16862d1c59d8b1b062a417458180b90316148c2b1856d0ae62cac5a08b450b5611ac3d54ca38756150238ac5730a450c6e02e8cfb096612a421086010bee17bc38a831b1a8930a627685ab0b212ebe13f8bae97e3130c26f431b87ce025c18d8b030172062c6474bcf8eca11522bcd1e90d061f342bc86748637196c25992251a5e0f9c0ea83d9243a06e42b0860f20a60c6c5f98bf11952328c18a85ab179d0c6e6148c3b01de0c6c6a4c4c324d6354a6a2c4b30cb607541ec866d06160884647860f20a62d8c5878b211696130c22e83151a7b353c3a54bcf97e2328c66f84ed1be92f1e3bf84e48e2b017467d84b309522f1c30286010bee17bc20884b30cb619b418582211a5e2f3c38a8c8f87e2149a38ac1d50e2a2fce22e80ef1cb6354a05cc201017200ca38acbf319620c5438a4bcf979e30b46218c8f08ba130c0778625061e0c7c2148b8b0eaa0b443b080fd08ad32961d58ffc8e2b183c6528bf301de195c13f82e70e2a1c6c92487590cc20a4c287842a978f17bc5898b4f0966196c22e8bc7244a2c925e3cb6b169e130c18a8d4f178d33ee25984a90bde196c36b4c8f985a351c621472d9846325463b834b0c3e119c1d7872c98b33f4c8f24c1f8ebe1c2c7054bc796d61d2c5a746938d264792581c39f135b06ac29349a98e064de24bec5e30521244692482909207182c3078b4491fb056c05e48f98f3a1eec9bc48e18a6a39aa44cc65319f521fe5af8b3510fe15ac5b4488f8ca21e743dd88aa90eb) (ReplayFast.packedGroup 6 0x2ade52686110ca2355c3288ad1153716846c24a958ca22a0c5a18b3f0b46183466085ab16821bb44a7c45b1b092246011834d14a222444a78a9508d6325254ac611129e2a5432885a30f661e2c3048c8b033e36a46c083cd18a12a5656b8a7f88ce2b3a4a7c65114fe2a546448c950b4a253a54aca7f0c2219446ab4a858ca2253a53fc65115a22b5456b85a1129f186c6d6489195062cfc5a289030b4a30143cfc46716751e663cc904a8c5b15cc32385f516c915e63bf8bf0869b008c259834d0c2a24e43cf889101de253c53f83d90af22a14259861512720f6432880ef166a18b413e8a95185a307c6a94a958ca2183c2d186610f9a1ecc385875d0f2e0a4c6a9904b033a381c615462d8c1e2e2c5c285a30c592a16328860f1882306c2d1846f0cc21f343d9870b0eba1e5c214904b0bca30f483082928af303bc01184b30c2a24e455d8abd0ca2183c55b8b35082618942618d53152a1d543ae827d0af129fe3078c43157e194c2d187cd0eba354c618494f9122008c259879f069a253c077802309660f6447c8a85153615cc53f845b08de191c2fc863120622e6253fc4b301de23e453f8d49166a2ea254dc8f314fe35246574a8581de2a1454d846f08ba2b0a54dc0ef1a922cd454d4a85959611bc6a48ade929f253c542846f08ba3172542c0ef175e29fe30786530b4619843e686d30eba051482b8428929f2fcc5704891804612cc3cf834d0c2a24e430783d9160e224458c8b2914fe2c9459385a30f9a1ecc3ae879720962c8c67d838b16392246011879f069a2244542894f13e62c1c3078d578b463612542ca8f150211bc59a8a7d062e2a1469ec4c31a792cd62b9863115f3120c3234891960e183c5488b6b1672168c83e479f9fa6008c1a68b071122008c57c8b350f3e13bc2b68b6587e2148259ac5a31aad2be631a8a8108e212043738a8509860fc426f91c7237e1df41e18af891232c1c30a860f0cba2a445b58b390b4611c43e687ad11221d74381828525062d9c277856d0c661484303838b1cbd1e7e59a847116ca4a0c3e1877f0f3e137a6abc61b0c1e366a5dcc60f1bb92ed60cf8aa19aae4792448c60f160a18846cd434d80460d3444880ef0c1e29ac4ed819f0b4a06bc14a870b0cc203d469d4a979c06390a448c65300460d34077860f07b2224480d8bb50b421eb43d992490eb21e5c82a80ef20f6382c2d08aa7152e412c1c68aa120d210b25dad01b0ca603bc30784b307b241742d187ad0f6649243ac87971c162ee45dd904b1c522ed282ecaef153e23e482e501b8ca603bc30783d92036168482987ad03aa4924693908120aa2732840c6530c1e16843d6875924920a14077903108570a442f289cf071a10aa83dcacb071a11bc216501b8ca603bc30784b3203641742d186610da628ac7f381230289406e14283d9203640c6329860f0b46198436987ad249203bc14a82910bc622640ea820b040a1a249008123061e0c1280dcaef01de406c924875905221794214846f158d406e3be8adb158e117c5f84afb852a0a442f285d90856143431c489180463f4c1a6c60f160e0d345468b5f0b4a1eb43ac8b35071a48e45a7458d8ad6223a1a6cb0707b241ec1a6858d0b42183c259865d012e0f6457d905319821eb40ea85a90f121d648188307177a406c4488b370266248c923929aa0632c641c68b1da4722c726adc61312712bee2d0860f0f5a1c0c3c4908515f611c48f2458d87b20d3430784b30cba025c5b1888915122bfc59085a30c4e0c1c49c8bbd0bde17c45b084a902661e743d992470fba1e5c81885a90b1a356c33b50318c1e17342b18b3108ea223a1a6d0310c1e414c6609071069941ce3028304869b183c2d086610e621eb43c485a9069a41cc2b89080a0e7168483f434da0e6420c2d58b0116660c5c1c6834d040a3602841cb671672159c4915031868a183c5b18a8915fe0c5c2d19030a0f72c1c25983d920f6421c8414f9f9f3e2ca2843c60f20a6075469389e4a10b15ac4915083960e183c32e8b6315122c842d18307177a2d8430d84ff08f2261283dc3d913de16843078cc10f5a19842d487890e6241ec2b190818b9a09941a7507f8c1e2cdc83ec46f1b0941ee49189e6a0eb27dc2d589f0a0e74c2454850718c1e16842388d84a0df16a42c4506988b61bb2833c19f20c709f41475043a0861982830c19d1c0d417632e8ab915da0c1c5de50578822048c2545055833e0a526cfc031003a367a825c4ed0b561622818c65315562c82800c5ef0cd9347e68f86609fcf0c1c142832b05fd367e1c4837b1b3d3f4e2388fa381de365a235c46b18ed39ae18b8aaa8f1b1e343c7870b0eba39ac1494d979216365a7cfc5ab164523e618b88f89f071b4c398830906060bf4091830f028e0d3404c8265046539ae2f2842a9c5f16ac6604e298dda116c82b4e1387121402703c4ef0ada148a6fec421026a12a26fac099046d1776384870b0eba19842ee842a9b674154215446b88d6313a462c571118936b630884fe9a3b34742164c0789861bda5b4cb6101be2da2011c3f300452bf62d0879c8933048c24c47d3967a2cfc58d8afd168a2d0c5a384bd0b420c5c3e9403f8b523302011c023061200fc60381651b59301e1848c0705f9008e184803f004636b69138c078be21b5a011c023027200bc95f43f98612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a409185a10c22194c3e686d1028a03944a7843c9133008c3568419096212a4215858d15da168c3088419096212a409186530f9a1b440a280e5087a329c22d86f7098633322c6c12307b22a3c5b08e690f36194c3d687cd16d21e243688145028e0394105844107163602215c6ad004610ac44c897d150a182c25884190ca61eb43c4858d08760e2c48f8d810ad6067c559458d8c16194c22d858d163615ac81f8c1c8b1b182c55f858d15652a163298c190c1611ec81f8c3a92fb168454448998c16106425884a90246194c1ec897d0f5a1f3492487030da22264542845b1a322ad60728144950b2a148f0863d033e15ac56648998c16106425884a902462ad4072843d08b6226255ac6530f9a1b440a248998ca6182c3ce872b0f9a1b445428dad15de17540a38899040e0d3a4bec5a10b462b1c577888988f61e4e30d879288571ab431680230c16194c3e686d10f5a1e243818419096212a40918dfd0c2e025c0a280e5087a110422d838b073a4794215891f180a15ac59c442b8cba22245988aff25060a142158b5c9207384414a47d3850a0cd417e45e988b617a2356c6ad004517a60728d18885718cc76743f981ca116c21e43898962106402c80550881069e25e876d0fbe251405cd27f02463352011c42b0046293201fc6111a3d008e0d38023112200fc01180b90856069c91992bf00620e1c1c4822107f215c431788c50aba17040e543f987b20fe455d8ab687f318446468ad91926314c0cf85671b5100fe21580b9034e2cfc306923307b24afc1c483f9007e23121fcc42b167e2d0430683d91c5e2d1a18dc5ab20964ae46d542218c26197414286310c0d02e60d387d30636194c21581a707b2240c30880b91906322c2d0897c8173069c05c8025012e088495f8031005e17a41f983f90be224e22f4c30701760cb412d8139060112662fc855c8443069c05c83070ca610ac0129233012e0f641f992bf127200c41c485f10bd20fe419682fd05fe075439a81230ac2126455a85a304410fe618380bd03f60cbc17e40b981720fe2481c42b12062d145a38b3f165611ec2b58cec89332b4456c849915a52ad663e8c85093231fa18dc1a706361f4e30a83f3257e1b5c6cf44998c3616842b28d4520950c6e2158499034e1f4c18d49cda47622aa3e9c5a10c22194c1ec87d3190625f63e6877123ba31e242ac28506091f4e1ec8a470b42184432987cd0f5a1dc438187d323ba4de42b58c468fa718443e6877123ba31ea18dc42b0932194c6468c8b0636168c0118ad08637186c18d8dac8933069c42a842b034e2cf45a384bd168a186c481865307b22cfc2d0868f20a61f4c3e6830f03aa0a143b884990609248e2d2879c90ab008c44847bf833e27323c8ccb70c6d1e36910891e8e5303b421445898b56188c33a442b834e008c448842b07b2069c011860f0b1203bc3948651257e00c4017801d06f606d407c8a6b0f1a16940cf87cb1f8a495c1c68c4a8f1b03bc5738d5115b91ca63078cc319962bcc32a819f0b4a410a2c4c60f07b22d5c5838b6b16be2a3420a85a50f96495c39484948857008c0d38891156a008c42a81a7085603bc329860f07b216242d08cc10f5a16a42d592490eb2415491983d920f64afc1c488c515921efc57245898ca6183c91983d90f1a4afc1c489230b461eb43e592490f22412c56785a912fa1622567c8c5196a1efc633492395c6354456d478d8ca6183c5768cb90b4631ca215c02310aa03bc0d38acf01de194c30792330cba0f642d08cc10f5a49243ac92bf006200bc00e838701f206d4491842b033e1e3469c82931f8e0e3413d827d0a5e2e746b38c6c885703bc21549238c1e194c2d087ad0f1236a4491819f15992c6e0cf8da8959f0f6465d8d5119512ad67e988549513168c55c498d81d6263242ac1a7156a008c329860f24660f6454487cb24ae224442a8cc10b524afc1c49075118a41fa55ac65320e2194c30781a707b2008c54487cb24ae224442acb5516c6105442a8494951318b4448cd9f257d21562638b4a8f33380c216478d81de1e346c0462d8b42168c544458f89061bb21a6c4ed0b56328a0d3c34d0966224430a8939004637f41ec858f034e309c58d8c23156a194430885a30f661e5c8258c2107e233ea0d3ca4d07b218b422d87990c2221545678651012e0f9c2b981a7132a06742d186110cc21ecc3858b3b0f2e0a3c13285e320de1732567cc970ca6355a42ac09707ce15cc42a8995033a18b422d84e50ef649ec14a80e912f11e66316845b15062d0c5a385a307b20fc42728cfb0ef61e645a0458f8966224430a8939069a008c2c78c25184e308c55a8c130c3619442d184c08b1f22441a6802307b22c742c78a4f00462b3c30d8b23189e11ec93187c30efe137c2618c76964718441ec85a316460fc429084ef0b46194430887b30f2e412c5254b3b8e620d3a4cac5290a460e7c4ca4b238c3619442b193d2959f2b5c560861b08f6498c3e1877f09be130c567458f8c22325c56c8c9918a6194c2d1847b0cc21ecc3d684c10e621c2c3cb87030baa0d3c2c7820523c12c761a6802315062c1c5a18b47168a2cac58cc5a3152b186c2604891869a008c1ec8a5111222a5455b845b0dda293455dc6110ca22aec2d187b30f161e5c8258c87033e36a46c083cd18992aee5688e2f15a5) (ReplayFast.packedGroup 6 0x30b267dc4d919e702ec2e14ced8c36389a5c6cbd1063e2e32592cf9f1649302660685ab181133562b489e6999b12dc4d44b6b999a11c45b54ba597da20ac5a345818c2216025bac315062e2dd25b4cb691749118e4cc8462999b31c42378c98934f1cb44d349bf937e26ee25c89ba9983130c25e8a529973015c07b4b7f862e0c545bf4be397c6131c5f240d581aa035c3034cad85120b22643c15f067d3056443937896c3321c1754b4b85be2d2a5abc61d195926a64d4901c95870cb4679446388c630924cccb6108c22d8423c89989207067c481499b96ae11cc60a4463985e118c4cd4a7f94fe11d42308ac288d711c42354cb788221eba60ac9a308be26e24cbcc15170604044cb4389833e0e22655c623195532d63198558992f19443298c9686930c5c1a44caf85aa1922610cc210f9520c67a886768f7b189426384170f7a19d2011c0230a2513e627c8e6c81fb03f441840b9898e02e2568c38b15a11f661ca844088af1f6422b47df8bca125a3c4c5a50f1102e63dd87b90ed647a405c8496875f1d2c1d787de8f1318340cf87ad0a2f1e249248295051e03942f1851708810f6e23383da9367119c23f89b2994f09f431387a295e316942d08af095ab16942d08ad4994718bc2b88648992b30843804c938c4a105c26387bd0e09322e0cf89de9913353c3824ae588d22b9228bc38b0a2d321e9339062990712f426189b28f1b194c3c64c779ab20a42639d27b0d7d31b62b38d5498cf02a42a74c4d8c1a36a2625c0ed1c05311e02780f69887097c7124c3d8a4201640d645938cba164a4d3c9a7188e11a44ce4c2da4c647ac33b43db8c3e0f6a615c0dd2871309e44c91dc9847182c8264c21a4ae125a4d3c46508fa269a60fc46f197e48e2609c4830c99301620b84b924811ffe0768e030ffd300e15782fc97fb489c69682fe952f03b454b4bf98f3a1f7433a4be98ca2194c66844dd896e13725e7c27d162514962778524975f48ec9314ba98c2a13bc6b14abf8ca62afa5c5c4151bcd2e06525856914692dae23f89b096d311bc5cd4b6596ca2cdc2378b4496cb388c3cf4b6188f6304a5afc28d05f923ce4798b1d16af26bc2348c7896a748742ad41e1a08244c477491711fd2461c124829f0232030c0f04b4f8c36188430e8bbe969704441634b49979e1df25a1cb4316b612e45a94b43898612f45a44b3d8c16401a59dc2ff060202541464b23812602541804b1d88fe119c23d899e851b0a2c1468032963713d40cd4b138c22499257fd2bf08052bce12781fa8b270bf42c9860695d712e4572cb8123b92b8e22d8442894b10442f284a495bb09ec1474adb82460bfa569c5f70862191a568c41108752b1e90e855c894b12942204abf8ca219546614a8d8e560d3a4e2ca950295117622e8d48936f083c14a48998eca1db22f4c61b0c422f02215c8990ba6177c70b4389a6f200968f887bb0bc63fea011c5d91f11005601180250856008c25884190952048c00a861707121b5c2f48a8d16be2c1c5b585a50c1a1f34368814501ca346422d8c07169d17a62158023096210642548015071212c420c84a90c2e1b5c09185e914d616944ed45e98c22271432887cd0da205142f486110ca21f3436881450dee03a426189b6938b18445798ccb033e271455f8144938b03a44e24abf8d9a1b4c92486610bbe0a4a54ac6110d9a1b4c92486610bbe0a42486ce0f1aa900fe2d2803e8857008c2438cbc802b008c00a8024863712f45fe4025804a12d495f8031005e00741c38c02802b008c258842b083212a45f481331bfa185c32e8097156e19b436b82f507120c6c2d085a3121a2bbc54a862f0c0e1b9c27d889100660e7400a4a95958e34945758adb09860eac43ac17921a10c6e0118419096212a430b842b0cba19b417a81331bfa025c54a831b0c5e1b9c4488015073a21d4767431b87e2008c2158419156e2a5425884a90712194c1ec8b130876006c22d8e1304420c6c3068d8486372d8c590831b062e2bfa00acb13002a02f254ac0230962184432986610da6106454a84a8956b18446c24a9587e2048c55a8440927b0c5c3a5493781d223e2486c825127a130c48648918ae217042ad879b84a217321c4c4b1083215cc1cd852907122c4a272d249126d10ae01184b50c2e1b5c2728a950856194c54785a316b20f64448879b0f96495c8ee8b50807f067c01f4abb8c6613ec3034a95804613942158abb18ea2a5430885a10ca61eb43c48abf07163604567c19f13b92afe25a843b08b6194c6c24abb804631d430884e50856194c1ec889119722bb42d187cb24ae4774653431b96c60c6c5ae44e5804631d4272494fa44e0bfc12c81fa89cb008c4a7842b0ca62244316860b0f9a1dfc65e845b09c922663058898956f185c25a893889ff182c27f4ab38ad6288a544c19f13a9253e011894f0856168432984b5152a0fc45444a9588364afa544c60b0f5a492421d844108b603947eb8dac929f10ac0118617096a1b5c4a74a858c060bf24a7c3d911222fe44a785a315c6371456d494f8ca6182c3e68771152a317c8ee8c568857008c30b84b1127210aa488c0e51c1510ae011842b09620e6c20c844101ca10ec22d84a9024634fa44ccdad0f5a176448846ad89de15b4290458d8dce156a215c0230d5a106425884a90856163444c84b10832)) (q (ReplayFast.packedGroup 6 0x33e2418c31510623712073c28101ce0a4239fcdd50e7e16628a7c4a32405041e0638106a29b184c30b88f29bb318846ec9062a297178c14740238b4a008a8a4c1f11a4d01d6348807496132c240948b2ea28b0554717478d8b421e324dfc5c10b99255664189be8b2718cc168449f896a255217dc2fb0092164a1c3c387093e4afa619c0e52786116c6194ed985423b642534023833e008a15dc2bb0395450625a839b08753db60b38f6c88971994117844a8713186c2d28388a277106401251258c2e196c258866ca23f12f480e44578c4a115c38251198cd608ca888c057087544367c68413249d441e18f828305cd412e27b904a81af034c06b84a8819316f40644ff9812a3fe261fd1830a6a44a25e6c249037d2e2661f8bcd063e2e22824c40d209143fe12d8200888712d4221484d9ea2213287ec60f0f3943a60b584daa1bb43748a2852f229d437629a8531238937866f088b6a1ab29b456789f490af21f442b819f11e921b643680bc856f07440e682b7032904160658104a0b3371c0fc47239b8e1c8a354c13d0d5100de01b8076a0430a0c174500982ce04da7dbc16b271938b602c8033073238b2160c2c1056a0da27cbc19104ae072a7bec4cb28713c4600483b30023002c008873a804b0fac1504023804a17540114025804a18e2784c4b909bd38b602c81b499b3071c0d643af88ce0eba4aac6591779156627b8558922f0ccc1b447e18f2a1f8247ec307060223f41b348e986165202471c05906f5202623088090e39238629f8531233d20960ad8093017920661b9840500ca023c0a786b1283a0a949aa83df02525002079c05f01e520560ca81ce9003102c71643b1812a095c05e41fd880a0dcc1d8419983fa07e40cc859686a70d4c33645af82ae16ba387c4f10b311ace86e872a889b12c47884067a78637fc6a94035806a019c05bc635090d01a608c829080cf402403380b709b2113448b817300d23df47db8119204111364aa8824830b1894387874a80cf205440c8824806b402405b84d900da01ac03480350ca21acc305861b11c61c743dc91e900ce130c3a58f09238e454482c8f9721d2092422688e1018e055408c8103030a3362033c8e3201202dc0348067100205cc39248e3a1aa1ace01a88e911c6130c23486b291d300d480480b709b2238c03680690986209478490591f2e046440a4035806a23a287bcf511b8943b62cc81d50aa143ae1ec8596a1d301ac0349151053e4162872c4870879437638990c6a1b304a43a950d781de382a471c03511c54356233847f1001432613e90c2a18f09fc17450c388fe385a860c4b1127142fe2d48cec91c314fc4704955806a255240cc819098620024aac8e3098623a248bc9550986245a855c1191d5142a632b827f0d05429675f853f1dc93ce613b85cc90131eec3ab8f8c8aa70c242a945559012149a0bec5551a59028e0be80a31e7108ae0a8822a923f168448f4e6586123992020c0c10081415632890549a5712c469548c9849a23226d8c08b1b6126de4db8a8d8cbe084c10a8a8c936f1e743d6872b249226dc1a749238c1a248a68ec60f1a39312e721827f1895428e07793c2a1374a0492593c29c2f03a470b4c7798ee3712820cfe91dd204648205099897a1ea2844c091012e100a780c093012e12b26d4c3d31e0236a478a5087a3a2471c1e58f12a10b0acc3035083996212e4661468d84fe0c5434650818bee17e4071507f89e60e64290507d8c0617d41654cab8c3632aa6c2c6330ab92da66c28b688d6f442435b9118a0f7106420e91eca0eb0c44346507189ea06a4291506f9a5e15642de85c1040141a60ad91ec97872f0c6224f81846a08dc293827309ea13c41004b579f022d5a82ec235046e09cc1004bfd82be2ff215cc2b90c0d30f63628c3d0d55415e1d58cb2a0ab195c3298c0ea0a70e6420d8440a09b0e6c356504b8b7a16622ecc5d90e0940fe33990f6a063024c04a92269faf3f5c8d7409da2ae0274874437b812e0dea7b6c16d05fd3d7e7af8205041e3db27afcf5f040e43b280dc31505d11ade339911688971b14007844b0d6d401e05a82789faf46fc33991c29f8b15a453a4f9f89b212aa7c4c24f04aa16627bcd0ff1ef2083c8b84d3989e2148c69c8ecf80b21482736c471170139a605d8278987b4b0409582070d810636301818d1879397e3928c829c4f05948f642ad805a0ab21bdc37b00652f562388bd4911f182c44747259c4e3ed22dcc5b90f4a1c92717c0c7020938a613b82369c4f407c711c1191d49384e12c820088971964959844a9c2316140f14d319a62003a0b4c2cd02d20b2264fc4bd0986327a6c2c47b1b091a36346828e99573e046554e0f84ba0732701c2610b85379e05d84d89a93352457a4ddd85be42da5e1cc1106222f0a6e2c315069536b62788cd70b3a062c6a24dab85ca258214ecf1322da45fc14e91509b530f0c7834d9ba30e468c33991a69b0b2e442388b9a9b0317dc5634b8d8c662ba43034b7f96fe2e326b1c31516e135662618bf49aaf00e403b4a0f941a28841888a3293f7283ca4489fa97ab11ec5ea4d55984a0c545f54d5181ba181a6a4ccd103b630426a2c59d0b7e07e269cc4f10b3a507c2914ae9850e34e253fca7f13352b8657484b915c134e61448032941f0c5c18f8a0e9a5b097c0e64c2d8c36) (q (ReplayFast.packedGroup 6 0x1bc05785631ed20abc3f68823052e02cc04b8091010e009c00b809301e205c407481dd10e23e6c78e8fb31f4e101409280bf0a6a090c33e40af803e01bc049809510aa20b40138017104603c43f680b3012a024c07481711f363ea41728fae80df01bc00f82d480df02cc05a801f012a024c2b183410c9217e434383050166136c05a8341105e20a4424882d107220dc188887a803f158c7ee85e7003e02cc05a85631fba21b40138017012a024c75683430bf2180c0da864901960d5c2e180f11086212442088230fda16ac0748fba801b23040ed892a800f003400380b3004e005c2b188471fba4e040b880f100de223440780e91cb901be00b802701e200a405a81cd00dd026e04a8093050a0c0a037c0910126392c7a681dc801b0034003856309de361403785630b923d3a037d3810c6618540598091004e02542b186ad1c0e06746fd9119013637bc1198665015e19249f882ab0d3e2ea4569806e815f23444ac88950d1a237a037c7f11cb9001e0068563000e01bc9c080b50166007c05782bb060221b40e942bb815e401c0148ead10a2074a057c5e7016a02cc00f833910da3cc431788b105ae237c766895880df001c006856300de02d400b80950052024c13c8ed70bce0d4491381ad0c06148a037c00727020254049856300de179c180830306aa02bc2fc8649128501be006938122aa02d442382bb00de170c0578d328577158c65741dfa4f6418a003d381000d077681c8fb08137024404a82ba800f026c00380b50052158c0e581d3816a02cc04a8093036a0d0a0bbce4f02ee39341028e5082ef081c1058eae800f00348aa8097012202540498563000e4e0422488b1129a237c0e981771bee234422983111d1a3b4472a8ef51db639dc0ee81db03be030440c4177a2aa02d41d9817683a700348aa894d0ca6237c45880b5012a00a404985631286074c24c84af11a20c1418088950c06219c29185a3033a347a257c453062214d4760449999fe14d46774449801a455405a85630892170c2e640af816a00348aa85c30052074c0578ec2889302d42244453812a024c7698f051d1d02be29a80ae889313bc317855d07673f6c7d54007812202547568007061608ca15dc309046506d62fc8f8e82ef156c04a8093060a027c24c41179e3e1434795400da702003442081b502ee003408b85630a6a211c05a80b300523f7419f81cd109220b48ae8ec0836b05dc0068117016a005c04a802901260a1418181b5108214d415d885f107a073475542bb822e14d400b8029036a003405a8029039a208c40f819f1d5505de006809b822e026c057c0b50052074c059809501263af474280af0b86032c30183431d823b5c18282e5116a228418b88d6815f02d401481d3012e3b1404a80af1d9614bc2cd8940813714d4420406f8bea17e405a802903a602cc04a809306860c1403780cb013622ba065c097012a167204dc94112a6233429a831f1d8101be6fb80b50052074c04a85770b8601bc04d80af0a6a22b44a4831f118d02be75e85851d95026e76885851df501be05a802903a6025c77a8e7d1d8a437414f88ac801b02d405980950126003403785f90c660d0a037c09b1e1a01bc006830f0a56045c05a80b3002e025401480930ac602bc30184f706862afc0658fdd0c9206cc19f8e7b060609e46b98177089e245448788db0c1a075e2d08aaa82ef025c04380931e1e3a4c75d8ec91dbe10140a78de48197256448d844908a6113c64440af801a02d401485630aba0aec2b1855d001a39ec324809b1e1a256449784bd1dd5026e006830f012e024c2b1880522be12bc2fb86010c0a157473d864912b2246c4808d47112901be05984d900de02cc013811080df14ac08b8097012200ac00b80931cde391c7408e7d0922102c1b983df0e9a4d0c1db83b3028211141e18e591cfe39e421c83a2801b045c03280970122021c04a8093108e3a746fb8ef922be02bc0378e6f1c8e39cc7408e7d0922102c1b983df048a0b943a8874f054a50fc98386b11b5e026c00687da80df158c74e8df71df201bc0598ed702ee3a9a037c52b012e00ac00b80950126102c227806f1d223b54172824501960edc1b78eff074620140eb40cb8126025c74880951daa024472b873d26aa35a475b87d10d1501be295809101261f5439e92e500de16dc72482e5019636ba037c7d50e821dd42a6844f0816055404a80931d0e032c248810b00de0c7c26845b78a561f549a1840b02aa01940438093048a37a49a380c11d1222942db4ef98a56025c0498ef51d1a457c73b8de91df1457e05984d89bd30dcc20284911bd21f5274ec093012a21542b18fdd1d3a2124416915d862a20ba74ec0b302e23a7276bcead0bcd3b3618b8ee09d5b02540498eac86030254049830906013ab6183830080df02540498e871ce63b5c3ea806f1b5d35ce05980911d5a39440bb8d729d5b03040bb8e989c9f393c756820f1d993c3605984da9e0b0b947794e7b816a02cc04a8093055e0d0a08bc563108e02cc01388371e0a045c4148e7b02021fb2782c0b31fba05dc7504ec39e1a14c47614d33a2aa025476980971e0a3c342c2894d1a6625028acc4871a55155625a839b0aa9455e017841f20130a8480484a6843f0c2410f8253244e059405e5155812a025c67349ad874226b28a9c4f50352) (ReplayFast.packedGroup 6 0x3c941298f29049e3c8c17282511e42060c05681bf018a00bc9aa92e503ce04b42bb8585021f122c95f8f2e80f701ec7908f27056a092a03dc02f021e103403d410f832602b406c8f1b011606fc017804b243a3cb429f8d070cf902b612380d91e36037406d81bf005e008401380a7015a054c0a88f331e5208249c1825d1e6e3914790810f1e5a41241e28f2b07e20a84874410f80963444687810f0a8a3cd21dac151037e0314017818305ca203c806812d080a1b6c2458f2f26aa4afc2bb81e68573153c7964289840238c40fd424b80964e32124c02d0399091e0108027009602f20f2ce310e6a0c120dfc04b004e08e482f410b8496113c29f810a83233ca40aa8f1902a2207a08bc28901ba0ae2084c255017902961238e1080f74874796404b83220ed4358807b1e6a012c0df85c51e6d012e0258f2100f63cd40a686e30bd501ee0258f211e3a05740ad815f1e323c6c794829f022e042405286bb0a9a000c95e869700f614ac5e64117822e030c79281bf0b923cda08bc11700963c840a681e51e5a14d41e58f1104920ed61da8f2883cb012c7908117029a344468786e71e5e023c1da8f2908463c6490e802f03ca3c9a211c249053e0e4c33e43b582be3c72137cdc70401045e08b8f3308163cb420387f08327030c0c8d3831c8905f6120826e80f701ec1e883cb1e564814796410982ba056c78c88531e35012e02580bb08463c9a025d38302123cdc78c8e45037e012a084cf19017606440e5817d052e3cb49c18e451e3a3c9c0ad816102be3c6c6ba8f331e5204242d741918312064479181931e3a056c0af8f1b060a3ca417285c91e463c7c7928231040a272a084c6b50d7a4d543a2810902f606240c88f1f1e461f6c10182051b6a3c92084c1cd02fa14ac2a58f2d1e6a102c1e583b480973c740af8f2902c23ccc0ad8f1b017604240e681cb009614ac14b8f3710a61aec3bb88c882133c740af8f2902b63c6c0c981910b763c8a025c0bb039a152c79a817d1e5a072c14b852b029a012c72283cb022e3ccc20586f91e32113c1da92230211045e0b08f1c80973cd404092870096149408b896c8b770c146d541bf837e16ec6ce41bf837e3cd49fb8f268dc7030c42343e587263cb20dfcf27017606fc79083e51e32108e15a8422837f14c40df86b19e3216ee0ae8f1c837f092c78e816102be3ccc794829f037e1b8c3d288c887cb3c740af8f2902c23ccc339806107ca01cc52143b5889e0ed21f2c15f1e5209340b08f330ce6103c0ad8f1b0116053405d83e50d6251543d285bb0a5607446ea829704563c8a423c5cb1e49002e0058f23076e14ac6ea47d5852e072a087c06d000e02f46bd825d04a63c8c7908f25011a060c08780c30faa3902420c0811c89108e0e5802d28710afe03582bf0c0e29c406e91e3084520f62a783791e55043e0038531021e3cda41cc52b04ae3c8c1288f2504be3cdc03082391b7e1ddc2dd8837817619cc0e0c4d91e65042e0e092c9021520be1188205139d08ee11d820504d520b606d8d50848b02341229346815302a490e482994e235aa411c1551e4e0ad478c481f9afa3c6a37cc2b51e4d09b62c2823b011a358410286ef26aa1e9437c941d09b60c641364819855e3c9a409c6e71e59203e046903a901b171479a47d5814e14c480686e30f4a20342c287d51e5d203667487fb881a102479687f18dce3cba3eac14d00da14c46bd8f23030640344a392e7040a1a4478f83f11e5603449938e448fa301b42a48f35000e17040d247bf9712302c1888bbe8eeb2e2418b831516f51d3e85b8e9b023a405a352cb7f17851a7e8f28bba8d17047408f8f84899b0c2426646878d0e082c1028f3e8d0f3cec10390268bcf30940778b268b6f12bc4d845a78b4e03a40758a828b4f25e407789768aff11c451a455992ba03bc4b3450d82ca038a26dc2471afd13462de8558899b0c0c0b282fc895f03bc4c64499831a06ba1d9c4d703ba02f21a1c3430c8e0ecc2414453862e358a224cbf7175a0c44618442b93ca1efc51543b389b2134c0b3913a86ab105c22a43519f1216fc2e643438bee134c26c816700490c066a69214841b03bc5894007800e208a07bcdd71f69001e00380f7041a0ce4406856b0ff508360748007002e009c0788301068621c4048835108563c7410683550b4e1a942c180811cb90d5600b80290a06142c0d98fa486a303a41aa800686872c7400340f7802e009c07b83b306021fc4003860b012a21c41a884490686159424c904b08a6194c2bf879d0f9a2c4c3d687bb0eba09fc13e924915f622dc45182950136215a24cc80f08f223da224c301002e009c07b87f11f6a001c31a848487670ecc0038301002e009c07b91550fe2182c224845391f611e4409444986a221c48aa80b50ca616142bf8fbb0f5a492414a819d1c0e170a1d9c00706021fc48aa83b31b2e23ea1d9c017004e03dc3f8835586a221c42bf842a86a3025c0488093099a3e821a1c80d08f223d219cc4b507364222180c0b302e50aee4268d7083bb02cc04b80931f3d001e015921d000d074e10582071f7d04961839030815f17e43018556810f09fc63b401f862e37aa003c007003e211a037c0e91f49007e037801f016602440138017105e208c3f68611010e20b404d80f102e2212440f80e90ca226dc78e4087803e)))) (q (q (ReplayFast.packedGroup 6 0xb2a035c15b02e50016035800481e709f470b40dd81de3d0421640b9882e02e203cc1db220d01d60f8859c80db0fac2ce40618c0617d4164404b84c23692010c02122b6082c87a4021841e081c877401186e2363a005c8f31fd1002608192c528dd00160c48828800700240018f2d00da04240108f21047a4e0c722819300be012c005880d000e02f412d8f23011a00149a3880f271e14ac068883c8017000c796839300223cbc79b80031e5a012c036800b032235ec791858500423c840048109047a3722005c0111e5e023c0018f2d001201b408480211e4208f40c9804b00c2203c005815280c3000c1f2400b801204240108f21047a064c005804b00c219f2008c003102500260018f2d00da012c3fd8f3700123ccc2038f2f2616170469240098ff63cdc0018f2d1e3a1f441de400380060016005804b1e3a044478c8157240e3cca001c00b0096044408480211e4208f49c18e450326000c29580091e6e2034002840b0021002608480211e423c6411e819300961034004844f0381000e78c810900423c8411e93831c8a064c02f80791e6e14fc2068009107e1cec33e87810006040403a407982120084790823d27063914025880d0a6a0f2c40d8f2f00f23c8c80692e70d22037203cc8e51ff1018614f80608043043c12b8f2304be3cdc08481932706391403c8f3500423c7c1f7823b0b0a1bec797938f01bb0fc40688f2a80430424087825f1e6e01e479a93831c8a095c791823900d6064c00581890042238c79583d101a203cc34c80dd263205f413583451e3a076c50893ed002903ce8258d25147a14bc79640dda70639141f88f2b07a228fa010c18902124e0c722810f04ae3c8c12f8f37047202d4035800b1e5e161401080d11e560164019837906fe3cb42cf83cb147d01e606e80791af2043c12b8f2304be3cdc03c840d04ba3ca408481932706391402f80f304da3c7a079c1891ad901e69c18e451e560f1403c810f04ae3c8c084826501e63e644178f1e81e74e0c7228f2b078a00f4087825f1e6e103412b8f23011a097479482390212064c9c18e45104603ca03cc10f04be3cdc20682570212064c9c18e450a56151c0e2812d1e5e0fc4795803d06de0f1403c412d9e6e3c8c13293831c8a0f642c2859f147e0f147958d6d1e3e08c410289da821f01ac025930b1e5e01ac02583d9076202f47918007101a3cdc2c28007101a166c42141099e4a012c0848f26821706540e6400587960012084cd1b1e3903762288f2c815b34942a783850b2d01ee278852680c3044478c4021809601ac1d88f230d324c64348874900be001c05e853d04be09747928f371e52064c204832702fa0c6426d400b99d63cb40568f1b0016102c2028f331b123cba005c00b00233ccc9038f1c80170044790800b04ba091a005cf2919d63cb4062807b1e3200842d786bd0e8a4c840088f2102ae113c03081bf01ba4e14122800a81bb064c7928251048d00860088f21021e3c940c9829700f63c640ab802d039e20e40e5401180223c946758f2d00423cdc29f824719d63cb403d8f19018a093c1298f231e520a7c0a885ae804300440108f24802300640088840801314fc0044011832601ec78c815719d63cb422780ad1e3606fc017802d001214fc29a8f371e6a0044046808f1e463cbc12d8595040204d495f401180f63c640df81571e4e33ac796844f018a357c9c28d9d052e0a7c78e8f2906ae0b62004c00900220eda056c0ad02163cdc010c021004e012c08440ad9e4a091c0c9810b1e6e0374790807b1e32053c6758f2d037e0314025826104b63ca4791829f05ca02b4125812d0816122c0de410b81ba3c8403d8f19029e33ac79681bf0a7e1034123810b1e4a064c0dd829f030e3ca2085c24719d63cb406e8f2100f63c640a780c50096093c1298f231e52060c172829f02161f5c79986db25ca0eb409641bb99d63cb4206807b1e32053c0df808b01ba3c8429f867c81bb00b40dd80dd03261b5479240dd8376079c016822b04ae09747918f2901ba092a115c1bb0491079e6758f2d0042009c025840d1e6e097c05e41bb805a06ec12e8819039506ee0dd8f3503ce064c42341e79e5206ec79a85470a96079c6758f2d1e6e103403d8f19029e022c03081bf0042009c02591fd07ba08ac05e424b80f63c64045814f037e01848fe83dd117a0d140bc8f1c8457095c79188370455079e6758f2d1e6e103403d8f19029e022c03081bf018a00bc0258297021e3c940c98f97283a3c8c97282e5025a122c2cc92bf1e5e36bc0dec4d71e6506ee03d8ceb0246158c0dd825f048d06ee84080af0aae1804071418784a609647928f230326203a0a9cf291af63c8a0a8d2c91c09043e128802d0fa9037614b81ce815b1b0c9cf8183053e06ea03dc02f01ba0ae4123807b1e6e097c79080ad04b63c8c1f18297049502b6123807b1e6e097c790806301b23c6c1308f2904b63c8c172818304aa3c940c980ad011606fc062802f0db64e7c9aa92e5268e079c09684050aee043a06ec24700f63cdc12f8f2104b63c8c0c182551e4a064c1308f2901b23c6c06e80db037e3444687852b059e3cb41da8375037901ee123807b1e4a093c1288f231e42054436d81530a5640320a9c1510db6091c03d8f2504a23c841278f23030614b40c38f2c82a3036478d824700f6) (ReplayFast.packedGroup 6 0x2ba2146c035051928d601a8b3a932b00d44ca407f806a01fa477c03511dd26be01a8d7a8dd300d437440cf806a033a0d2c0350349082601a8208935700d492340bd806a02f2019c0350065264601a91e291af169446b497981de03ac4c048d7833e235a475c0e91fdd141621185051065193e2b28a3c89c3194432a864f0ca625e44758c6518de13844c5c615132217dc4c544e18ca61944637865518ca23ac4bc84e108322642270c0350ca231ac3298c6f0caa3194475897918a60fac4d585ef0c0218142ce901300ea07dc56688f709c204cc0de44e18ca21954632865318de12cc4bc89af09c20e2c59c885d01de067c02780511a7526be1778d12935719443298c6f0caa31944758979132300d4012813319a60fac25983b3037a07d42cd498d806a009466983eb05f208242cd44e192f2177c32f86511c62138459c45dd83e22a1403a44e181de2b342ee84e0931700d48aa84f124c23434036839f03ee0bcc47d49878962342a1dfc035077d25fe0758144916312cc49c48af916222ba4bcc657142125de2338bd6926319548fd40098186002211ec931047920b60e38cb4871f20b4088436f86de0e3a4acd19b226214fc8d346278c4e0c7c64449538962345a4a6ce99202a0474856489584fa2252053c0a700ed2526317864a8bff2904536856714e502be30185f90bfe18142ae8c43015d251e1cd84b519ed250e2ee82910bbe179467149418b522d82497c4f50312148a102c2051eb124ae7d583a2923717ac0778292922b04a4649490f86120bf2480d1e3088123ee32d860711ef108420f803291eb4384869853f213d2396219921691c7364465c8526836701440d942438ca2195c60841e38306090c0f148df823a427246dc30903e208ca46bc61101de410a469c4bd09723172468c4dd19a5233630b8c3691930c1c17e48c7802a04aa460cc8b13ed074e0e98002916f2ba484248b5a4460412458cb1d08d2268a387c1f10e1d22be58e89b908fa316a456caf115da168c66448a5a282180467c48a38c4612f438242a7854e0d2a450c0e921351fde6ff87f68f1b18343c6484382ce4ab231dc3110c76210a1fbc225045a149c1fb859c912b1884823488d8c16350a443c45317c121ee66a89f090e30c542db46b38d660d2a436c0e9131d0b2625e82c890cf0fc42cb45af87fa16ba2dbc34b27ca4de2257c4af0b6e03a45a340f1804e03c2430c84d0529217e5598a2a90af04a464a93c2859304a4164485395ee03bc5b9484d962e03bc5f64823909a208c4bf484d81d203ac58545db81de2a542ed4849909203ac0748b44909326bc077898a908f03a404345d9862a176480d484386224082420cfb92156408a41ec315143920c63118830907305e441e85a1107120f607a89f327be3ed241cc0f5036324fc7da40c1818206c241bc67d0e3920be6a78d70904703bc0748990903f03bc04342939bfe0a4a40dd02105ce0414964900c9033180c2fc85ff0c0a371c8374813882e131c22a480f993e33122bcc45f0af108f611e8d6e901b0f9c8ab444b8cba112a3f8c6010fe11f7e32887de90031014805425d8bda09723edc65917cd1f6625a87d88dd74b8c61e4037817e00da338c2770ce1111622288008d5f18d43ed412b89621baa006c65902be196c1308bdd0b8a1abc02580071c6e024c6c392031c7e124432e92d91c0219940488ff9046604ac0068df28ff71944735431d8c1e0c722eec60f0bb91fc620f8d808fbf184465342198b4a086208dc11b1c451f6e30d8b568faf0c2c71447d5850e2aea3e8c56b19011ece1bc838308811ebe62a84c318c91e9e1838b3a829f182c3088b5880ab015493a405781e203d402b8d2a820b053c08247a581823ffa3d0c4a3257d05660ac867311a509762fa86030bf6319a0e8c25d03a111fe23f8860876b37149f283b48eef50c411b4749896a1b5a351c6a306951cee25a84828df7130c15d46f98ae63f72371c1cd1b7613d429146db8b9a4f1c9fa855a8d8709dca188e288d63071c0cd46999ea21c1234bc12918411a1e30587a68cfb4f946e2412d861604b22f5c0ef0859176e07781448b7712cc1f38397080516be11b8231061243fa2cfc4b50875152e1ae81788a8f10e402e409981321a1c79e453d855a3642115c101045514b613f82928a4b10e407a45018c1e1e82153d26d054d136e31084518c164f4a211c65705061eba204c6110f6619843c5870b2296144a1f2c06d0c0200921dac47f0e390ec6443871c875b1f94382439388f61c721bfc4671f210dd618a874a864f31c42338c5c85b3064428092451c310b3e20c83eb1db21102164d27f05731f74136c7130ed61f7c17440118812004202ec05700ba0e8a04cc0990d0e4094107903484d70264103809c84af00b401889950745095602b82c484a7094c07580ef130d094e4d580e91681093e188831f1839092e2038d9284931eb42ed8510848f045470182fc848b0c2c892423b81a6056c09c422b81d204846398e0a83cf2dd45c241c58b3a0fdc11a41c183e20c2411a41bf896a2ef20dec5bf017906ee1ce8e6083271cd42c94191805e0074078418789722b92010c0211eea3d841028f6e82fb41040be8f8b023e39d20bec11d0236398a0a9c5f70c0a0b2a0a8cd2d0b3104b613b8362821f3c4c78b86731ded042631881039afa)) (q (ReplayFast.packedGroup 6 0x148229cc0bb0a711e6e3298a78845f0734128822e874313bc1d0898e859b043416645afa0e214a42c385ae82a337540a846b7839a34b43cd459390fe294215fc927084d0ade5f88a36853b180c3f84163963a02dc31a816305be24f213ad327250e14a20e3c9650ad225ba0b1c56302c602dc12b8b1d038e35f441680f504ea0ff490980f684eb095c58e85290a4213d413a81ad242623a213ac0f51afa0064028811102ba03da12bc39b1a6e45020e3c1c70b262c7405b81630c2a0a5c0038563057e20b407a86b7072e0e7c9438a830dbe095c13a82d10bee155c156941f1a4e1b7c1a283f107f640243368d0909a60d7472f829c84eb24bc6968f390359095e30a80070ac6148c12b86010bea0b4415b8d2d04ea173235bc5290a42180c2fa84f50d6e0b4215fc79f000e158c41b8397073e2a0c15f85f50a4606b44978505058d20de2948521031a17d415f482d800e14161988504903314a41cb89948fe3063429147d1983e295a3cfc36b000e158c386cf39009604b215fc2cd057e0b2a35bcd2d1b761732327c251056d164e7e28a42857f24bc70741c78c6a058c2c986ad1c0e016427786330c2a001c2b1839b072e12044798ac71506071c99388fb0dbe134c5d482bf02f2255486d45938d5a381c02c84ef0c66158c1cd8397090223cc56381c7264e1b7c0d6855786160fec45d416382c60cca268c6510c1649a20a9c15302150cce3e8864f0fa228ea0ccc1990b350b064bb8a1082c7058c07a8981156e058c07a8633130220641998163058206bc9b889370ac6134431a8487163a32f40c984d3110e42fc2ab42c186660c2c46681911a61064e20c84b11db1058e4c08635032624dc2bf84892706164c0d7881901760ccc16082851fce0c1c0998f6d104a0d9c0b185c901920fc435b42c1930220642c981930afe24dc38e87bb24f64e0c31a8489058205840b58725106e1e7c9e1882b127e067c2d342c1930220641998593035e064c2bf89370c6a12249c186df0c66158c2ab85a90b9233b4443870d058212cc0ae815b02fa12a41ae900085830d9c33587251afa0b043f884a88e1b130c38645578dbe158c6cd85cd0d6e0d6c9fa83fb0aae17b43364819800e158c4d589bf0179164e0c9857f130224dc003856304ee3ce418585a90b8216f461680bd061e23a40ad85931fce2062268d04b0b7a134479c871e903317c4143881903651b0e54489ec832718d40c9819b890e110a0c9c9810c6a001c2b18ab7096a0e741ca83f107fa2a0c0648193035e066c4c890e4833713ec0cd419386161b0a0b1c28506563f9c69381630325066e0e3882d0546066a2c9c8e9132e05cc0ae81c70b25265e13b8f39036623a42e0806b0511264e7ef86ea931f185c4c88ac292ab485c3928954930b0cd419b80bc80ff244403f498389b2059c25649818c6a0b7c2438b1d1279221e49b88870ad60c6a0d9c22f036608ca4bbc56b143124f60bc90b6926f290c2b58a6e8c5b18b44f946b79fae043c6e586b69223444421e457f88f615fa41bc9810ad6261240dc61b0f9712f45d7479f931e15ac4c9470d933e15ac4da44798f3e118423c89828c772ce42b58b628bfb05b405e45b79afa0b422b2c6510ca6332a282c33301790a4e20980ef052610a21dac4c308ce33b2193c93d18ad0c465428a94859313841538c7118d22e6c5ef860d05920c4415c8c63048a1ea456585a50f950ae618f9099097a04a415c4311854e2e6c5ef8b3718e20c7c6288d4718b50b261538c1b18e22e6c59b893713450a9e30584e1054e27f452183270622116c4bb83b5059209143d48d190e02039470587cb0b4a2a02164ca39063e0b221dac31f08b60b2462f8b310f5234643808910875f12f413e86210c1642645a285fd0fba142c7fd43118e3a1eec3dc8713075e0c7c81087a902522b1418843af8e3a1f0c3bf87bb09c22f6c4918aa9048a4a2c5ec432791e61e4c52142bb896a0c2c68942a9882a1412153c24f0552206c1938837075e476c31d82830c420d2c2db82bb1bc60a9c3958565088e0ed438648378e3a2dcc3dd87b90f8a1c4c3d48731204204a46e28c168c7718ec59d8310864f0c9c5af481b973a2dc45c191d9106d0aa647982a88e1b1c4c40d42a996b218841278b5f0e3a1ee43868b7305060aa42e7899696e7173c5e24b5f8d2630725accb9d16e220dc5c14ac5863e1c743dd8713165e0ec45da8cdf033a2b145abc1d50ce1221e25e87ae875f0ebc5eb47a9863e47a49bf88870f5106160808184910f12dc4439020968b12f43474b3b857618ec25b888782461132229c12908a516367cb858c88a71f2c9bf87b6862304a462f424f86222e0c188824f17890c46443831108a62e72585c9e712ca08ac51b41ff9b8e07fa57dc28502d6059c0f282d095ef058c1684af18152156a576c30d0cd91da63b4849a95d3121c85b422b88d208aa571c38b01ca2b8a0ddc0e3037600ca572c13f20892b3674a9093023a403a480c61f08a100d601a8900876700d41d948fb806a23ea47bc03511ed015601a80548f4f00d43d348b7806a22da12bc03504ad13e601a84f8837b00d40de4829806a20a2025c0350095087e01a821e958700d45c646ff806a1bfa55dc0351c592ace01a8ff8952b00d45af4825806a209247ec03511f90dee01a837a950b00d45614a83806a) (q (ReplayFast.packedGroup 6 0x24fa562c3c51c412b0e32782d095833ac41e290fa9573242c5b14aa98126025c2554aa3850a16dc17f4a9f8b5243aa2ffc4170bfd16465f68b470b22321254ac0d511c51ac614386b0952732b4a1b82c6921703bc4858d8d0c6d071618481f10389079e0f3824f0756085a544caf71c6129f66ea8c02949717141f88cd6946b158c2c38078937f11a45f849b98b9a0d4413c43d38b8a0f4a1f1c3e326ae078a4c3c1d507b2339a01ac987006926de4298366936b158c67080789347415c638499f8fd2149a4ccc2651be9265e63c8c91075631424cac60d17a5263e24488f30e4925f69518afe9283074c7de47e994e21fa20dbc263036d05de01583a32111032e06586011e01059617e834105fa05949134099813204640bb4449896a344a098cd250a9e00c422440e38262038a49ec97d128224f24c0c46d233525f68d58ef1079246ba4a0c3cf07823bca393cc09182114c627485410e4e144a297c5310a5e44e2224c4fd1281079e22481e7063e2dd45e449778ca22fe24aac60d1b0525066a28596927b3bdc1e291b2926f1a4c25981dd006524be25c8cba87d30fa42ce492789b212a2407cc9f101e12e4659482d8572272a24ed005093a3c52286c5cd04c233c428680bc87a736a41e98efd1059249601783a28b1b16f4064858d2095246e27a85268e1b1c341b548af8986290a409c813115d23f62cf833913212396429836890272c7440948d3896a100a08ed131023a40ba404cf931011221e373854919ad21ee2cc859b012e0efa386cdef0e191f4652587d114e9217e1e783c92319214e05d81728f5f234c3d7482d87a63c0a409c47d08ca26e2404c809232120368d091370a6a46a2404cee9078a466a3f9c129027501467548c611d4900d62aa8339073612d48298aff00a200d48a992d089f3359c27c8ac28fb3435c52642498c721eec381878704910aa63ab82a88f9f15541cd9153035600d23d2c397073e00ca341c6210c721eec93d8e0b01ca1e946ec45118ca613ac2888ad10d051ba632986e885bb2c7416e47cb8352149a3dfc17915d11e960ce85548f37168c59e42dd82f218d416e8ae88f270ff429347758c6a1c8e24388a48e2f0f1477640cfa41a033a374c5a30f3904be013812e8dc70cdc57d45ff8c2242a2153c635054d0cce19985fe8db7189440945dd8612177234bc37d11c91a4e259880c8c7713cc416441b88361f6217dc2f905f5182630889b68bc3195c34b458b8ca6162a084c2d30211092630682488147018c05145cf9d5a23f210fc091043d159612886e281e71884079426b84ca09aa167c4b3059d13fe960872289a3195c3f944cd96462a52260c0890f49127608c905a86cb4e345c7815d06c911d620b84c70d2d11860728952877719443cd4349862e2782193c133062212ac3028f6c862304cc25642c18dd2086c266412f861200bc00c8a95146a07a409780bc857f005425542178eea1efa057c5f1015d071e2388ba682b3103c0ac418d831a2a7c2d08aa2831b168c2d28bb683130c1c188407980f221ec0c68079038e062431090c8831b01e443d818d00f20ccc2b481630ac6095c4a3845b01ca3164503418d80f206320ecc0ef0f31063643d8fd3170106260b189fc80f301e42b185c702c601e40c481d9031a18d4457862109c213fc93187b923d2085c63583271831085e2d0850b154227ca0ecc635054e2e5c5cc8b9d0b42134425b84bd118e2e520c9c1931a3106360c481630c6a0a9c55b80788313158c0c681890ad6221c42f8217126d06260c48079048a15ac443893714be188423d87ca8313158c0c4818d8b8e01e20c4c1890ad6058c0c681d915722bbc10bc31708f61a4a0ecc47b02c615ac0c6856503b2085c59085cf0c75085e3108aa1042213fa0ecc1630ad60634310856503b2127461d41d98c42498c3e28731069230e44be84c0831b159454f8bb716322eea0c4c47b00f22adc160893680f31e4c703819d00f218240b1818880f31e4c2b180791c0e06743568163031a11d423086db13322e4c62e89411659063603c87931c0e0674356838b02c606340d6ca0d154227da0c6c61b0e3a0afc3dd85e524f60a3c4f285cf13c106264f48aa113fd01e63c98e07033a058c3058079031a06246278ac1035a2e448318b2a835b168c270921e831b1e4c3568563061609dc79c85c107fa08cc0b7855683131e4c70386ad00b2158c0c684710ac61e4c70392890d5a01640d6818916a616a403c819d0716058c2f08aa1165a202459c40798c6a058c42987930f9e07643c98e0702c6158c0ce8a5113fe29344e88a130c360c7c03c85a303b61c5c38d83bb0fca085c33b82650cf1076631a816303b2214e16d879e83b31e4c0ec87cf9c0e1ab402c8563031b185449c8307055a507c0c687cf11920cbc49245e1a0aa182c2f0885283b311d40b187930d5a0e2c703819d03b2249a429cb7d123627ca2f0c8530b461782429c92f1525178642985e1125f29f448dc27f123517860ed8bb90bc2162a429c8531a39076655089f3138e27dc0ec89e2924f415450489c90b46347407789e08f2715fc3c98936910f058c50242c182c618d4153856b0582221c4f78a6b13ae0c7c0ed8b0f0e39221e0b189fd0ad6281241bc39b0a5120b61cb8520845f375411743a189de3cc41bc8ac687330e641d047f18736) (ReplayFast.packedGroup 6 0x273c35382331c4e08241fa87b4854f2144a0881ca85070a9c00e80810cba0a0c16486950ae227f400e8081147a19745088659147e290c2d5831f0722380c35342838cb619744368c6305062642436c57304ea1a52153c65b0cba0a9c4c88b090cba196403c89a316e221b444a49a38252196c51c49918bf6236c354498d99f21fc40ce85631829071627881c500f51ca693d87570e510dd687b83748bab1d5c93d85d521f9262e18383508e530a442f2872886a30a1453e8aa285170c3c1a841b3860e07c413b81b30516262a495c1630711171e31984ef0c76171c290839f158e336449548c589ee032437388c492ff12cc5de4955835606a4019492f85aa18c416f49258bea180c561907c89330c3424c830481c7043407148fd9462287c18a8a7a91b74c9c943852691630164029905c8fc33b9c77584911d151a2e63e897f13790c6e345831b19511e463f083c307a23a82387c4670f210fa62b6858c80eb3394301807480db0c24278870f03e22c0c1f484cd051a098403647a58c22410a02dc7a500b5213e3dd87b90ed647a442745498a920ef2392c46912c91a2e18d892e82371c9434588b1023639c2458c68b1cb91fce4fd8a0e8fc343141e58e9e8fb32ff471847cb803224923dfc46b0a9d1ef640987be8f6f2b0487c42d985b2181a2f6d12d081644ca19ec163067913ee4bb85ec83db07b427d47b39baa383c17e405b80b6149a3d5d071006606ac40c47a989ea1f2a3d1c601135a264237fc65b09662f9a338c46519110d36261834c8caf16ac2d189768bdb33446a485ed199d18b625983eb201117b6276858a8bd318cc356856d1c0e0e8402c8cd8869b18942c487e10699177e12e92050a41040e142810305fd173e30889ee80b7016c37f459189b2129a2b5c1f10aa63e0c18787aa89cf09fc31286510252105c3de90d90b521db43b987a30e36139c8764507a496052a272d1ef20f5136e0778ad6838316940e0446f8c46189452b41d393e6067c4ed41538c62184c0a982c68007000c0e9820f1fb1078e0f1895a88d706443d9438f871e49140884109850a0cac0848fe68837064420d431d8b4a0c72176c45f05d9108e3288c0686a30a142a9431d833e2552176c4130c520c7215dc46f0c460eac261910c8553130c93c428382522f7a10fc9a3199d070632881c083c7067c4ae41c1833e18340e041c7989a27ca0e0c7ad09ca25520dccac51c55064e01881b8831b0fac0c9418982522e2a050d1b50a7e44fa048c30903e239940e083e901220284146821f0999059ea1f81e282cb059c26c406d83e2059201fc2dd00da01e42b580070ac6140c01f82771e7216fc1538a8503e2173a01fc06d0ad6140c01f8ab7054d00fe036856b148606240368079000e158c0c686510c6a071c5b28a7f007e2da20e3c56b0e3a308c3dd87c30b4a142c93d877f11fa418c540418d860e12cc45883eb0bda0c9c1a880bc831301b42b58503054d01b60c68189096a01b42d086530bbd06367fa806d0b42194c228418980da168432984db00da1684329863516d22cf2036c18d0cae01b40c489f3156e2f042f4860d181e415431c8dd90f76136c28384231962091420b8cc2831301b430b82bb0cad01b632b806d03120a0c0e387ba850711ac31e41c78cae01b40c4927b0fb218b20c4cdef04ee06241858def050606340e386210551071e0e3890b174d0aa60c686390f7649ec154890b21ae071a154c71324f62e942c8819d16ad0a0e25983eb1efe17bc2f684a70542404c0b381bc80db195c4f9830b031a37bc13b8ff5160a2d1c23886390f7601b458b818983e2236c1f480a1031101b6389860d1bda0a0c1548b5b1efe17bc2f6802500da048c0ea82ec8caf195c0c686711916376232bc7a9031a3fd454886570b4a11423d4c18d0f522d1c238863d0f761edc548865f12451ede238888c8f5306340118fd315b119c60118aa6831b06342d08686831b1edc4f9818d26f21eec389927b0c5a435c6ec819d0ce207548838a4d156e2872316c30b1fa62e8c55b8245119a2df43f98bb0875f0b6c096418d8f6e4de43dd927b0f522a7c2818a99131a1a1c2d0862d031a2b9c18f83ae8f531edc9bc87bb24f61ea454fcab7153e4de43dd86510c1a1e7254fc5030c5a063486b8ad48f534de43dd927b0f7219443068a990f3a140c316818d21ae1ea456a4a99a6f21eec328860d131a2bf4556498da6f21eec3288922909f447c54f884e8bbb0fac03a85dd0c0226324c5ca850aa523f654c8a9d08e24a2a3dbc7b7061623f432c88cd04ee4de43dd871324f6262c5658dd9033a19c473281d5220e435c5094acb8c6a2b2c5b4881a95973f4c5cf498b861623f432c88cd13da11e440d48fd9efe17bc2f688fc8f6f4de43dd86510c1a1e749bc87bb0e2649ec2d2898b1392376470587b701de2adc4e8498b8b4a271a47ed01319a616a466647b79396441c3db81d5024604a41f286c2911f1cc46e245df967a092457185de8bab03bc14a850f1b65174e3e1847b178d092630582490baa174c6f8488d911e27da32bc6170caa195c5ad90c1162d177e44685d30bbe411a358d155131513f61cd88fc89f713ec35844498c2e11221f4c4fd07d120e6212883888a7195c22941bb883606ea17dc2f705f5262e32c898a87ef13c41fb4159849a05622d3c5a70b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x44b400986b51bbe2004245802f22661244836909702b6132c09c402fa25a050c8978373080a40bc05f83b700261ad46ef83e109da15dc400848b0d760f742958039212e05840228ab3223a04147019129008e41b409c8843003200bc18384cc808f0d142d48143225e00f47e78dcd1ba2124c45e81410c560a6c7b28299008e1e7c9684045a25a050c8978373080a40bc05f83b700261ad46ef83e109da200435d83dd007200f47e780c700ca023c6e68dd1226e1f9c2d6853b0af616ac99390e3008a19fc0c080a7015641b2082d3ed212d029e0328143225e023c01e8fcf018e0dcc022867f02f6425c0b084051bbe0f842bb88010916029c894815502ea0d1419282e1099641a2053c2f91c25004e0a1912f225a40bc1b98405007200f47e780c700ca425c0478041020e157c0829145052e44cc8369129264e438c02280a707c21d34009817f11de4472053c0930412050c05340bf807a3f3c0638143225e0dcc20280410e7a1d046ef854d07c2041c2af8105228a0a5c899906d2252024c10480a786521f9a01cd02f225a050c897803d1f9e010475f8039049602fc05381fc817f092c11b8ebf205e050c897912d080a0f2c89a803d1f9e031c84b8143225e023c0208dcf1ba60ff41fd815f1eca02fc6af8db102aa41b489483530d09092e817912d212e0906227823a846f00f47e7902f018e050c897912d080a425c020912b0fde08dc11dd2072265029e3a087450a9a1a6c0538e2e847315c4240415f8b9617140af42359306134a0a1c143212d055e2ca82a28287055c0a1420789164afa0abc03d1f9e08d4044803d1f9e0104103902f018e453c8998157104a08e4373912d0bda113c6af80bf27063afa11bc55f089e1af43a28266840f0364a15415fa26e0904891403d807a03d20a1c3f51ec901de29b8142807b00f403b912d27ea373c6e9859f0bee1814054411d901e00fc18d4077a12e00f403b913100824a1c75f83c902e6056c0b089a5089a320c8994077a26201048958d2b240608eca14913320da40bc22388b5088900f621280411ba64dc421c8ebf225600f484b80d1225a1fbc1b787390d3600dc03b8f65018609c489140d188364872020d09727063afc08e93831d7e425c0b9815d205e04647e7815f02f2214c11b8f651b9e374c09683a905c624e489180d10b06010410390e31b464472068d09702e6057c8948dcf02f2374c9c18ebf02ba40bc08c8fcf07520b8c891823f01ea10e489592072266053411b8f65017e017c04486a10d3a4e3c3c080d1081e44d42e29136846f425c0b992f31d7e017c1fe912b212e374c0a6815b02c2057c0ae906d226644a4817808b02323f3c138912307ea030c11f912f06e2101c650824a823b44c408e811f28523f3a11ac14120d9059e3229178822705ac26c40c18c5e191a021c979133a03a4595400f93d203a44b3400d8bf62c0c00685230a420ff404083f1001e264c9868082801b198c32d86590cba080c0068d2f02ce06a410d851f0446384c87f840306ee0f6491993270de64cfc36386a90d8a1aac372840d0086044c06041678cba19640068d2f0cca17ec293928707fa08dc1f88fde801b17ec332800d0f2608d2006c66504c2147c32d820327d20a0c1fa93272406003c36386a90d821b74370800d10c60dc412592ef0d721d442c2816685074c9c06642618b9608ca12fd0a30e02495c9bf835f130e1542127c7310da60d3c4cc814a849b183c4a14217865e02f20edc1e90465072e07485071c19069e30886530b16178c589418381da08720accc4901de2cba09dc46d24f1049665f8f8c814b0a5c08080a50c8a0ef404c813f219d02961de8099027e434a04cd0510c8a413a001c09900062502042c01b0e6d002e244800a809b03d46cd84af1fd1012e26d8a8e80233f9c0918d2703ea0a14092914906560c1c08486590056012c1ec85951b1202144d58825026602940b188cd009a00449bc87bb0e061b2c0d386c30d15013607a8163035e42540268fc3095e169c34340a59a4e07d47f383070656012c2ca8085050a04944d581331b12452401581af0212196486a80a5009a203c88d40a59b7a33d2042c82506cd01361708577052e0134031c24d081e387c33985b8809b19646e18cf480970c1c69381f7050a03243d9832b009617d44c580608097165c1838d2703ea3f9c19588250b920d9a015d14909e200ac2cb85c51a7100ae32c8307191d00464608b6b15723232000c01d005e00ac018865d0cb2196c0008081009a021435c80630276003c36e8fdf0676384c713808f0d8a0d1436089070896060c0c9928904060044130820900962dbc370931726ee101c953401184061b0437285cd014a147c37786c7054a004209dc6b900c6199432d85fb0be6196432e801d005e00c41ec923306f61bcc36383c307ea1a5435585cb0b8a022436286eb0dca15849bd86a70a7e085c0ac836724061b82042c65b2832073c6bb885103961b0429586a7001e1b1405d825f011a0f649bd86e50de6019426b81590dc1013600e808101061974508801d010200c41418563054e1ae432d85fb0be6196432e82c9278201347ef80850d4e1b0491986f3049e0b942ae853504ee04ec0ed8ac885930a0c2b1801d0102199432d86590cba00bc01580310b9a43fc36089fd147e290c51c81db063e) (ReplayFast.packedGroup 6 0x24e2a79205070a149a030c6230c5232ca02dc4f30a4d016681f9100809b02d42e140498252097a01bc6230cad00be5398a5b07562902002c1050966196c01781af055a185445d86b1127200dc5548015118e0afc25380430a7a04cc17a82f10bee147c0029287009217246be8681009a116c32388f2809b120c02640538fa228f2026c64705ae0782024c5f700922cd45a5404995f2120447982d7009900de01781050cb612cc0d788bb006e010c28f861512720164a0f82350942016a01bc4b70966196c0178105035e22ec30a89390d624a2404b87a1070e01242b9803709b214e402940498092016e93984988093062c07b4043a5a6100a017c0430d6212cc0218615127201240178093026a20642b982d70f7900de16e8a0b14ee27744fa86530b4600da017c4b30086185449c804905ba381c32d8105057e027c16b8a7300b602a430085f509e6018440a854f002600bc28c8a77148227744fa885f0ca6168c55a40a99c0e12cc30a893905ba027c5398cf90a4e0e2c5058a77148227d4527865309da09f41768a5a80b7010c02484b30c2a24e415f809f05ae02a49f6805a8153381c259861512720b7404f8a7308320e6c67c938305421b9c48d8061039e02aa04fc5730e2a14a430083f10541016e25982bf0086185449c804905ae016c74d80430966185449c804905ae236c70384b30b76153c30a893905ba29cc082865b0c0217d40308815002600bc2e588f309023de44ee406197fe027a02dc10526963a6a024c0490966010c30a893900b642242938529130a340c030405b850a12cc32d804311760fc41cb839f00b63c0415082f7026a2c6c019405b8966196c02188bb07e20e5c1cf805b0bee1b8c26c405b955237f425584a700660bdc71c40498966010c32d8e07020a375405480cb012604cc09a8049094e04ac30088e30a4e02f41fe92870386016a024c4b3009208d2065c4b3095621540b68335076502a66ea86151b3e00543d0838710aa0cd4087409593c227240cf8a0480af23045374053930a2152021c0530086032c09c805680a7010c065865b00ae12cc00a83e70f42014c0b68855070e02ec18285f91c4a041449c8e6902c205ac17083f505aa050c85790a1202e429c7a5829f0479015e02180a90966015c05d8133012a17f425540a9896603e202bc043020a12cc05e8057020e0c1c0ba83070cd2170432d8f9f05ea0bc405481c90c66098c2e58af08153046c448862f0151046e16e82d721aa4232083c0430cb612cc0828bbd0cda1f4c083832d05ae0b7486a8db680af196c2598f9f00ae17c417a866c80af12cc08280430cb602f40a08f9f02aa051c2e285cb0aea184c5de82f104c6015c0e788150036106496882c50805015e2598f9f0cb62ef417885c5020a010c0658175026a0b840af82cb0c8a4e0c02b811b1a3205dc0bdc1e312d905de8488fa5211642542c293e082bf0ad426c8297217242f485a90af2142161403141478086055425980bd02823e7c0a389850b6e070c35b4155950a23220a3c4b3020a050416e8147195e0cca0a3c14705aa440a0a3ccaf21a905062fb8590820f19b42f882fc819712cc1f580cb07ca166c09981bc81f3005c4028176812b04cc839831080a719a42f8922680870254179866900860fac07c801500a6041c1f5838707e212cc32d843b12a645642b8863f05b1041e04a830705e619a402183eb01f200541c38053020a0f9c32d8141017605840fd8dc70036196c2a283a30102051c2ba87d5020d051e31f8641134e42da0a0c04307d604e626c8014820f0b7416b90d50f6e290204ac65b0966010c1f5810501f219b42f8894f03e600547b68095017903e6251801480a7041402183eb07ce00541c380f703e6065c00d8735012a075432d83f507e202f42fe81a51eda1e9c3348dc7020e18bc3198b5305ba16a4456805312a603944fa81a714ed014e016801b01f2014a083c0f703e6065c08a85cd1eda0c1c13c40f783f62bcc6a04043820a12cc32d81070cda24e417982ef05ee12ac15085f70832107c021840327da09541d1801b0272171412d81fb0686014e479848101ed010e2598105020e196c33682f709560a8420f921d0842106417782f312724d2c62392d10036014c9f681390b8a096c55981fb02d60d0c24083d3023628dc4ce804308ba269209cc2a10c0212cc25590131bce0a22083c5ef0966129c18884d8820b041c2598309064e1364082410f8586042a083c105061212cc32d84a30cda0c242f88f6d1c6226bc913410589662aa42ee80150966196c1849001094d031e3e686d1029502c609484df028e12ec25f834b069e0c4c10980b0809f013c4c440c38c021474220403b8186358401d8ab0817f24f40878fd7078a471c33991ca8157429477740a78c5e15c465740658bea32ba023c315067901160068556808301e4480403d91be3a5a01cc409038d00de13e8611041a2f3c37b83f9149d007653986a5003900be470880c803b30fc8c54013a12e004c00e823a8027004c90e8383077a00bc89593831d7e00f41e883cf226a44c47308238803b004c90e801d007a3f3c9c18ebf0082373c6e980391aae00dc0618f6522460ffc1144039946e050c8978407005e44ac1b880410d221ccc1ef84c7134900be9fa8013a12e484c8969097205e090401c8143225e)) (q (ReplayFast.packedGroup 6 0x27840bb895d02020eac23683bd209e4f2c7fe412d825a09044a48177004a11f47f49371077a2022096c64d0ae6074c51d8949240a0704125812d0b620daa125ca55035e0eac4c0817b21f5074e0e9864b0c3249dc1258a0104c22832125c64d24ee074c0e084e90a060e2c1208563012a14543c2878f23d21c2c29689f9060e092c1b18a01141a0c3c3a5424b8b9619320e9c27d038213a41c582410c9a158c14887070f16145448f864b0bea17cc32685c50496219c0e9424b861609520e0c64d0ae6092c12089490c9a49dc1318203035e07045df8cc700ae09f42d28db9162507062b181c114d1098e3258619129229d44ec8a5704c3130c0968177061e19c212ac3fb1779092e12a894916ce092c5a0864b0be617dc8a084b516662d745f384650c1a2a2c12fc5a5084509564a48b4c849725245a6927712922d9c580895d09863682120c64b01ca17dc66d800f801e03bc075c0eb12b908f6235921c82fb0b7c0be8024847718342e7423980f2182c11d88ab04721eea11dcabf00f22b843cd90828473130c25e92950dd2327211bc841004900f601e901083070e340c142298cc22654385914a842703b4126420d88ca108a0c9c63b03250826274831c83fb191c497864c83f7058c31c41f3800a12d420d8035073625f20d3c3f11a7105fe075800e804b00944b980f912da257401f81630046256c0bf89610cba0c2446689670afe242a0bfc02512e605fc4b180f912da00fc0b1887112e900960bf896312ba03e44b689750ca200944ad88d712ce07f44b4402582fe25d432889630c26257407c896d034e16844b8802512ce15642ea88f9010e1cac4af896103670a2c1a541a78ca205fc4b1895d01f225b43068aab0ff60c3c18a895f12c238d436b8123096a176c4b3417f92ea19440f9897312ba03e44b6860d034e256c0bd85a50cc21c2c0bf906712bd05fe4ae810902fd069e32881f312e603e44b6860d06161bfc4b581b312e2168427587ad03f6257c0848961034e25a20fdc95d01f225b430684530fbe258420a865d119a259a0d9c1f312e61bfc4b5830b01f21fb424f89670ab2105425e81fb12be0ae40d9896083f72574084885712c107ce4ae80f912da00fc0b189750ca24de434383890f7616844ad85d512e20c2c224896682ff13444b040f992d225d410481f302ee130c106862f12de07ec07c857312e209d42ef817e841b07cc0fd8d22841305dc232896883e7204c0f98723033a25cc0f9895d041a1eec93d8208841b498c31e862102c6257a104c29501ca0e6c0cd41f392ba25cc7e9896681f315cc0fd864712ea17d42c485210fba0e2c3ab825712ce104c7f9402583e60414012854f0a92399a012c97502ee25a407c896d004a04144b783ab096a130c8ce84d308320fac11a41f381f225b40bb810512de159c4b483ab068625d41de81db8986473207cc573014b13c43f84025896a04143df8969014a05dc4b783ab0cb2185c28181db0e0e1c043c580250b4a256c5f380f8804b159c274850312ba18a425a861718da21140bd838b0dae00944b085ff12d5076e4ae8295278605ec36b896081f3258c0bc89750986434426980050411029625a817727061efc07281f3014a0d140bc80f8814b02944b1895d12de25b416983ab0ace076c36c8be712b605ec2d2890d20cd029623680a483e715cc4a340a581d227944f789f105a6159c1d580a513c103e607c81fd12e903e625a81f301d20d140bb84650f7e27bc4f883ab0ace03e486741f3868a05dc2b982750fe241341cd825d03e507f631284c302ee11940fe820986ea25820fec6510c26137c3bd87790f0647a43988675069e16a413281fd12da15cc2e641fd92461d244ad41fb83f6120a0f9c57303e507ee2b9904d0bbe09d40bb81e3073607ce0bc811b8f22046a0f4c5f50fe1011637c85730089078e2b986f90906011641b8947008a078615693f083b703a44af415b8fee382a0a1c5bd0285033e0ad80ce81c7108407141c98c3e1c3a030c61d00c104ce19c8132838f18544cf41bd8b4214420d3c65508e906961558a7c832f083c10889c4830303a40a2417f8686421a0bbc1770c22279a0bbca37115e13840bb87250ded05de0bb8b0b13fa06040bf8a3b0ae6062e294839b166905fe58589fd02fe288c5218a3706ea284414285a50b42273c2b58a3e82ff279c521817712ca28dc07489bf02fe1dec4fe927b02124f0c50841819486279c0ce8a3712ca03a44df8f870ef505fe115896482ef279c520817708ce28da0bbc17714864de43e1877f056d05de2b1816300f227f401f858d147626d451a839b033a39b4550416d98e23f4c629416b84ee0cac7f38d271e8e07a44124161921e045610d81150b9902ae19d8309048e40c4055406da2aa01b2097c4010fad011679c870d04ee37bc1858615001a18ec46687ab008a0b6c07a8be719c214841ff86010c0617d4119850d04b604bc137415f8cb2155c6704155a2a6051e1cd87a3090e167a0a1c4f70ae226e20a0ccf519ad04e6184827303b504d631d87aa826712d43e7411ba1a6432c1e28ea8821f309c602410789d62652082c5bd118903e63df817921a6191485940cb89de15bc3f8858e818315bc060402590ba10644a9804f004902d6077824c81570b042e640a99d9e148a04fc2851511025e4f985ab16d9) (q (ReplayFast.packedGroup 6 0x1ab4426848109a60e2c8e8842717c5045e2f48077009e1eec93d84ef19f2067419c86150c6606a43d181170cc62b74303411789de33e40d4819d00ee013c3dd927b02c61e8c08b856d0379045e27786150c660e64303860504f613542204077a09a15b402787c3041618d424088f309de18540b185c7234a38f409a8077022e4e0c24e895c8417220c43e889d0af221e20fdc04f0f76058c305879d0d0e1954533404f82c6013a051c6151529005600a80a283a7005470e41cb802a4d1a0d9c015254906367bd8972830f465438b919e830b1d3c4b98163163a46920b3c615186d055e5b68cb3052632620a4c89921b1050e2d284088277159c530412b81823662087c16722f5042678386451e15040623b818281f318e43dd927b10563f4c5f240f79fa6291a075ce5301bf03b439440cf9b22185c02a40cb813a09ac10590f0811f281c53a8a570202061426185e508ad023616f80888117121c8a0408981ea05e40c6407d8aa607c41878f83075901de12b80f4802b005426287bb00ee07ec30f883480ef132400a8177104e1884680406f80d623a2027cb1d0c79005600a80cb1039005624686cd2492005441388211c1a1faa00ac015033a043c31880cb00fa023402785731a421c54294864702f213d429280f7104203e40748fa8809f0054410819f1075005641080cb021e01f4045808901be00540a180eb01d201da00ac0cb035e043c31886130116023c044808d107e013c7ab8f5d1e8a37547aa80151ec614fc6928f5a802b055c2ca82fb0029013e06581af00fa022c04783f520d6013c067806f0fd5037e0878631011615cc32380f908b603a469f40cb8276022c0478089019624d43b484171239032e09d810f0116023c046848d0d9e1b243cb9257128a042449480df18522484065883e821304ec045808f00fa061c24686c924ae251444286d10e5e04ac0a4810911e203bc47c81b3114d061e0a4813b00fa022c047808910e623744a287730da61a2446c8109821e04240df413b8276226c09d818711aa0c2424691250d9a24143ac80ef1aa624720c3c48d0d924dfc80c889b027704ec0a4c3090292022c046848d0d921b4c9bf87831a2a22e44df87f4829301f404588731166406438c86d103021fe209dc10f021225fa087c08b091a1b2492b810f027624b2087c48d0d924dfc087823e82771d4c48c412b811602349bf812b11ba24d468a88be82574dfc92b808b011e02344a2849b0e862352084c13d077103ae408880b011202341b686f1043101f603e80eb0212205a087d0191125042603e80eb125a023c0c3891881d7022c08480eb021e04ac3fe88030ea61dcc38d9019156e1fd2095c10f011e022c09591dd128a2472095c08b0ee61b4c0c0410f8116023c4ae888110ee105c25c8753021e1db4435876505a604ec651883e81d7030422d87c701d6030422d80ef0f8d04264848807110a022c08481d3117d04264428807021208ac453407d829201f42598d5a80fb072c03e834301820fac095848280fb1bfc2b8883f02620fac03e85c520264b4430080190c5901f60478089011a3dac38f85c500fa3d9a0e5c08f0112023410d886f1196037c46186f9113e072c3fa421b84360904047808d0492222c4f94249811602342c0424183c6030210dc21b12a2168c37f886884371bfc060845b0436168c4f990190e262f2c489421b8182116c42590190e262f2c42c41499126255c328808b0112184412088650492198466e86d30dea23fc0a4821b08c1092643289570b4616944a5893b07d6343448c80c911ce0e2c1cd883f057623fa120c241048a23fa120c08b01121a24364937f203208fe00288ce843702240468219073624ea0e9c67b030101d61ed91dd02460f6403a4023807e058c2d2802304920e2c0b181d308f222320e9c1d313da195448089ea83a71064695845b167a18f432987c313e61dfc46840f18662239200bc01701e106de2828369036e0b1a0e0c21b1c2626dc10041bda64e1a520c6c8491f5904fe5188a7b0ca22aaa060c18d004a0304096c46d02ed030609f80c1061604b446693710dbd04b609f9277048204fc060830b004a06340968101049504b6012818d24ee27840748f9501fe3ed40969277027e00944f080e91a32280c0608203068a0d5c1b0909b1fe23f8411f832328aa1bf413440c1827e00940c6927703a6090412a89e101d206f40608a0702ee07046524255a4ee04b40c6813f03a609040128101203e0d74125cd65119909066158cda83a700940c681d3048208ac4e34241a4ee04b40c68025279602143d881d3020240b480f836125463d0c107903c83a704b493b89e101ca04fc04287b1114a025414a87070f16272450285a502ee31b48498a0706ba18bc32385631f961124504417f86ba2ef209fc18d025a0094234817f01ea49dc09f822b13fe390c6258a970ebe27e413d8fb50da60c1c1ab8adb030104fe01289e102023e5409f8fb4837b06bc7ca8fc9020202520c6c9eb004a063452280ed24ee280470587090eba1b4407a827d08e61ffc0c084291f6a294c09184110966481c254418d946e074c52a927714021bb452b862b004a27ac0748e0b0e0e1e2c380827d0c22159c25a8ab7037a285452c818d1142294a0e9c57304ad07062a79205087d04b609689eb025a0704120894924ee) (ReplayFast.packedGroup 6 0x32023c159001b0134023800d0ae6014c2f4856480a715cc0268631001a0a740238e6900a60ab40888d8b05a1014e2b9818b009b15cc02680650a4101362b9839b0285011e2b98047018207f2023c73b0ae6003431d85cd008e190c0298071009a3d242948521055a18042fd80cf0186120a038c00d0ae6171a029c04703c60b52023c5730c9207a4609400d801a011c00585f515f1011e005815f03fa1fc4241400d80a613c4023800c80a7002c3f8400d801641fc0068339037e0e6c0998529096a04d411680d715fd007601d815f05ba27d400e819d011500760af803b05ae0b7400590711c0e148c0e784f30676153c00e4047808e18547bf84d2808f002c33580470a4614a43008040808f002c11385cd008e13bc67d4047801619ac29083f1046a002c8af81ab20e223dc269404187e208d201dc00b02be00ec29185210082011c1d0862f0c664fd416e819d0ab616a450589f514622d8453d40478076002c291804703260c2400580a90a460454266404782be011c005803b01521484291819300a60d041fe813880a702cc14680aa808f002c01d85210cba057c30a8285008e01c483f837d14e2088415e82b30902236c0294071866e0a1404d800b0152148c32e815f0c2a2554038830301c203640698221116e020403c8b1d090e4692038c00b022a148a029c1790309011e142800b00760584291404180160c248388041039e0a143d94041801602a4290830920e201046bb8f9705fa13341bc80ae8083002c29185210cba41c40af861501360a14319807717520e6441480e103ca4c346518088807713bc1848603048e40c400586150dae173416083fb0a51002e0058041061200ec2df885a8083002c00686150b8a050201dc03b0016146c39085c50b31002e2b9815f0076014c020851f035206ac02384b30d2645640ee8937264e2a0c47b807105be03d4005407189660394071892700e203940bc898f0049011e049856d0d5e057c2b9803b033a014c02787bb24f601043dc91e90ed6158c04b80b103f6011c415828f052a03e42f2866f097a447c2bd8494808f013c3dc91e913e62d0c0238589164a19f4588409783520ce40a3404180a6024c006857302be0c241428b1d008237740b384808127014c006857302be024c1848005050a059c479848109a6203c02090da812715b42b98a7302be024c5938b1516da025c41840938ae615b4539856301262f7c6068c11069a2fd2049c56d0ae629cc0af803b0a3e06742b1827f10561c0492b80931836310404f834d185d027e52d87c921b230d48ac8156812715cc01d819d105649ec39587090efe09fc28f81a90356371404f91590126055a04fc093101e137a049c45b09fa23ca029c57302be00ec0ce805305ba27d4045ca0b04fa28c483a8a1e80a70c242b9815f001a185416e805281034c9c0ba818c80a730dc046403b8ae6057c04082dd0076116c452899a8077057c2b68573010200ec0e2830900a61ea411782d70a4e180c2798601001a0b745398615048e15142438958810300ec18480530a4e17d42b687a9045e37e40028985013d014e01d83091bf20e7c1cb828d073615cc0af804105be23cc24490b680830c24906882502ea1f6419b82fe8077020448d838b007601042b9856d02be172c2e280930462121c4798dd500a60b7c4ac4081807615cc0af8487011601ec2938f810c0213cc3358aff0b9608c410080bb124e03ec09b8071003202040be408b8b9600ec5258573008223cc243815f046208049068ddc808315cc391403b8ae615b41fe85270c02097404583fd02d641541ff83f50a4e18040b592f3001a15cc0af86150b9617145c38225090e08d4253803b05be202201dc8f3146e02e43d780411e2645fc88b916d23a615f401d416b801a185403d840107ee19b2026d1550099011e0b189a9097a2c7c0238b0c8163013c3e287310f861dfc3dd875724f61b2c0fd8a67174a05ac5948b17112e11c4058883282d720ac430415f82be071c3d485c502de05ac13b830b0c2a003467a8b8719ae1f5c0e0823282bf05bc0b58f3920e209dc18581bd0b5e057c0e0416f837a07b479c825b04ee0c2c6f786150b5e088c0b7866d07f602f43568ce119e507b6006857303da0eba07bca6501ee27b20f6c615061619b42e281ed07e6335a0f6c1bd04b207b46f7821725bd06b653d847b035907b60e3830b0c2a1f5c29385fb170d071e28f83fd0fad06f61858277046618540068b8682db013c3dd927b02c6299c5fd83b10ba2428c0ce80e50aaa31fa0acc4830181028629780a082870b546094117833e050a05fc2790b9902e66288a3717e62cda001c003138e272411589d281470f240bb4077822e197430a84ef0c660a1430380770bd2026c0ac87a280ef17a458e81170cba18542778633050a181c2088077009e1eec3ab81630c6a2c0c184809b02b223ec2b686ad09020e2c34b84d30172028c21391d110fe02fa0acc1a903d902fe7d18c7a8147134c32e80a3017e299c25c84af200502fe26984c30c3e197430a82850c0e104402787b923d21d9c382901d074a0c3c2d48e3101c2071c3f49327017d02e62698635090228dc3d7816d200602e40ac4117a0c217a470381a909de2c0c08b8077009e1eec93d882b17aa1854319875702c618d414782950bca09ec6f088fb0ada)))) (q (q (ReplayFast.packedGroup 6 0x32620a5c005155d051e0028bea818700145b640a9800a2a92045c005143d01e60028ade80ef001452d4075800a2a3a037c00513b9018e00289f480b700145184055800a293a027c56702ed00ee0028a76806b11940bb402b872e016a005c4190045001601d800500f2015430583bb14f2277c2d186e908a21eec310804f1419001602a89f702ee11ec00284f10aee00d4170800b02960a5c0b1804f005633e43e087c30f8a28cc0ce807714ba1e543bf87311a960d2c53a86af09be178c1d580630a8100ee01d8035000a02a4011807500aa297201dc0350076001202ac88902ed00160378a6f00aa1c743e1877f006a001402ac06f13410016002928b004500d6037803500aa286413f8a6f0c36430c4b6403580aa051c005804f0f7649ec0458a2100aa051c005804f0f7649ec0a7819d052a039414785e5096a0e6c01a80c312a6213c011414f8eea051a045c82b033a022a0a3cb1d00aa051c0a5861b001e38520a5cfd314a1051e02a8fd3142501564fb800b009e1f1439889e31b8a27940a3800b009e1eec0a5839b136a182c0af805513e6112403d82cf1152008c4f583d90391052e03789ee828f278c03789ef13ee27a4238860b0e3a1eec3e2876b0e6206246e2802313ca057c02a89f309e2404c2d483b513d505164a9802282870c24142800503e2123c67241418a9e1b9c064413b894e008a09cc44d004501be037817681031804040413788be05da099c1330c12271209acdc121b104ce546814b0d9a1b44924872f052a065c1a7411da326463c2489076822b00340d7408181022492085c081071d0416040810a81f7020427c40f9810207fa07bc0810c9d03ce04084fe81c7020482c40e181020d4a06ac08101a9036604087d481af020468440d381020652067c081031d02e6040866c816f0204303407586fe495403a40b1855606d2055c08115d901360748b50808f24cc088841d088100fe0bb823d030d007644383bc801700fc31a8177008e11ec0058079003a02ac583804d167902ae03c847b1216325c526879b13a101b6259802280ab1ba44e3404d8c6a0074026400b82ee00fc23d863509e201540af800b00da14841f482d7067602ac902918b03ce467a02ac03f00aa01ec31a819d02ee06b401f80551a1a008c0bb847b1035015601f8a4b007e069c6704047807e011c02a856d016213c467c92890a9e147c31a932702ee0b6c2438808808f00fc05880550ada2d3c2b1839b006a4a8c4698cbd08b6011a02ac081007e41fc05888371bf60ab405280b70c0217ec2fa8055006902de3f8803e816300fc31a801d0016029201fc177017202dc01f847b019e1eec93d893f1b2e02c2065c081127102de01f80b9016e008c4d0803f1036032a05bc03f0172268406787bb24f602dc9e18c59000a2de205bc4190962039405b843c819f1c7434f40cb977603cc4e140b9807e27ba058cb3f1c162e82055c5630b0e06740bb80ab0ad227d45188a7b0d1a287a055c5630b0e06745398163140e2a844f840a9a2aa177204fc6310c8d027623e817681370e340bb409381021b5a011c9ed004a299c328809b0c2202740bb847d004604ec0828a9b14c5008e04d802314ce03a4043809d02ee285c23e8651022e275418480a9033a024c127878d0ebe298c216809e815331340c18a63013f1124523409d801a297a011c0231451026e5328a6702ee11ec1c987c30efe2fc45294097807607ca045ca35114a30cc2aa406f807e174c02740238116025c532804f0f861dfc58e84e300de008c04b8a6514ce1944045804f0f76053c261879d02be168464d406f810201bc011830b0116025c532804f0f7649ec533809d1686382404d8d13096a21fa04ec08b012e299402787c30efe26cc271406f81163f9c195806f0047022c04b8a6502c6008c58e823908fe0092011c09d012e299401189d50116025c532804f0f861dfc533892b19fa326a011ca8700462d5204ec08b0022025c27880f7012e29940bb847b14ce022c0b1809d1686273204ec39b096a025c532847b011601dc02787b90ec21eec93d8a67131a05b425282a917dd026e26190a317dd025e0ac89ed01160b4c0608ca3004a134c53380e9198205dc7f5843708724dc43df91931dd60f148ce408b8116025c01f8a5e8117022c04bc09714c9022e53389ed012e053c0af809b00f24de404587ba8137299c04b84f101ee2adc1cd898d136a1a0c5bb409794a6299c4f6809701d2009204bc0250182116c26186250ca208ac4df8c890ef60c3c365927b028a052c14893c30246085413d8b771c622a72049c60d033a143c1278660811727543748a6281130d1c36a4081a70645340408d951a09020604480810cce17bc3738234811302240bb8d95012d022604086670bde0102040c6670c2a184c30b85ef011205dc0458d950126025c1c583f107fa129c4798e2b1c6634a420583cb06e6020418d880f0046013c2c187bb0d3a1e1c399891f07c1025e0dc83cf0792386a049cd95011605dc33386150c2e17bc9fa921d0702129c8a68e2106360e342c9408b8c26185c6ca88f31c7502263098617229a121468240818c2a184c08e407d850a01f202cc059220901c619c815480db057c036801c80cb027406582051ee1014e0018024809b27cc2d189c6808f1dbc31b40458602228a006c047008a) (ReplayFast.packedGroup 6 0x4ba033c0230356004403a816300f2019c70385e9006a06745e581df0151019e01181ab00ea184403c8011156e052c03381a90192139c1004067804606ac03a81bf09a1018625a800b00ab080411a804b84020122008c10100220784025401180221c8c011404b804600440258554809b082c1aa404b80460044025851f0335012e008894700450126005817680230ccc0088023035600142d2806e8023004401181ab0382001427481bf0a261e3c38581af0aea07041de911500c6082c83181868023008c0d581af037e070400284e9009200442ba833302624454012820b030601e402685a51205012601181ab035200ec0df81c100c20014199816d005e16ac298402380aa01dc209816d0ca2008c47981950a0100561408014805704a40584023809200ac002806304fe008c0a78b6b01360762011c04900c609fc01580050b4200ec02580230382412c06481d507b2080417384bd0e321c6c3b887e518021252025c04900c609fc025810105c200ac002818d062a026c231818f0f31008e311806300960404024802b000a168401d806700461c143ee87e524f61cc49e18dc5031d008e09184b70252008a033c04900c609fc025810105c20ba438d87e50e96019a025c02b000a16940b5809b00f2018c09b81ad0a65012601580050b4a029c046818502ae01240a3402b81ba00ac031804b00cf06140c48155103e289a025c04b028e053c1ba8a24809703bc045402b81ba00ac01d85a30202052c03c816b00c6012c03340dd805600ec2d1808d014f05ac03c8163009307a40314043840213c403680430a4d00ae24088f3014e0124015814101f6037407c85e907d103e603188f3038206d410580f901de00440ad818681f7080469c82010b8a335a06ec23106b2471a024c055014e018c47984f101f6061402480dd04020e2c6d6852681f7018c0ca808b80ce022a07cc65f00f2289c0778132814f4554046806301160154053804900d9029e2788b0321460124380820126fe16740ea81ef0aa2048c053820503f600ca06cc123096e04e206bceb1205204647e04053858e014a066d19d20f212448cc40c58402032205bd181044a460a058c4bd038a09b42eb81c8815f032401d402ba51200aa053c1fd03fe0812003cfed000e3f8c9028fe504464a1c731400784360ef47f24003820e00340018007086210d40204007820e1bb40344003a7ea158c0838069250e000c09c80a7000e12d40bc817f024d029e1f887b48007041c2b180690c5e4a1c09e8002800f041c2b180690c5e4a1c06680a70007001c6be80c1024e3f742188435015e02dc27b8be70196035c07c8002814f4a1c09c83f101f6029c11190cd09224192053ce8309223a8a003c563020e01a4317864715a610d41f88007040a05940bb4007820e158c034862f0c8e4a1c1f893f502f210e4569839d0a56001c1ac80b1027a35f40538395052e036401980c5004a03ec0868ea31d42068c738410d844640aa07dd0d104463a9a053c069014e041a058c10700d2158c31783590c8e4a1c1f893f5194610e4569839d0f6a08a416a80070ac602c406c80fb021a06ea114c10700d24fd40038891017905de0f9813a827f1834114410780d20e6c083838b07e20324002803b0b4218340bb81bf18ea06f409f4177807613ac2d0816d0ca22652083c39b000a05b432880690716040403781bf0b4a0fc40648107007501a6034839b066501a6034809f813e013c52b8025045627c204fc00d14aa009411589ee80d3027c2b1838b001a08fc3188647009e116c52a8a6f004a11bc4f7820b0986138c3bd877d24f61d1c3b2817708b240dc034409f813e08fe0068232813f158c7ee8a57013e10c421a800d145a29a453a89f10ca20dd450d80930f12276211cc00b03e610f2119ca07009e2812118c4bd09720552117c4c3006a137a011c06d0402008a0bbc3d502ed08b61eb8176844f0e9c0bb4225878a05da039c07302ed088e1e5817684430f3c0bb421f878e05da10dc3c302ed08661e88176842f11dc0bb4215878205da106c3cd02ed082e1d58176804712ac0114205895a008a100c3eb004507fe1f6802283fb107c01141fb8842008a0f9c4b1004507c632d802283db006c45840818bf60202081c3510205071624b87730ee21c6c3f185d8834f055c30885e9038e069c65581c483d303bc22e41e78a7e439a0f1ca2714ba0c5c50041b181ea05e40d8415fa1661914867411b823605da097c1bf03c6018a001c1af004a0ff42a38002811b31d40468101835605dc0af80050616009424488f327061b7c05c819501ea018c02a8101071a06740978ff68357091426981ab061623349c186e083cb12f431341e389a2022a0eec20d02ed07263ee8704800b0014536404d800a0132046c0050119071e0028d58827f001409f41c5800a13ea025c005009500be002802e8383001453941bf800a43520dec00511f906e6002821e836b00144cb41ad800a2b3a0d5c005101d06a600288ac834f00143934197800a090a0cac0051091064e00286a4831f00142f3418d800a35520c5c00517d106260028c78830f00145d54185800a2fd20c1c00516a105f60028bd082eb0014593416f800a2c520b6c00514f505ae0028ad682cf001455e4163800a2bd20b0c0051889055e0028c1082ab0014659414f800a)) (q (ReplayFast.packedGroup 6 0x1ee0008e6880f300046c5407780021c4203ac001061901c6323800480df1904002406d8c620012032c0011455018e0008a2480c3000419f405b800205c202ac001145d014e32580048087142c021405180020b52026c001144d012e000834913c9011e0008178807f27ac52a819f13a500e6002845b0236158c322815f00a20894858400d800a00344fb8a6f004a00e45288473007d00e652e812d096a03a401c8709052a4f0c4608093144100fe0758a5080731b443bf818109be3c2406c4037a50e4dc40a24035948a00d401b8001144a1bec4ff4037806a2e9c52289b104562d1a01ac00500022914512803501ea05e42418fb51b4e003425781b10c4a07741ba84c30b42169c411807d27c1008e0958004804300140068a488027050c7e68090800300140ac800100260ff40114013806e001400088ed017602cc0608013250e191432182d3086a10c40018695156e2ef41f8803901c60d6c11a80210092277c41689c880730ab40678aba806f001400982d301824e3400092870c8a10d421c80030d2a2ef41ae8236802700041fe8013004700140608001086a1f6c185800d04ee1ddc06581ec8027004c00bcca30009004e002800101824a1c0418003086a10c422d800d035e004c31f85cb1ab6005c1b4830f01e601940114017800a030400084351ab64a1c21c843110a603840b9810501c605740294013800a03040d7800108723f740038eed220605ec08c8ae5217500069c18005002e05141ac80c1000219140418013001a12d45f38173035e05740254013800a0304000864506d600e4002801301820004322836b002e05141ac800d0b96245c6ed80471ef605ec01b91008027001406080010c8a15c41de85cb06d207440094039822a001200bc005018200e49038853000215c421b8017010a191422d81cd0106171455b8be70b96209495181f90f6204e403281b713be27240f289ca8073001400085710322153c042803f039e004e00280c10c8a004c2b8845b0b9617141b4830f004a00e485e853f02bd00fe00280c10002191400b85cb01e2245c05e4001a70600140608fdd000217d431786430e1a00fc33581f3086e14841b28359035e012e01280d71eee12f402b403f809600fa000c0050c9200041ae866b047a046a000c0051fba233432c81f1027a00041ac82070f69012e002800d013e08ca00ec01d0239010e284821c8077035465c403994ae11a40474037897a26ea017c06d040900ae2b880048047274c69e89de803b1f8411280cc80231bb40024009801a0016004800500e2008a004c0050022002401181750c22059c513904d005605840e084c706b2082c01b801d00750026004802b800a008c1cd804303e607c4008809701550026004800500460044826835904620ef40dc88748013001401180090056168c01d904d06b208c4017801d800a008c00880a5003a0b7c8ce402b804601e431284c7000a41340e0822f006a1df43b2804c8013002400280230736195404b823100f6067403187a50c2203943ce84430ef6116c26f40098012055c0aa80c30462105c30885e0801300440028009030a05bc3128417098e18444bb89310d1e16a41ec819319ae069a004c655062a00240c186111555002618a8914800b00ac00482310caa00e4002804b00aa058c01a822f1dba1b6a02ac063001208c432a8039000a18342d287ad2492248c3b1819f022e04fc147820d206d012e30680790b4a49a2015c08d0056012c02a8155062a061202ac08d001208c401c841700aa055c01a813480ab189401a8b49045d012e00482310072004451381610f9205f420b862502921152015c011011a00240158a2702c224540be402b811a018c004823100aa012c015818480ab055c09486b28097189405440098096008c0048c75001612d402a81a88097008c0048c7500c6002c25a800500c205540b1805b006a1e2428b818b0efa137402540618046002463a8063001612d4002860d0ca207743c480788013018c0048155006a065c002860d00c22a6c01d406180c2008a004c011032e008c25a8039000a183403781c702fa061401a822f105e189437b8c890ef61df43c185a1063249ec3a387650e6200ec073845908aa40dc1a7820101921294148828f06660e2c0748009045901be0088023000a01bc18a8a2700ea018401d40758c1a16840ee406f8022065c002860d004601bc3128a2700c2029a037c60d004601d409190c70e361f9433087050b4212dc025803a80b7058c002819f018500e640980390ca219540c580c5037100e6037805b000a018c08b80790416070403b81a9037e00e203bc07901920f64575820080df016c10f80050c1a01bc0b6825f00ed016e04680af00b60614105808b0381016e057816d011a065c002860d004602c402d888f0ee619842d0803b019201841ec8129128902c6008808d032e008c002860d038232ac1058a27111e1f9433087050b4212dc01d84bd0095016e008805a815f004404681bc811702340ab81850c4a022c26380a98e0a1f8c3bf822e8117055c01181850c4a00440be8197000a183403a808b0096029e0eb803a8117055c0c28625000a183425b8d890d1e168405740758046002c25a860d0272081425b82010d1e168401d40679dd24644112919a8023004401181ab00ce413455b80050b4a) (q (ReplayFast.packedGroup 6 0x3c012800d009603b4000862309d2013c04d82171f3a1d6c3aa878b0f2a47a428a85410a8606841138799002a19da007c9eb000627a4396800d001227bc04d8124801701940438a18800b00d4001c047000a000c9c180d10071000e02380050016006c001835921be12f4006400b806e002c0f98005008e003c02082350dce00e2007c0490dce00dc0028047001e10e401c400f80920fc40a24005808e12d4002800f001608e421d89110082262409c400f86b2003425e90da800b027401240018002003c00e801b0045000601285a90a56007c0098001015a00240d7812d007e001408f822101463f1c885908f002e0172002c00f0026007c0008009025a00fc2d4852b015a06bc9c1801b00ae009c0168eb3159a19cc9038eba8003004c00f800f003614ac2d4800100124e0c0bd81af1d7200140569112800b006c29585a90a7e082c11290e7221e375439f83fd21e63d7c4bd40018b52003c00f93830026006c2b1852b000a02b400c802f0002011429f830f00523b1a00cc073000a004c00481af001e007c9c18659003a006c2b1804b0b5616cc2da862300a201340138019006614fc11290332286046401e803b1fa900ce0d79113228e00cc03e8fd1257a0d2c0e9869880a3017c00f85a9002600240d7800f0036012c2d985b50a560c3c33980512226471c03e831903964e7c7e891471baa166c6c4885480a30c3c00d852b0b5214fc105802922a2481c84e40298052375401881510b362154335860100fe001c4e94005800a004c00481af003e003c00d852b139604c44f18a19033e444c1058a14800b004c00481af001e007c00d85ab0b6616d429582e10262001418a807d00a2444a002c52b02624e0c00d8563000a01160008ef70a7e009c76340058a5604c400481af2706006c2b1805f00e60134013801900f200140f39112800b16a4022825900ee00140cc814d129a0fd42608f52808b014c29f804507de4592029d12707de4482026c01b0a5646cc88485cb0a7e45d489e83ef1baa458201dc0170075004e2d4800f003e009400985b50b6616ac0258053009a211c4f54053a7060094101801b0a56082c09683bd005e017c039805500a6451a02ac01b0ac6009c39f91b3008a0c840d9405385c2080c00d856307c645940f585cb008a06cc0a6832100c246ca009c52b0b6a16cc00780250026082c00d9383077a00bc02f8073040604b400d85630b9601140d980ff099e00cc08991c68027007c0048013142900be105812d1e0d007e00f85ab13e6003c2b18651001200bc535401f804a003c2d589f30036016402a801f00a5016600785ab0036015400f883c80af3aac29f8eb480a723ac50e402f8412276a00fc00914d627cc0128093096a293404d82170116084a007c053001e01b4038845b003e0c3c351401f8b5216ac029800f00ae007c4f980250a5619e40178847143900be004806d050a0b440178309020500be32e807b0215007e4f980090476007c01385cd0a5637540048a6b09d20224128802f143a243c052402f84ca188c2958651062a09fc9ff86a70e5632dc0174057801e14ac2d485cd00ae009c6ea802d0102166202bc0850b5214ac05685cd001e4e0c03680711ee619cc0508bb3090623d4001811a80a716ac029805500120194042804f009a082c0ed40538b5614ac2d480ad00a90146105804c80970a5c007400584b20232000c0050001011604f8000806702640004031834a0002017c0f7000100b615a8000804f0abc000401f8556000200ec06f0001006e9fb800080330ac4000401780024dc421984b507e2481c035802f0f6a152c05c400f80a20002003c007001e03d40238009002e34d41a781330e56248c4f74017840606bc02b8d351f4a084410780c6800f009402380f5001e018c23984831f69000600b800700da000424193830106006c00e8431003202cc05d8105072a0e740198a830599006600c801d0002120c9c180830a0610d401280b90a8e016c7bd83f1000e02442e2806d0222042c013859b017a07ac0fa8074803b4e0c00083bd008e00e200dc0070122171400083bd2706020c241806d003600b4018828702d2034c6ea81c3085e10c4005887b01720d6400f808f003a001c17884e4803f35f400ec20700390066004800d0002120c003806d00320d646f381f1001604149398a92803329a400c84c314a900661de919d04162952003c053242635747db800927962e3ca1c801901b63f3400385c5001a01640338e3125a2007a003c0532872005c5c793cb1efa0ef40038025001a0114074804a808b005c004918b008a01a43e54067812e42ba029d383002e0004029804700ce064421c854f0071019e0238f7b0049014e2418000808b02dc7704001a706019c00883bd012a014c2fb83fb07e208d409d800109723bac051919c8003004403383bd012a0fec02985f707e208d409d806d14ae0034000804480cf004402985f7270600341de806707f60fc411a91a3097a04ea04ac0951dca08848c64095842a028c7714029805a00a400d83bf03ee166202bc60f0069007e02b807d003e025201dc05d0a3200ea000c00103c5029e00081b0814b000405f40058212001204fc10f0009026604c8004812f00043f940919ed20012047c153000902360008c868117000441c40858686001203ec0010855) (ReplayFast.packedGroup 3 0x12000c07a8005006a003c0008007014e011c00d80ef1f72396c2f5821927063972003c45b042e00444e040058006001401a809b000e116c00d80470006000401a800f04a603d412680431f71001e0018001006a094c07a80470e5a3ed2002c003006a004422d802b008e003c04d800501de010c05a4005801e03bc00180f51f71000600380050a56003c009800d001201940008a0500da009410b80ed00160c24142803101be1afc395812101fa0d2a000c00900ca000417587dd24f6435a003c003000a002400389d68027000c0108005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36466 : (runProg 6 (evenMask 217) (s36466,get4 s36466 0) p36466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h20 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s36466 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4014 u76 76) u107 107),Z7160,(R u1 Z5 1)⟩,⟨Z1075,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1075,Z1075⟩,⟨(R u102 Z1968 102),Z5572,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2961 121),Z6528,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4279 u90 90) u107 107),Z7367,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u57 Z1245 57),(R (R Z5196 u90 90) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z5764,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3320,Z6761,Z3320,Z3320⟩⟩,⟨⟨Z503,Z4584,(R Z7528 u28 28),Z503⟩,⟨Z1497,(R Z5322 u90 90),Z1497,Z1497⟩,⟨Z2556,Z6004,Z2556,Z2556⟩,⟨Z3563,Z6859,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z7733 u28 28),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),(R Z5430 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2731,Z6272,Z2731,Z2731⟩,⟨Z3763,Z7026,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7199 u16 16),(R u65 Z25 65)⟩,⟨Z1107,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1107,Z1107⟩,⟨(R u121 Z2128 121),Z5612,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6614,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4316,(R (R Z7424 u16 16) u28 28),(R u102 Z292 102)⟩,⟨Z1359,Z5217,Z1359,Z1359⟩,⟨Z2334,(R (R Z5795 u107 107) u127 127),Z2334,Z2334⟩,⟨Z3375,(R Z6786 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4627,Z7574,(R (R Z569 u16 16) u28 28)⟩,⟨Z1569,(R Z5346 u90 90),Z1569,Z1569⟩,⟨(R Z2607 u118 118),(R Z6064 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3610,Z6888,Z3610,Z3610⟩⟩,⟨⟨Z884,(R (R Z4843 u76 76) u100 100),(R Z7753 u28 28),Z884⟩,⟨Z1758,Z5467,Z1758,Z1758⟩,⟨(R u62 Z2777 62),(R Z6324 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3817,Z7062,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4172 u20 20) u84 84),(R Z7253 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z5648,Z2187,Z2187⟩,⟨Z3106,Z6708,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z337 7),Z4392,(R Z7455 u16 16),(R u7 Z337 7)⟩,⟨Z1384,(R Z5248 u100 100),Z1384,Z1384⟩,⟨(R u48 Z2406 48),Z5833,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3443,Z6809,Z3443,Z3443⟩⟩,⟨⟨(R u14 Z657 14),Z4696,Z7606,(R u14 Z657 14)⟩,⟨(R Z1604 u127 127),(R Z5377 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2634,Z6134,Z2634,Z2634⟩,⟨Z3647,Z6911,Z3647,Z3647⟩⟩,⟨⟨Z943,(R Z4889 u76 76),Z7813,Z943⟩,⟨Z1820,(R Z5505 u127 127),Z1820,Z1820⟩,⟨(R u120 Z2858 120),Z6380,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3862,(R Z7085 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4238,(R (R Z7297 u16 16) u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5167 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R Z5683 u100 100),Z2245,Z2245⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6737,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4474 u100 100),(R Z7488 u16 16),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5284 u107 107) u127 127),Z1447,Z1447⟩,⟨(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64),Z5956,(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64)⟩,⟨Z3505,(R Z6839 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4754 u20 20) u76 76) u84 84),Z7656,(R u71 Z740 71)⟩,⟨Z1649,(R Z5406 u90 90),Z1649,Z1649⟩,⟨Z2665,Z6208,Z2665,Z2665⟩,⟨Z3716,Z6957,Z3716,Z3716⟩⟩,⟨⟨Z1044,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1044,Z1044⟩,⟨(R Z1894 u38 38),(R (R Z5531 u100 100) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2945 57),Z6448,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3884,Z7124,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4020 u76 76),Z7179,(R u1 Z13 1)⟩,⟨Z1080,(R (R Z5098 u20 20) u84 84),Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z5579,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2965,(R Z6548 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4290 u90 90),Z7387,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5202 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5775,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3326,Z6768,Z3326,Z3326⟩⟩,⟨⟨Z518,(R Z4591 u107 107),Z7535,Z518⟩,⟨(R u126 Z1535 126),(R (R Z5328 u90 90) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2572,Z6020,Z2572,Z2572⟩,⟨Z3569,Z6866,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4795 u76 76) u90 90),(R Z7738 u28 28),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,Z6292,Z2740,Z2740⟩,⟨Z3778,Z7041,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4132 u20 20) u84 84),(R Z7205 u28 28),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z5119 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2159 u46 46),(R Z5619 u107 107),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4340,(R Z7437 u16 16),(R u7 Z305 7)⟩,⟨(R Z1364 u28 28),(R Z5223 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,(R (R Z5806 u107 107) u127 127),Z2344,Z2344⟩,⟨Z3384,(R Z6791 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z609 14),Z4635,(R Z7588 u28 28),(R u14 Z609 14)⟩,⟨Z1579,(R (R Z5351 u90 90) u127 127),Z1579,Z1579⟩,⟨(R Z2612 u118 118),Z6086,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3614,Z6892,Z3614,Z3614⟩⟩,⟨⟨Z897,(R Z4862 u76 76),(R Z7768 u28 28),Z897⟩,⟨Z1771,(R Z5477 u107 107),Z1771,Z1771⟩,⟨Z2825,(R Z6334 u16 16),Z2825,Z2825⟩,⟨Z3825,(R Z7070 u16 16),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7262,(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R Z5151 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z5664 u100 100),Z2198,Z2198⟩,⟨(R Z3119 u128 128),Z6715,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4406,(R Z7464 u16 16),(R u1 Z392 1)⟩,⟨Z1389,(R Z5253 u100 100),Z1389,Z1389⟩,⟨Z2415,Z5858,Z2415,Z2415⟩,⟨Z3451,Z6815,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4708 u127 127),Z7615,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5382 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6158,Z2645,Z2645⟩,⟨Z3661,(R Z6934 u16 16),Z3661,Z3661⟩⟩,⟨⟨Z961,(R (R Z5058 u20 20) u84 84),Z7828,Z961⟩,⟨Z1827,(R Z5512 u107 107),Z1827,Z1827⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6404,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3868,Z7091,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4251 u127 127),(R Z7303 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5178 u20 20) u84 84),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u48 Z2249 48),(R Z5696 u100 100),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u126 Z3206 126),Z6744,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4510 u100 100) u127 127),(R Z7502 u28 28),(R u14 Z452 14)⟩,⟨(R Z1470 u30 30),(R Z5291 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z6844 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z7675,(R u71 Z748 71)⟩,⟨(R Z1657 u128 128),(R Z5413 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2674,Z6228,Z2674,Z2674⟩,⟨Z3733,(R Z6972 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z1051,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1051,Z1051⟩,⟨(R u102 Z1903 102),Z5547,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2949 121),Z6464,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7133 u28 28),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4035 u76 76),(R Z7189 u16 16),(R u1 Z17 1)⟩,⟨Z1089,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1089,Z1089⟩,⟨Z2083,(R Z5586 u127 127),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6576,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u90 90),(R Z7405 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5207 u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,Z5781,Z2310,Z2310⟩,⟨Z3351,Z6773,Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4606 u107 107),Z7546,(R (R Z541 u76 76) u107 107)⟩,⟨Z1554,(R Z5335 u90 90),Z1554,Z1554⟩,⟨Z2581,Z6032,Z2581,Z2581⟩,⟨Z3589,Z6873,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R Z4816 u76 76),(R Z7744 u28 28),(R u65 Z849 65)⟩,⟨(R Z1735 u38 38),(R Z5444 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2745,(R Z6304 u16 16),Z2745,Z2745⟩,⟨Z3784,Z7046,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7221,(R u65 Z33 65)⟩,⟨(R Z1125 u118 118),(R (R Z5125 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2164,(R (R Z5624 u107 107) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z6652,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R (R Z7445 u16 16) u28 28),(R u7 Z317 7)⟩,⟨Z1373,(R Z5234 u127 127),Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R (R Z5813 u107 107) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z6796 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z638,(R Z4645 u127 127),(R Z7593 u28 28),Z638⟩,⟨Z1584,(R (R Z5357 u90 90) u100 100),Z1584,Z1584⟩,⟨Z2620,Z6104,Z2620,Z2620⟩,⟨Z3619,Z6897,Z3619,Z3619⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4867 u76 76) u127 127),Z7776,(R Z913 u84 84)⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨Z2840,Z6352,Z2840,Z2840⟩,⟨Z3837,(R Z7075 u16 16),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4197,Z7276,(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2208,(R Z5670 u100 100),Z2208,Z2208⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6720,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R Z7471 u16 16),(R u65 Z415 65)⟩,⟨Z1393,Z5271,Z1393,Z1393⟩,⟨Z2427,(R Z5871 u127 127),Z2427,Z2427⟩,⟨Z3456,Z6820,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R Z4719 u127 127),Z7627,(R u7 Z719 7)⟩,⟨Z1634,(R (R Z5388 u90 90) u107 107),Z1634,Z1634⟩,⟨Z2651,(R Z6174 u16 16),Z2651,Z2651⟩,⟨Z3668,(R Z6940 u16 16),Z3668,Z3668⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5063 u20 20) u84 84),Z7849,(R Z968 u84 84)⟩,⟨Z1834,Z5519,Z1834,Z1834⟩,⟨(R u57 Z2936 57),(R Z6411 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3876,Z7099,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z152,(R Z4260 u90 90),(R Z7333 u28 28),Z152⟩,⟨Z1210,(R (R Z5183 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u48 Z2254 48),(R (R Z5707 u100 100) u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3230,(R Z6749 u16 16),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4559,(R Z7512 u28 28),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1476,Z5308,Z1476,Z1476⟩,⟨(R u121 Z2538 121),Z5980,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,Z6848,Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z4764 u20 20) u76 76) u84 84),(R Z7693 u28 28),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨(R u1 Z1666 1),(R Z5419 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2697 120),Z6244,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3739,(R Z6982 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z1058,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5553 u107 107),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2953 121),Z6484,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7141,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4046 u76 76) u127 127),(R Z7194 u16 16),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R (R Z5109 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),(R Z5592 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6600,Z3018,Z3018⟩⟩,⟨⟨Z247,(R (R Z4310 u90 90) u127 127),(R Z7416 u16 16),Z247⟩,⟨Z1352,Z5212,Z1352,Z1352⟩,⟨(R Z2319 u46 46),(R Z5788 u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3357,(R Z6782 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z548,(R Z4615 u107 107),Z7563,Z548⟩,⟨Z1563,(R (R Z5340 u90 90) u100 100),Z1563,Z1563⟩,⟨Z2589,Z6048,Z2589,Z2589⟩,⟨Z3595,Z6884,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4829 u76 76) u107 107),(R Z7748 u28 28),(R u65 Z856 65)⟩,⟨Z1746,(R Z5450 u100 100),Z1746,Z1746⟩,⟨(R Z2767 u118 118),(R Z6316 u16 16),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3803,Z7051,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4160 u20 20) u84 84),Z7232,(R u1 Z37 1)⟩,⟨Z1129,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1129,Z1129⟩,⟨Z2177,Z5639,Z2177,Z2177⟩,⟨(R (R Z3093 u28 28) u64 64),Z6672,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4387 u107 107),(R (R Z7450 u16 16) u28 28),(R u71 Z328 71)⟩,⟨Z1377,Z5241,Z1377,Z1377⟩,⟨(R u48 Z2402 48),Z5826,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,Z6802,Z3427,Z3427⟩⟩,⟨⟨(R Z647 u78 78),Z4680,Z7598,(R Z647 u78 78)⟩,⟨Z1600,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1600,Z1600⟩,⟨Z2629,Z6114,Z2629,Z2629⟩,⟨Z3641,(R Z6902 u16 16),Z3641,Z3641⟩⟩,⟨⟨Z917,(R (R Z4874 u76 76) u107 107),Z7791,Z917⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5497,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2849 u56 56),(R Z6363 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3858,(R Z7080 u16 16),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4219 u107 107),Z7287,(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2214,(R (R Z5676 u100 100) u107 107),Z2214,Z2214⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6731,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4431,(R Z7478 u16 16),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5276 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z5918,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3498,(R Z6829 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z4732 u127 127),Z7637,(R u7 Z725 7)⟩,⟨Z1640,(R Z5395 u90 90),Z1640,Z1640⟩,⟨Z2661,Z6192,Z2661,Z2661⟩,⟨Z3710,(R Z6949 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z1028,(R (R Z5068 u20 20) u84 84),Z1028,Z1028⟩,⟨Z1871,(R Z5524 u100 100),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6424,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,Z7107,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4268 u90 90) u100 100),(R Z7355 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5189 u20 20) u84 84) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2258,(R Z5759 u107 107),Z2258,Z2258⟩,⟨(R Z3234 u64 64),Z6756,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4574,(R Z7523 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1487,(R Z5314 u90 90),Z1487,Z1487⟩,⟨(R u121 Z2547 121),(R Z5992 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z6853,Z3546,Z3546⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z4774 u76 76),Z7714,(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u65 Z1689 65),Z5425,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2720,Z6260,Z2720,Z2720⟩,⟨Z3758,(R Z6997 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z1070,(R (R Z5088 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u102 Z1959 102),Z5560,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2957 121),Z6500,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3999 u76 76),Z7151,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4015 u76 76) u107 107),Z7167,(R u1 Z6 1)⟩,⟨Z1076,(R (R Z5094 u20 20) u84 84),Z1076,Z1076⟩,⟨(R (R u102 Z1975 102) u118 118),Z5575,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2962 121),Z6532,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4280 u90 90) u107 107),Z7371,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u57 Z1248 57),(R Z5198 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z5766,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3321,(R Z6764 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z514,(R Z4586 u127 127),(R Z7529 u28 28),Z514⟩,⟨Z1498,(R Z5323 u90 90),Z1498,Z1498⟩,⟨Z2560,Z6008,Z2560,Z2560⟩,⟨Z3564,Z6861,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7734 u28 28),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5431 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2732,Z6281,Z2732,Z2732⟩,⟨Z3764,Z7037,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7200 u16 16),(R u65 Z26 65)⟩,⟨Z1108,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1108,Z1108⟩,⟨(R Z2131 u107 107),Z5613,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),Z6620,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4332,(R Z7427 u16 16),(R (R Z294 u72 72) u78 78)⟩,⟨Z1360,Z5218,Z1360,Z1360⟩,⟨Z2336,(R Z5802 u107 107),Z2336,Z2336⟩,⟨Z3378,(R Z6787 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z599,Z4628,(R Z7578 u28 28),Z599⟩,⟨Z1574,(R Z5347 u90 90),Z1574,Z1574⟩,⟨(R Z2608 u118 118),Z6068,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3611,Z6889,Z3611,Z3611⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4847 u76 76) u100 100),(R Z7763 u28 28),(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),Z5469,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2781 62),(R Z6326 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3818,Z7065,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4176 u20 20) u84 84),(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z5649 u127 127),Z2188,Z2188⟩,⟨Z3107,Z6712,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),Z4399,(R Z7457 u16 16),(R u7 Z340 7)⟩,⟨Z1385,(R (R Z5249 u100 100) u107 107),Z1385,Z1385⟩,⟨(R u48 Z2407 48),(R Z5834 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3445,Z6811,Z3445,Z3445⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4704,Z7608,(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1605 u127 127),(R Z5378 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2635,Z6138,Z2635,Z2635⟩,⟨Z3649,Z6913,Z3649,Z3649⟩⟩,⟨⟨Z954,(R (R Z4893 u76 76) u127 127),Z7814,Z954⟩,⟨Z1821,(R Z5508 u127 127),Z1821,Z1821⟩,⟨(R (R Z2877 u103 103) u127 127),Z6390,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3863,Z7086,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4240,(R Z7298 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1177,(R (R Z5168 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2246,(R Z5685 u100 100),Z2246,Z2246⟩,⟨(R u126 Z3198 126),(R Z6738 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,(R (R Z4478 u100 100) u107 107),(R Z7491 u28 28),Z436⟩,⟨Z1459,Z5286,Z1459,Z1459⟩,⟨(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64),Z5958,(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64)⟩,⟨Z3506,(R Z6840 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4755 u20 20) u76 76) u84 84),Z7667,(R u71 Z742 71)⟩,⟨(R Z1654 u128 128),(R (R Z5407 u90 90) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2666,Z6212,Z2666,Z2666⟩,⟨Z3718,Z6958,Z3718,Z3718⟩⟩,⟨⟨Z1046,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1046,Z1046⟩,⟨(R Z1895 u38 38),(R Z5542 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2946 57),Z6452,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3885,(R Z7129 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4027 u76 76),Z7182,(R u1 Z14 1)⟩,⟨Z1082,(R (R Z5100 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5580 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4291 u90 90),(R Z7399 u16 16),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5203 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨Z3328,(R Z6769 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z519,(R Z4592 u107 107),Z7539,Z519⟩,⟨(R u126 Z1541 126),(R Z5330 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2573,Z6024,Z2573,Z2573⟩,⟨Z3570,Z6867,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4797 u76 76) u90 90),(R Z7739 u28 28),(R u65 Z843 65)⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨Z2741,(R Z6296 u16 16),Z2741,Z2741⟩,⟨Z3780,(R Z7043 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4134 u20 20) u84 84),Z7209,(R u65 Z30 65)⟩,⟨Z1116,(R (R Z5121 u20 20) u84 84),Z1116,Z1116⟩,⟨(R Z2161 u46 46),(R Z5620 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3033 57),Z6638,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4348,(R Z7438 u16 16),(R u7 Z314 7)⟩,⟨Z1369,Z5227,Z1369,Z1369⟩,⟨Z2345,(R Z5809 u107 107),Z2345,Z2345⟩,⟨Z3385,Z6793,Z3385,Z3385⟩⟩,⟨⟨Z615,Z4636,(R Z7589 u28 28),Z615⟩,⟨Z1580,(R (R Z5353 u90 90) u100 100),Z1580,Z1580⟩,⟨Z2613,Z6092,Z2613,Z2613⟩,⟨Z3615,Z6893,Z3615,Z3615⟩⟩,⟨⟨Z909,(R Z4863 u76 76),Z7769,Z909⟩,⟨Z1773,(R Z5479 u107 107),Z1773,Z1773⟩,⟨Z2836,(R Z6340 u16 16),Z2836,Z2836⟩,⟨Z3830,(R Z7071 u16 16),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4191 u90 90),Z7266,(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,(R Z5666 u100 100),Z2202,Z2202⟩,⟨(R Z3120 u128 128),(R Z6716 u16 16),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4407,(R Z7466 u16 16),(R u1 Z398 1)⟩,⟨Z1390,(R Z5256 u100 100),Z1390,Z1390⟩,⟨Z2417,(R Z5859 u127 127),Z2417,Z2417⟩,⟨Z3452,Z6817,Z3452,Z3452⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z4715,Z7620,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5384 u90 90) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6162,Z2646,Z2646⟩,⟨Z3663,(R (R Z6936 u16 16) u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5059 u20 20) u84 84),Z7829,(R Z964 u84 84)⟩,⟨Z1828,Z5513,Z1828,Z1828⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6408,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3873,Z7095,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4255 u90 90),Z7314,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5179 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2250,(R (R Z5697 u100 100) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3209 126),Z6746,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4512 u100 100) u127 127),Z7506,(R u14 Z453 14)⟩,⟨(R Z1471 u30 30),Z5298,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),(R Z5972 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,(R Z6845 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4760 u20 20) u76 76) u84 84),Z7676,(R u71 Z749 71)⟩,⟨(R Z1658 u128 128),(R (R Z5414 u90 90) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2680,Z6232,Z2680,Z2680⟩,⟨Z3735,Z6976,Z3735,Z3735⟩⟩,⟨⟨Z1053,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1053,Z1053⟩,⟨(R u102 Z1905 102),Z5549,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2950 121),Z6468,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7134 u28 28),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4036 u76 76),(R Z7190 u16 16),(R u1 Z18 1)⟩,⟨Z1092,(R (R Z5105 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u57 Z2086 57),(R Z5588 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6580,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u90 90),(R Z7407 u16 16),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1312 u28 28),Z5208,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2313,(R Z5782 u127 127),Z2313,Z2313⟩,⟨Z3352,Z6776,Z3352,Z3352⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4607 u107 107),Z7548,(R (R Z543 u76 76) u107 107)⟩,⟨Z1555,(R Z5336 u90 90),Z1555,Z1555⟩,⟨Z2582,Z6036,Z2582,Z2582⟩,⟨Z3591,Z6878,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R Z4820 u76 76),(R Z7745 u28 28),(R u65 Z851 65)⟩,⟨(R Z1738 u38 38),(R (R Z5445 u100 100) u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2758,(R Z6308 u16 16),Z2758,Z2758⟩,⟨Z3787,Z7047,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7223,(R u65 Z34 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2171,Z5628,Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6658,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4371,(R (R Z7446 u16 16) u28 28),(R u71 Z324 71)⟩,⟨Z1374,(R Z5235 u100 100),Z1374,Z1374⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z5816 u107 107) u127 127),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3422,Z6797,Z3422,Z3422⟩⟩,⟨⟨Z641,(R Z4646 u127 127),(R Z7594 u28 28),Z641⟩,⟨Z1585,(R (R Z5358 u90 90) u100 100),Z1585,Z1585⟩,⟨Z2622,(R Z6110 u16 16),Z2622,Z2622⟩,⟨Z3620,Z6898,Z3620,Z3620⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4868 u76 76) u107 107),Z7778,(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,(R Z5487 u127 127),Z1788,Z1788⟩,⟨Z2842,Z6356,Z2842,Z2842⟩,⟨Z3839,(R Z7076 u16 16),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4200,Z7280,(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R (R Z5671 u100 100) u127 127),Z2209,Z2209⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4418 u127 127),(R Z7472 u16 16),(R u65 Z418 65)⟩,⟨Z1427,Z5272,Z1427,Z1427⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z5890,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3458,Z6822,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R Z4720 u127 127),Z7630,(R u7 Z720 7)⟩,⟨Z1635,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1635,Z1635⟩,⟨Z2656,(R Z6176 u16 16),Z2656,Z2656⟩,⟨Z3670,(R Z6942 u16 16),Z3670,Z3670⟩⟩,⟨⟨Z969,(R (R (R Z5064 u20 20) u84 84) u107 107),Z7850,Z969⟩,⟨Z1838,(R Z5520 u127 127),Z1838,Z1838⟩,⟨(R u57 Z2938 57),(R Z6412 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,Z7101,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z159,(R Z4263 u90 90),Z7337,Z159⟩,⟨(R u120 Z1212 120),(R (R Z5185 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2255 48),(R Z5753 u107 107),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3231,Z6752,Z3231,Z3231⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4566,Z7518,(R (R Z488 u76 76) u78 78)⟩,⟨Z1478,(R Z5309 u127 127),Z1478,Z1478⟩,⟨(R u121 Z2541 121),Z5984,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6849,Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R Z4766 u20 20) u76 76) u84 84),Z7699,(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u1 Z1672 1),Z5421,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2703 120),Z6248,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3741,Z6986,Z3741,Z3741⟩⟩,⟨⟨Z1060,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1060,Z1060⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5555 u107 107),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u121 Z2954 121),Z6488,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3992 u76 76),Z7145,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4121 u20 20) u84 84),(R Z7195 u16 16),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z5110 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z5596 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6602,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4311 u90 90) u127 127),(R Z7417 u16 16),(R u14 Z261 14)⟩,⟨Z1353,(R Z5213 u107 107),Z1353,Z1353⟩,⟨(R Z2320 u46 46),(R Z5790 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3359,(R (R Z6783 u16 16) u28 28),Z3359,Z3359⟩⟩,⟨⟨Z550,(R Z4616 u107 107),Z7565,Z550⟩,⟨Z1564,(R Z5342 u90 90),Z1564,Z1564⟩,⟨Z2590,Z6052,Z2590,Z2590⟩,⟨Z3596,Z6885,Z3596,Z3596⟩⟩,⟨⟨Z859,(R Z4836 u76 76),(R Z7750 u28 28),Z859⟩,⟨(R u102 Z1755 102),(R Z5452 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2769 u118 118),(R Z6318 u16 16),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3805,(R Z7053 u16 16),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4167 u20 20) u84 84),Z7242,(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z5642 u127 127),Z2183,Z2183⟩,⟨(R (R Z3094 u28 28) u64 64),Z6690,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4388 u107 107),(R (R Z7451 u16 16) u28 28),(R u71 Z330 71)⟩,⟨Z1378,Z5243,Z1378,Z1378⟩,⟨(R u48 Z2403 48),(R Z5827 u127 127),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,Z6803,Z3428,Z3428⟩⟩,⟨⟨(R Z649 u78 78),Z4687,Z7599,(R Z649 u78 78)⟩,⟨(R Z1601 u127 127),(R (R Z5373 u90 90) u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2630,Z6115,Z2630,Z2630⟩,⟨Z3642,Z6903,Z3642,Z3642⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z4875 u76 76) u107 107) u127 127),Z7799,(R Z938 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5498 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2850 u56 56),(R Z6364 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3859,(R Z7081 u16 16),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z87,(R Z4220 u107 107),Z7288,Z87⟩,⟨(R u71 Z1171 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R (R Z5678 u100 100) u107 107),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6732,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4436 u107 107),(R Z7483 u16 16),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5279 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z5930,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3500,Z6830,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4751 u20 20) u76 76) u84 84),Z7641,(R u71 Z733 71)⟩,⟨Z1643,(R (R Z5396 u90 90) u127 127),Z1643,Z1643⟩,⟨Z2662,(R Z6196 u28 28),Z2662,Z2662⟩,⟨Z3712,Z6952,Z3712,Z3712⟩⟩,⟨⟨Z1032,(R (R Z5069 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1885,(R Z5526 u100 100),Z1885,Z1885⟩,⟨(R u57 Z2942 57),Z6428,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3881,Z7110,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4274 u90 90),(R Z7356 u28 28),(R Z165 u20 20)⟩,⟨Z1235,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1235,Z1235⟩,⟨(R u48 Z2259 48),(R (R Z5760 u107 107) u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3317,Z6757,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4576,(R Z7524 u28 28),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1490,(R (R Z5315 u90 90) u100 100),Z1490,Z1490⟩,⟨(R u121 Z2548 121),Z5996,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z6855,Z3547,Z3547⟩⟩,⟨⟨Z811,(R (R Z4775 u76 76) u107 107),Z7716,Z811⟩,⟨(R u65 Z1692 65),Z5426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,Z6264,Z2722,Z2722⟩,⟨Z3759,Z7003,Z3759,Z3759⟩⟩,⟨⟨Z1072,(R (R Z5089 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5561,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u121 Z2958 121),Z6508,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4004 u76 76) u100 100),Z7152,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4016 u76 76) u107 107),Z7168,(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5096 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5576 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6536 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4283 u90 90),Z7385,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u121 Z1274 121),(R (R Z5199 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5767 u127 127),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3322,Z6766,Z3322,Z3322⟩⟩,⟨⟨Z515,(R Z4587 u127 127),(R Z7530 u28 28),Z515⟩,⟨Z1499,(R (R Z5326 u90 90) u127 127),Z1499,Z1499⟩,⟨Z2566,Z6014,Z2566,Z2566⟩,⟨Z3566,Z6863,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4793 u76 76) u90 90),(R Z7735 u28 28),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z5434 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6284,Z2735,Z2735⟩,⟨Z3775,(R Z7038 u16 16),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u20 20) u84 84),Z7203,(R u65 Z27 65)⟩,⟨Z1110,(R (R Z5117 u20 20) u84 84),Z1110,Z1110⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z6624,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4336 u107 107),(R Z7428 u16 16),(R u7 Z302 7)⟩,⟨Z1361,Z5220,Z1361,Z1361⟩,⟨Z2339,(R Z5803 u107 107),Z2339,Z2339⟩,⟨Z3380,(R Z6789 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u14 Z602 14),Z4630,Z7582,(R u14 Z602 14)⟩,⟨Z1577,(R Z5348 u90 90),Z1577,Z1577⟩,⟨Z2610,Z6076,Z2610,Z2610⟩,⟨Z3612,Z6890,Z3612,Z3612⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4848 u76 76) u100 100) u127 127),(R Z7764 u28 28),(R Z887 u20 20)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z6328 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3823,(R Z7068 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4182 u20 20) u84 84),(R Z7255 u28 28),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,(R Z5652 u127 127),Z2194,Z2194⟩,⟨Z3117,Z6713,Z3117,Z3117⟩⟩,⟨⟨Z387,Z4402,(R Z7461 u16 16),Z387⟩,⟨Z1386,(R Z5250 u100 100),Z1386,Z1386⟩,⟨Z2412,(R Z5837 u127 127),Z2412,Z2412⟩,⟨Z3446,Z6812,Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4706 u127 127),Z7612,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1606,(R Z5380 u90 90),Z1606,Z1606⟩,⟨Z2642,Z6142,Z2642,Z2642⟩,⟨Z3651,Z6918,Z3651,Z3651⟩⟩,⟨⟨Z956,(R (R Z4900 u76 76) u127 127),Z7822,Z956⟩,⟨Z1822,(R Z5509 u100 100),Z1822,Z1822⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6392,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3864,Z7087,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R Z7300 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R (R Z5170 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u48 Z2247 48),(R (R Z5686 u100 100) u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 Z3199 126),Z6741,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z440,(R Z4494 u100 100),Z7495,Z440⟩,⟨Z1461,Z5287,Z1461,Z1461⟩,⟨(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64),Z5960,(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64)⟩,⟨Z3517,(R Z6841 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z7669,(R u71 Z745 71)⟩,⟨(R Z1655 u128 128),(R Z5408 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2668,Z6220,Z2668,Z2668⟩,⟨Z3719,(R Z6961 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z1047,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1047,Z1047⟩,⟨Z1897,Z5543,Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z6456 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3886,(R Z7130 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4028 u76 76),Z7185,(R u1 Z15 1)⟩,⟨Z1086,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1086,Z1086⟩,⟨(R u7 Z1996 7),Z5582,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4296 u90 90),(R (R Z7401 u16 16) u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5204 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,(R Z5778 u127 127),Z2306,Z2306⟩,⟨Z3333,Z6770,Z3333,Z3333⟩⟩,⟨⟨Z531,(R Z4598 u107 107),Z7540,Z531⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5332 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2576,Z6028,Z2576,Z2576⟩,⟨Z3572,Z6868,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7741 u28 28),(R u65 Z845 65)⟩,⟨Z1726,Z5441,Z1726,Z1726⟩,⟨Z2743,(R Z6298 u16 16),Z2743,Z2743⟩,⟨Z3782,Z7044,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u20 20) u84 84),Z7211,(R u65 Z31 65)⟩,⟨Z1119,(R (R Z5122 u20 20) u84 84),Z1119,Z1119⟩,⟨(R Z2162 u46 46),(R Z5621 u107 107),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3034 57),Z6644,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4352,(R Z7440 u16 16),(R u7 Z315 7)⟩,⟨Z1370,Z5231,Z1370,Z1370⟩,⟨Z2346,(R (R Z5810 u107 107) u127 127),Z2346,Z2346⟩,⟨Z3386,Z6794,Z3386,Z3386⟩⟩,⟨⟨Z625,Z4643,(R Z7590 u28 28),Z625⟩,⟨Z1581,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1581,Z1581⟩,⟨Z2617,Z6100,Z2617,Z2617⟩,⟨Z3616,Z6894,Z3616,Z3616⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4864 u76 76),Z7770,(R (R Z911 u84 84) u90 90)⟩,⟨Z1777,(R (R Z5480 u107 107) u127 127),Z1777,Z1777⟩,⟨Z2838,(R Z6344 u16 16),Z2838,Z2838⟩,⟨Z3833,(R (R Z7072 u16 16) u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4192 u90 90),Z7272,(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R Z5153 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z5667 u100 100),Z2204,Z2204⟩,⟨(R Z3123 u128 128),Z6717,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4408,(R Z7468 u16 16),(R u1 Z404 1)⟩,⟨Z1391,(R (R Z5257 u100 100) u127 127),Z1391,Z1391⟩,⟨Z2418,(R Z5862 u127 127),Z2418,Z2418⟩,⟨Z3454,Z6818,Z3454,Z3454⟩⟩,⟨⟨Z705,Z4716,Z7621,Z705⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5385 u90 90) u107 107),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2647,Z6168,Z2647,Z2647⟩,⟨Z3665,(R Z6937 u16 16),Z3665,Z3665⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5060 u20 20) u84 84),Z7830,(R Z966 u84 84)⟩,⟨Z1832,Z5516,Z1832,Z1832⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6409 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3874,Z7096,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4256 u90 90),(R Z7322 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5181 u20 20) u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2251,(R (R Z5701 u100 100) u127 127),Z2251,Z2251⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6747,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z456,(R Z4554 u107 107),Z7508,Z456⟩,⟨(R Z1472 u30 30),Z5301,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),Z5976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R Z6846 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4762 u20 20) u76 76) u84 84),Z7682,(R u71 Z751 71)⟩,⟨Z1659,(R (R Z5417 u90 90) u127 127),Z1659,Z1659⟩,⟨(R u120 Z2693 120),(R Z6236 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3737,Z6978,Z3737,Z3737⟩⟩,⟨⟨Z1054,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1054,Z1054⟩,⟨Z1914,(R Z5550 u127 127),Z1914,Z1914⟩,⟨(R u121 Z2951 121),Z6470,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7135 u28 28),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),(R Z7191 u16 16),(R u65 Z19 65)⟩,⟨Z1095,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1095,Z1095⟩,⟨(R u57 Z2089 57),(R (R Z5589 u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),(R Z7410 u16 16),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5209,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),Z5784,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3353,(R Z6779 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4608 u107 107),Z7550,(R (R Z544 u76 76) u107 107)⟩,⟨Z1557,(R Z5338 u90 90),Z1557,Z1557⟩,⟨Z2584,Z6040,Z2584,Z2584⟩,⟨Z3593,Z6879,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z853 65),(R Z4822 u76 76),(R Z7746 u28 28),(R u65 Z853 65)⟩,⟨(R u102 Z1743 102),(R Z5446 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2761,(R (R Z6312 u16 16) u28 28),Z2761,Z2761⟩,⟨Z3789,Z7049,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4155 u20 20) u84 84) u107 107),Z7227,Z35⟩,⟨(R Z1127 u118 118),(R (R (R Z5128 u20 20) u84 84) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2173,Z5630,Z2173,Z2173⟩,⟨Z3071,Z6664,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4372,(R (R Z7447 u16 16) u28 28),(R u71 Z325 71)⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5823,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3424,Z6799,Z3424,Z3424⟩⟩,⟨⟨Z644,(R Z4647 u127 127),(R Z7595 u28 28),Z644⟩,⟨Z1590,(R (R Z5359 u90 90) u100 100),Z1590,Z1590⟩,⟨Z2623,(R Z6111 u16 16),Z2623,Z2623⟩,⟨Z3632,Z6899,Z3632,Z3632⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4870 u76 76) u107 107),Z7780,(R Z915 u90 90)⟩,⟨Z1790,Z5494,Z1790,Z1790⟩,⟨Z2843,Z6360,Z2843,Z2843⟩,⟨Z3840,(R Z7078 u16 16),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,Z7281,(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R (R Z5672 u100 100) u107 107),Z2210,Z2210⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6722,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4419 u127 127),(R Z7476 u16 16),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5273,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z5894 u16 16),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3489,Z6823,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4730 u127 127),Z7631,(R u7 Z722 7)⟩,⟨Z1637,(R Z5391 u90 90),Z1637,Z1637⟩,⟨Z2658,Z6184,Z2658,Z2658⟩,⟨Z3707,Z6946,Z3707,Z3707⟩⟩,⟨⟨Z1023,(R (R Z5065 u20 20) u84 84),Z7852,Z1023⟩,⟨(R Z1840 u40 40),(R Z5522 u100 100),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u57 Z2939 57),Z6416,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,Z7103,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4266 u90 90) u100 100),Z7347,(R Z162 u20 20)⟩,⟨(R u120 Z1217 120),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2256,(R Z5755 u107 107),Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R Z6754 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4568,Z7520,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1479,(R Z5312 u127 127),Z1479,Z1479⟩,⟨(R u121 Z2542 121),Z5988,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z6850,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),Z7701,(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨(R u1 Z1677 1),(R Z5422 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6252,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3754,Z6990,Z3754,Z3754⟩⟩,⟨⟨Z1064,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5557 u107 107),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3995 u76 76),Z7146,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4123 u20 20) u84 84),(R Z7196 u16 16),(R u65 Z23 65)⟩,⟨Z1104,(R (R Z5111 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u121 Z2119 121),(R (R Z5597 u100 100) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6604,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4312 u90 90) u127 127),(R Z7419 u16 16),(R u14 Z264 14)⟩,⟨Z1355,Z5214,Z1355,Z1355⟩,⟨Z2321,(R Z5792 u107 107),Z2321,Z2321⟩,⟨Z3372,(R Z6784 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z555,(R (R Z4619 u107 107) u127 127),(R Z7568 u28 28),Z555⟩,⟨Z1565,(R (R Z5343 u90 90) u107 107),Z1565,Z1565⟩,⟨Z2596,Z6056,Z2596,Z2596⟩,⟨Z3608,(R Z6886 u16 16),Z3608,Z3608⟩⟩,⟨⟨Z864,(R (R Z4839 u76 76) u100 100),(R Z7751 u28 28),Z864⟩,⟨(R u102 Z1756 102),(R (R Z5453 u100 100) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2770 u118 118),(R Z6320 u16 16),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3806,Z7055,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4168 u20 20) u84 84),Z7244,(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z5645,Z2185,Z2185⟩,⟨(R (R Z3097 u28 28) u64 64),Z6696,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4390,(R (R Z7452 u16 16) u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1379,Z5245,Z1379,Z1379⟩,⟨(R u48 Z2404 48),Z5828,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,Z6806,Z3430,Z3430⟩⟩,⟨⟨(R Z650 u78 78),(R Z4690 u127 127),Z7601,(R Z650 u78 78)⟩,⟨(R Z1602 u127 127),(R Z5374 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2631,Z6118,Z2631,Z2631⟩,⟨Z3644,Z6905,Z3644,Z3644⟩⟩,⟨⟨(R Z940 u20 20),(R Z4877 u76 76),Z7801,(R Z940 u20 20)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5499,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2852 120),Z6366,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3860,Z7083,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,Z4224,(R Z7294 u16 16),Z88⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2243 48),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6733 u16 16),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4439,(R Z7484 u16 16),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5281 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),Z5942,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,⟨Z3501,Z6833,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z7646 u28 28),(R u71 Z736 71)⟩,⟨Z1644,(R Z5403 u90 90),Z1644,Z1644⟩,⟨Z2663,Z6200,Z2663,Z2663⟩,⟨Z3713,Z6953,Z3713,Z3713⟩⟩,⟨⟨Z1038,(R (R Z5071 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1888,(R Z5528 u100 100),Z1888,Z1888⟩,⟨(R u57 Z2943 57),Z6440,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3882,Z7112,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4276 u90 90),(R Z7359 u28 28),(R Z166 u20 20)⟩,⟨(R u57 Z1239 57),(R Z5193 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2260 48),Z5762,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3318,Z6758,Z3318,Z3318⟩⟩,⟨⟨Z493,Z4582,(R Z7525 u28 28),Z493⟩,⟨Z1495,(R Z5317 u90 90),Z1495,Z1495⟩,⟨(R u121 Z2550 121),Z6000,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,Z6856,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4784 u76 76) u90 90),Z7720,(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5427,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2723,Z6268,Z2723,Z2723⟩,⟨Z3760,Z7010,Z3760,Z3760⟩⟩,⟨⟨Z1073,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1073,Z1073⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5562,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2959 121),Z6512,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4011 u76 76),Z7154,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4019 u76 76),(R Z7178 u28 28),(R u1 Z10 1)⟩,⟨Z1079,(R (R Z5097 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5577,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),(R Z6544 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z194,(R Z4284 u90 90),Z7386,Z194⟩,⟨(R u121 Z1276 121),(R Z5200 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z5774,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3325,Z6767,Z3325,Z3325⟩⟩,⟨⟨Z517,(R Z4590 u107 107),Z7533,Z517⟩,⟨(R u126 Z1530 126),(R Z5327 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2567,Z6016,Z2567,Z2567⟩,⟨Z3568,Z6865,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4794 u76 76) u90 90),(R Z7737 u28 28),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),Z5435,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,Z6288,Z2738,Z2738⟩,⟨Z3776,Z7040,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4131 u20 20) u84 84),Z7204,(R u65 Z28 65)⟩,⟨Z1113,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1113,Z1113⟩,⟨(R Z2157 u46 46),(R Z5616 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3031 57),Z6628,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4339,(R (R Z7434 u16 16) u28 28),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),(R Z5221 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2342,(R Z5805 u107 107),Z2342,Z2342⟩,⟨Z3382,(R Z6790 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z605 14),Z4632,Z7584,(R u14 Z605 14)⟩,⟨Z1578,(R Z5350 u90 90),Z1578,Z1578⟩,⟨(R Z2611 u118 118),Z6080,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3613,(R Z6891 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4859 u76 76) u107 107),(R Z7765 u28 28),(R Z888 u20 20)⟩,⟨Z1768,(R Z5472 u127 127),Z1768,Z1768⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6333 u16 16),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3824,(R Z7069 u16 16),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4184 u20 20) u84 84),Z7259,(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R Z5149 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R (R Z5663 u100 100) u107 107),Z2196,Z2196⟩,⟨(R Z3118 u128 128),Z6714,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4404,(R Z7462 u16 16),(R u1 Z389 1)⟩,⟨Z1388,(R Z5252 u100 100),Z1388,Z1388⟩,⟨Z2413,(R Z5856 u127 127),Z2413,Z2413⟩,⟨Z3447,Z6814,Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z4707 u127 127),Z7614,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5381 u90 90) u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2643,Z6144,Z2643,Z2643⟩,⟨Z3654,Z6926,Z3654,Z3654⟩⟩,⟨⟨Z958,(R (R (R Z5057 u20 20) u84 84) u90 90),Z7827,Z958⟩,⟨Z1826,Z5511,Z1826,Z1826⟩,⟨(R u120 Z2911 120),Z6400,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3866,Z7088,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R Z7301 u16 16),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u48 Z2248 48),(R Z5693 u100 100),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 Z3205 126),Z6742,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4507 u100 100),Z7497,(R u14 Z446 14)⟩,⟨(R Z1469 u30 30),Z5288,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3519,(R Z6842 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4758 u20 20) u76 76) u84 84),Z7674,(R u71 Z746 71)⟩,⟨(R Z1656 u128 128),(R (R Z5411 u90 90) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2669,Z6224,Z2669,Z2669⟩,⟨Z3722,Z6965,Z3722,Z3722⟩⟩,⟨⟨Z1049,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z1049,Z1049⟩,⟨(R u102 Z1902 102),Z5545,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2948 57),Z6460,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3942,(R Z7131 u28 28),Z3942,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u76 76),(R Z7188 u16 16),(R u1 Z16 1)⟩,⟨Z1088,(R (R Z5102 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z5583 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6572,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4298 u90 90),(R Z7404 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2308,Z5779,Z2308,Z2308⟩,⟨Z3341,Z6772,Z3341,Z3341⟩⟩,⟨⟨(R Z540 u76 76),(R Z4600 u107 107),Z7542,(R Z540 u76 76)⟩,⟨Z1553,(R Z5334 u90 90),Z1553,Z1553⟩,⟨Z2579,Z6030,Z2579,Z2579⟩,⟨Z3575,Z6871,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4814 u76 76) u100 100),(R Z7742 u28 28),(R u65 Z847 65)⟩,⟨(R Z1734 u38 38),(R Z5442 u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2744,(R Z6300 u16 16),Z2744,Z2744⟩,⟨Z3783,Z7045,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4140 u20 20) u84 84),(R Z7217 u28 28),(R u65 Z32 65)⟩,⟨(R Z1124 u118 118),(R (R Z5123 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2163,(R Z5623 u107 107),Z2163,Z2163⟩,⟨(R u121 Z3046 121),Z6648,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4356,(R (R Z7444 u16 16) u28 28),(R u7 Z316 7)⟩,⟨Z1372,Z5233,Z1372,Z1372⟩,⟨Z2347,(R Z5812 u107 107),Z2347,Z2347⟩,⟨Z3388,Z6795,Z3388,Z3388⟩⟩,⟨⟨Z637,Z4644,(R Z7591 u28 28),Z637⟩,⟨Z1582,(R (R Z5355 u90 90) u100 100),Z1582,Z1582⟩,⟨Z2619,Z6102,Z2619,Z2619⟩,⟨Z3618,Z6895,Z3618,Z3618⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4866 u76 76),Z7772,(R (R Z912 u84 84) u90 90)⟩,⟨Z1779,Z5483,Z1779,Z1779⟩,⟨Z2839,(R Z6348 u16 16),Z2839,Z2839⟩,⟨Z3835,(R Z7073 u16 16),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4196,Z7274,(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R (R Z5155 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z5668 u100 100),Z2207,Z2207⟩,⟨Z3124,Z6719,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z405 1),Z4415,(R Z7470 u16 16),(R u1 Z405 1)⟩,⟨Z1392,(R Z5268 u107 107),Z1392,Z1392⟩,⟨Z2420,(R Z5868 u127 127),Z2420,Z2420⟩,⟨Z3455,(R Z6819 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),(R Z4718 u127 127),Z7622,(R u7 Z716 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5386 u90 90) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6172,Z2649,Z2649⟩,⟨Z3666,(R Z6939 u16 16),Z3666,Z3666⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5061 u20 20) u84 84) u100 100),Z7831,(R Z967 u84 84)⟩,⟨Z1833,Z5517,Z1833,Z1833⟩,⟨(R u57 Z2935 57),(R Z6410 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3875,(R Z7097 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4259 u90 90),Z7326,Z141⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u48 Z2253 48),(R (R Z5704 u100 100) u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3229,Z6748,Z3229,Z3229⟩⟩,⟨⟨(R u14 Z459 14),(R Z4556 u107 107),Z7510,(R u14 Z459 14)⟩,⟨Z1475,(R Z5302 u127 127),Z1475,Z1475⟩,⟨(R u121 Z2535 121),Z5977,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,(R Z6847 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z754,(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z7691 u28 28),Z754⟩,⟨(R u1 Z1663 1),Z5418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,Z6240,Z2694,Z2694⟩,⟨Z3738,Z6980,Z3738,Z3738⟩⟩,⟨⟨Z1056,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1056,Z1056⟩,⟨(R Z1923 u103 103),(R Z5551 u107 107),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2952 121),Z6472,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3984 u76 76),Z7139,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4043 u76 76),(R (R Z7192 u16 16) u28 28),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),(R (R Z5107 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5590 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6596,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4309 u90 90) u127 127),(R (R Z7413 u16 16) u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z5210 u100 100),Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R Z5785 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3355,(R Z6780 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R Z545 u107 107),(R Z4614 u107 107),Z7561,(R Z545 u107 107)⟩,⟨Z1560,(R (R Z5339 u90 90) u127 127),Z1560,Z1560⟩,⟨Z2585,(R Z6044 u16 16),Z2585,Z2585⟩,⟨Z3594,Z6880,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4826 u76 76) u100 100),(R Z7747 u28 28),(R u65 Z854 65)⟩,⟨(R u102 Z1744 102),(R Z5448 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2766 u118 118),(R Z6314 u16 16),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3801,Z7050,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7228 u28 28),(R u1 Z36 1)⟩,⟨(R Z1128 u118 118),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2175,(R Z5631 u127 127),Z2175,Z2175⟩,⟨(R Z3092 u64 64),Z6668,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4384,(R (R Z7449 u16 16) u28 28),(R u71 Z327 71)⟩,⟨Z1376,(R Z5238 u107 107),Z1376,Z1376⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨Z3425,Z6800,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u78 78),(R Z4648 u127 127),(R Z7596 u28 28),(R Z646 u78 78)⟩,⟨Z1591,(R (R Z5361 u90 90) u100 100),Z1591,Z1591⟩,⟨Z2626,(R Z6112 u16 16),Z2626,Z2626⟩,⟨Z3633,Z6900,Z3633,Z3633⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4872 u76 76) u107 107),Z7785,(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,Z5495,Z1791,Z1791⟩,⟨(R Z2848 u56 56),(R Z6362 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3854,(R Z7079 u16 16),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,Z7282,(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R (R Z5674 u100 100) u107 107),Z2212,Z2212⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6725,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4420 u127 127),(R Z7477 u16 16),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5275,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z5906,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3491,Z6826,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R Z4731 u127 127),(R Z7633 u28 28),(R u7 Z723 7)⟩,⟨Z1638,(R Z5393 u90 90),Z1638,Z1638⟩,⟨Z2660,Z6188,Z2660,Z2660⟩,⟨Z3708,Z6947,Z3708,Z3708⟩⟩,⟨⟨Z1025,(R (R Z5067 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1842,(R (R Z5523 u100 100) u107 107),Z1842,Z1842⟩,⟨(R u57 Z2940 57),Z6420,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,Z7106,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4267 u90 90) u100 100),(R Z7354 u28 28),Z163⟩,⟨(R u120 Z1223 120),(R (R Z5188 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2257,(R Z5757 u107 107),Z2257,Z2257⟩,⟨(R Z3233 u64 64),Z6755,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4572,(R Z7522 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1481,(R Z5313 u90 90),Z1481,Z1481⟩,⟨(R u121 Z2544 121),(R Z5990 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z6852,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R Z4768 u76 76) u90 90),Z7712,(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨(R u1 Z1678 1),Z5423,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2719,(R Z6256 u28 28),Z2719,Z2719⟩,⟨Z3756,(R Z6995 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z1067,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1067,Z1067⟩,⟨(R u102 Z1957 102),(R (R Z5558 u107 107) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2956 121),(R Z6496 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3996 u76 76),Z7148,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4124 u20 20) u84 84),(R Z7198 u16 16),(R u65 Z24 65)⟩,⟨Z1105,(R (R Z5113 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z5611,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6608,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4315,(R Z7421 u16 16),(R Z270 u38 38)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2332,(R Z5794 u107 107),Z2332,Z2332⟩,⟨Z3373,(R Z6785 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z561,(R (R Z4620 u107 107) u127 127),Z7572,Z561⟩,⟨Z1566,(R Z5344 u90 90),Z1566,Z1566⟩,⟨Z2602,Z6060,Z2602,Z2602⟩,⟨Z3609,Z6887,Z3609,Z3609⟩⟩,⟨⟨Z882,(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7752 u28 28),Z882⟩,⟨(R u102 Z1757 102),Z5465,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2771,(R Z6322 u16 16),Z2771,Z2771⟩,⟨Z3808,Z7060,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4171 u20 20) u84 84),(R Z7251 u28 28),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R Z5646 u127 127),Z2186,Z2186⟩,⟨Z3105,Z6704,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z335 7),Z4391,(R Z7454 u16 16),(R u7 Z335 7)⟩,⟨Z1381,(R Z5246 u127 127),Z1381,Z1381⟩,⟨(R u48 Z2405 48),(R Z5831 u127 127),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R Z6808 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z651,(R Z4692 u127 127),Z7603,Z651⟩,⟨(R Z1603 u127 127),(R Z5376 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2632,Z6124,Z2632,Z2632⟩,⟨Z3645,Z6906,Z3645,Z3645⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z4882 u76 76) u127 127),Z7812,(R Z942 u20 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5502 u127 127),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2855 120),Z6368,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3861,Z7084,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,(R Z7295 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5166 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,(R Z5681 u100 100),Z2244,Z2244⟩,⟨(R u62 Z3181 62),Z6735,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4464,(R Z7486 u16 16),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5283 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z5950,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3503,Z6836,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4753 u20 20) u76 76) u84 84),Z7654,(R u71 Z739 71)⟩,⟨Z1646,(R Z5404 u90 90),Z1646,Z1646⟩,⟨Z2664,Z6204,Z2664,Z2664⟩,⟨Z3715,Z6955,Z3715,Z3715⟩⟩,⟨⟨Z1041,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1041,Z1041⟩,⟨(R Z1893 u38 38),(R Z5530 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2944 57),Z6444,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3883,Z7120,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4278 u90 90) u107 107),Z7364,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u57 Z1242 57),(R Z5195 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2261 48),Z5763,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,Z6760,Z3319,Z3319⟩⟩,⟨⟨Z500,Z4583,(R Z7527 u28 28),Z500⟩,⟨Z1496,(R Z5321 u90 90),Z1496,Z1496⟩,⟨(R u121 Z2551 121),Z6001,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z6857,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4785 u76 76) u90 90),Z7727,(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2729,Z6270,Z2729,Z2729⟩,⟨Z3762,Z7016,Z3762,Z3762⟩⟩,⟨⟨Z1074,(R (R Z5092 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5565 u127 127),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u121 Z2960 121),Z6524,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4012 u76 76),Z7155,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36466 ok36466)
