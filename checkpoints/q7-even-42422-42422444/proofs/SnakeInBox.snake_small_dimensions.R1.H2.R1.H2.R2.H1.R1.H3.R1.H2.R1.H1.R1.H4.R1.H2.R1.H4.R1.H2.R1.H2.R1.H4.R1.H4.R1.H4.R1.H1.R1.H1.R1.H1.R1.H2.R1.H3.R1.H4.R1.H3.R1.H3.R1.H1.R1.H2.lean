import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s41304 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440961) (lf 882806691430170636) (lf 155653)) (node (lf 30239724216359) (lf 126453166194790) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 8486511180285328752694) (lf 14027399367) (lf 14027399367)) (node (lf 56631493189671) (lf 1103492969715548186) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 684626317392527492) (lf 3391859) (lf 84672461881366) (lf 684626317392527492)) (node (lf 3288719403) (lf 9150503878454858579992) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 954873079279550536) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 1103512761730449446) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027202705) (lf 116557292929064) (lf 111062083518506) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 109958276907048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 9371981933915436531796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056411) (lf 1103496271471706186) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 918844284206678088) (lf 7453367408067613327408) (lf 1269787)) (node (lf 1153027620096901296) (lf 9371864818334892130348) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14832804045) (lf 1103512759717183496) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 6493992579054663139336) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3457357) (lf 104463537258516) (lf 1335431)) (node (lf 22542605918217) (lf 954846689523728408) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 8412616123096857378880) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 16845881406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5167751181) (lf 3473789) (lf 909828289865531414) (lf 5167751181)) (node (lf 16040452267) (lf 8486511163792654336024) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 9371972920119112007752) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 138001058758704) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 819749699509993516) (lf 111063828348996) (lf 12013756563)) (node (lf 4228210715) (lf 1144030862041055272) (lf 4228210715) (lf 4228210715)) (node (lf 1745049) (lf 1144034160576118874) (lf 1745049) (lf 1745049)) (node (lf 1810621) (lf 6493884492663606050824) (lf 1810621) (lf 1810621))) (node (node (lf 156136825323532) (lf 981896878281670732) (lf 999913478834339920) (lf 156136825323532)) (node (lf 14161633475) (lf 8486529189186280128556) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862863) (lf 1130514566540247052) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 7674638242969750470664) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 828753600833699860) (lf 2483200005)) (node (lf 26941055131685) (lf 7379517368183718068248) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140427) (lf 954868681233039424) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076801099) (lf 1130500274499485732) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647179) (lf 819738704393715736) (lf 6493992588950267789338) (lf 647179)) (node (lf 12953460911) (lf 918828887084204072) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 981896876067078220) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 134703329247300) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 1116987274916986924) (lf 7010528450110397169700) (lf 116558232961156)) (node (lf 8523341855) (lf 136347495776296) (lf 8523341855) (lf 8523341855)) (node (lf 51133398278171) (lf 1144040757645885542) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249067201) (lf 5682272789415183171592) (lf 17249067201) (lf 17249067201))) (node (node (lf 2617548835) (lf 1035944471856726100) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 9150449851752004452406) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321437) (lf 1130488178931875862) (lf 15101321437) (lf 15101321437)) (node (lf 3260715) (lf 7453151215494289850380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3359079) (lf 855785094202769428) (lf 188423)) (node (lf 103915460059301) (lf 864774698452910104) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 9150620994035402981440) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 1130496976098770982) (lf 1941677) (lf 1941677))) (node (node (lf 1433759) (lf 83571944275992) (lf 96768029491236) (lf 1433759)) (node (lf 1396180759832092710) (lf 100062672109608) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1794259) (lf 9372062994310682837068) (lf 1794259) (lf 1794259)) (node (lf 16712130743) (lf 1130517868430622782) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224791) (lf 100062672109579) (lf 882806693175001126) (lf 12282224791)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 1103478674856214536) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 7453178234893030866952) (lf 3449251) (lf 3449251))) (node (node (lf 3020234789) (lf 1144034161180262490) (lf 3020234789) (lf 3020234789)) (node (lf 12027736546106405347334) (lf 9150503894947532996662) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007363) (lf 1103496267982045206) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 107761535320076) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 7674755338759085572108) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1144040757645852683) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 1026920777712959542) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219110) (lf 1130534358689366042) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 900803498022609030) (lf 3408249) (lf 91269531746326) (lf 900803498022609030)) (node (lf 3154468903) (lf 8412670144302153367576) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 8486484168583169130568) (lf 6375989323) (lf 6375989323)) (node (lf 2105583) (lf 134702523826218) (lf 2105583) (lf 2105583))) (node (node (lf 1812111379) (lf 123154362794024) (lf 111062486171696) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 981896874993221672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 8412724223781565628506) (lf 1827015) (lf 1827015)) (node (lf 2056429) (lf 1130534361910591562) (lf 2056429) (lf 2056429))) (node (node (lf 6107160603) (lf 981894679258415176) (lf 891817192172601406) (lf 6107160603)) (node (lf 5570601027) (lf 8486457131592242069548) (lf 5570601027) (lf 5570601027)) (node (lf 69825498701903) (lf 16442818572) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 828753600028393480) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3244369) (lf 114359142055956) (lf 1597579)) (node (lf 1333088032240467976) (lf 1035911484024356888) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291233317385855918090) (lf 9371846814931498893376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16711999717) (lf 16443326538) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552868493) (lf 3383707) (lf 8781559988681230073878) (lf 112711552868493)) (node (lf 1450033) (lf 8486529178191163850776) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1117002666804592712) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 1103490772168654896) (lf 2023669) (lf 2023669))) (node (node (lf 172051) (lf 918828891312324652) (lf 111063962566726) (lf 172051)) (node (lf 21072527386) (lf 119853881704488) (lf 21072527386) (lf 21072527386)) (node (lf 2040009) (lf 9371972933313251541088) (lf 2040009) (lf 2040009)) (node (lf 69826975227967) (lf 5534689829625983565832) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6375596059) (lf 1026932871938015243) (lf 8191291228506517274698) (lf 6375596059)) (node (lf 55530505150531) (lf 9150620983040286703660) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070879) (lf 1103512759985618956) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 909828288926007304) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7674593213570546450452) (lf 10000343173)) (node (lf 59926403964941) (lf 8264961083723387158552) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 8412697187890150195264) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355938164705535279146) (lf 1130507971080994852) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81605370723245044590002182) (lf 918817895927611416) (lf 7453232287984164061210) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 1026915279751708712) (lf 12953460881) (lf 12953460881)) (node (lf 15101206729) (lf 8486511192379956658252) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 138002266783818) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 918834384642424839) (lf 7674638258362913259556) (lf 30238650343447)) (node (lf 106115691372703) (lf 7822239236948668891180) (lf 106115691372703) (lf 106115691372703)) (node (lf 50033349713947) (lf 1130480481410842632) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105537) (lf 6493929528659879837704) (lf 2105537) (lf 2105537))) (node (node (lf 11476967587) (lf 1117009264881107028) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 8043681236124437119030) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490641) (lf 1103473178237517846) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 6051225687487578062860) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3391851) (lf 936849887495585812) (lf 1237127)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 7822338331533634011208) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1103486373450989606) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1116976279800709144) (lf 108862657576996) (lf 1187857)) (node (lf 101717107957927) (lf 918839882200645672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 981901274113589332) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 1103490773510832196) (lf 2023655) (lf 2023655))) (node (node (lf 153933305790484) (lf 900825487650652224) (lf 7305793449980110340134) (lf 153933305790484)) (node (lf 106115691421881) (lf 8412616112101741101100) (lf 106115691421881) (lf 106115691421881)) (node (lf 761947) (lf 1103486371437723656) (lf 761947) (lf 761947)) (node (lf 3178761) (lf 93467615510536) (lf 3178761) (lf 3178761))) (node (node (lf 6778298373) (lf 1035951068658057312) (lf 6778298373) (lf 6778298373)) (node (lf 15503777987) (lf 8412670160794827784246) (lf 15503777987) (lf 15503777987)) (node (lf 1603340847750594628) (lf 1130534358420930582) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3424567) (lf 6125057699778824273932) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 828744804740546580) (lf 548899)) (node (lf 127005875298467) (lf 139647037456490) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646789) (lf 9150620988537844842550) (lf 1646789) (lf 1646789)) (node (lf 16577847527) (lf 16845684774) (lf 16577847527) (lf 16577847527))) (node (node (lf 352267) (lf 3506553) (lf 108861718052886) (lf 352267)) (node (lf 7449468967) (lf 9371900836136794882072) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8412724213885960978504) (lf 7449862223) (lf 7449862223)) (node (lf 1941713) (lf 1130511270018580522) (lf 1941713) (lf 1941713))) (node (node (lf 5570256915) (lf 125353654517800) (lf 13289062470) (lf 5570256915)) (node (lf 136901614297241) (lf 1117004865827602472) (lf 136901614297241) (lf 136901614297241)) (node (lf 1630359) (lf 9371954915616207143002) (lf 1630359) (lf 1630359)) (node (lf 2105581) (lf 1130534362313244752) (lf 2105581) (lf 2105581))) (node (node (lf 119857170497674) (lf 109960223342664) (lf 909834889216999492) (lf 119857170497674)) (node (lf 6644392003) (lf 8265123224305089069100) (lf 6644392003) (lf 6644392003)) (node (lf 12913288357932668928030) (lf 1130494775330652172) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 7674593206973476683784) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 6272631656766815633428) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 7084324427007554584600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 8412634137495366893632) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876169) (lf 16443490398) (lf 1876169) (lf 1876169))) (node (node (lf 7527046280383705464964) (lf 83571943604235) (lf 12349292570) (lf 7527046280383705464964)) (node (lf 35737416572945) (lf 1035911484293300248) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 8265096220299510841420) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 1103496269726875696) (lf 2007219) (lf 2007219))) (node (node (lf 172037) (lf 1008900880973791243) (lf 122059347443786) (lf 172037)) (node (lf 4362592311) (lf 123152416636968) (lf 4362592311) (lf 4362592311)) (node (lf 16711950549) (lf 1117015860944126048) (lf 16711950549) (lf 16711950549)) (node (lf 1720444884563509310) (lf 6272559592575707807752) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10671579287) (lf 112159515033676) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 9372062976718496792620) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587295) (lf 16845537300) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 7674755336560062316552) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 7231889370199221420052) (lf 11074117765)) (node (lf 59926403915789) (lf 9150404799263056248856) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 9371927879724791709760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742821) (lf 1103492970386636836) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 981868290710913048) (lf 7453277323980437848090) (lf 1433745)) (node (lf 100067571941522) (lf 1144008871808172072) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728595) (lf 1026932872340865100) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 138003608961118) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856606773254) (lf 954863182198259723) (lf 909828290805055524) (lf 10256632915856606773254)) (node (lf 140200551833775) (lf 819749697295401004) (lf 140200551833775) (lf 140200551833775)) (node (lf 12765561280206010400794) (lf 1130488177992351752) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195139) (lf 7305586267904576503816) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1008926169741606923) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 9150485880549023481910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859683) (lf 134702523662358) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 828747003226963980) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852209157) (lf 3539307) (lf 7305793440084505690132) (lf 40133852209157)) (node (lf 130303739076749) (lf 8486403077401597247512) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 8486421118188385828936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 1103490771497566246) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 94560953106443) (lf 96768163708966) (lf 3288473609)) (node (lf 135802505339063) (lf 105560230330408) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531274456545771588) (lf 8486511196778003169364) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 25233924214) (lf 1103512763743715396) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094462601) (lf 1026926277217255488) (lf 909828291207708714) (lf 101715094462601)) (node (lf 141300197744817) (lf 9371846803936382615596) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241820749) (lf 1103490769484300296) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 107761266884616) (lf 3326217) (lf 3326217))) (node (node (lf 94569074278532) (lf 1117015861950873696) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 9371900852629469298742) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603340847750348836) (lf 1130494776270176282) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440955) (lf 7305649320498383061004) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 91269397528596) (lf 1204357)) (node (lf 1035927981061849222) (lf 819738698689347608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 9372062982216054931510) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 16845766704) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 3375485) (lf 6272631657866327261206) (lf 1400971)) (node (lf 12819243183) (lf 981868288764755992) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 9371954905720602493000) (lf 16040730831) (lf 16040730831)) (node (lf 2105521) (lf 1130525563669954602) (lf 2105521) (lf 2105521))) (node (node (lf 14161191059) (lf 9329000488) (lf 15973417070) (lf 14161191059)) (node (lf 1116998273120780440) (lf 1026937269984591912) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1108007568218308758) (lf 1035947768177016922) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007261) (lf 5682227753418909384712) (lf 2007261) (lf 2007261))) (node (node (lf 6241345549) (lf 1117002668079775816) (lf 936857586492899398) (lf 6241345549)) (node (lf 15235326147) (lf 9150566939844758159404) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195679) (lf 1103489670241091596) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 7674611221371986198536) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 7453223277486374420500) (lf 4630585349)) (node (lf 95669055742090) (lf 8412490000317058220056) (lf 95669055742090) (lf 95669055742090)) (node (lf 981896882577490058) (lf 8043735284817523802176) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030211084331) (lf 1103473179177041956) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 253969) (lf 126452897726475) (lf 111061009776666) (lf 253969)) (node (lf 11215908654132681310224) (lf 9372062965723380514840) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12396644407632502259728) (lf 9371900864724097204300) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 1103512762401538096) (lf 2023603) (lf 2023603))) (node (node (lf 83572884127876) (lf 94567060553772) (lf 828753601907441700) (lf 83572884127876)) (node (lf 35738356211759) (lf 1117018059967332392) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101141145) (lf 1117018059967381604) (lf 15101141145) (lf 15101141145)) (node (lf 9445881521099733975230) (lf 7305577260705321746440) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966579351) (lf 981901273039798283) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 8043645207327418089526) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520556818524) (lf 138001058529300) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457321) (lf 81373255860236) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 7231916391796985692180) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 7822284261949826400280) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301387) (lf 9371954901322555981888) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 1103503965503078436) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 1008889885857349643) (lf 936849887898239002) (lf 1695883)) (node (lf 20669825044) (lf 981884780365135912) (lf 20669825044) (lf 20669825044)) (node (lf 1745107) (lf 9150621000632472748108) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 1103490773108179006) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985504407) (lf 1035927978913873974) (lf 8781559996377811468324) (lf 100615985504407)) (node (lf 1144019871287656606) (lf 8043645201829859950636) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224371956933029675162) (lf 1130493675550572552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 6125012661583527231496) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 119856096428122) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 8265060179407863906358) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181459491) (lf 1103490770423824406) (lf 7181459491) (lf 7181459491)) (node (lf 3375413) (lf 93467883945996) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79790579942186610048679940) (lf 3309935) (lf 7674737328758622568468) (lf 79790579942186610048679940)) (node (lf 8707709976289488486540) (lf 7822338305145354944536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 8043735289215570313288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1103496269055787046) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 109960223064104) (lf 111061815083046) (lf 11879456909)) (node (lf 105015642841239) (lf 981894675969933352) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916741) (lf 1026937270387376212) (lf 14295916741) (lf 14295916741)) (node (lf 16712130745) (lf 1103503967784779846) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268876937) (lf 105562445267008) (lf 909828291610361904) (lf 10268876937)) (node (lf 9445602264933595545776) (lf 8412634126500250615852) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853205) (lf 1103496267042521096) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 122054918258696) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284114751620) (lf 125351439925259) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477224663142137864) (lf 981884781439172662) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15906676933) (lf 138001058578458) (lf 15906676933) (lf 15906676933)) (node (lf 3277119) (lf 828753600296828940) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 891813890684928012) (lf 286725)) (node (lf 56628540153895) (lf 1117019159478976519) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614601) (lf 9150593966940080570422) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808136231) (lf 1130514567479771162) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 3424627) (lf 6051225692985136201750) (lf 7379382255801213173892)) (node (lf 3288719399) (lf 9371864807339775852568) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 9150539933640156676168) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 1130534359494672422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 936845489248239752) (lf 116553870016523) (lf 12349472816) (lf 936845489248239752)) (node (lf 9076653869361651925158) (lf 1117002666804314152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1117009263874359380) (lf 1827027) (lf 1827027)) (node (lf 893021) (lf 1130517869235929162) (lf 893021) (lf 893021))) (node (node (lf 253979) (lf 918844284475113544) (lf 7674728336952530599984) (lf 253979)) (node (lf 1597507) (lf 8043735273822407524396) (lf 1597507) (lf 1597507)) (node (lf 1008927827197329612) (lf 1130534357481406472) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260687) (lf 828752500516749320) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3490125) (lf 107762072190996) (lf 1597575)) (node (lf 26940786663433) (lf 981868287690604568) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 8486403099391829803072) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 16443277380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 7305793441184017317910) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1008889886529028120) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1035937872572366920) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 1103486374122078256) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 864785695783780396) (lf 114362363281476) (lf 14161240211)) (node (lf 21072691242) (lf 1008926169741606952) (lf 21072691242) (lf 21072691242)) (node (lf 1843401) (lf 9372063002007264231514) (lf 1843401) (lf 1843401)) (node (lf 9445858999802391134396) (lf 828739306377019400) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1302559) (lf 1008918473160097803) (lf 1071971072872398928) (lf 1302559)) (node (lf 15235375299) (lf 1026915280154820652) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862815) (lf 1103496267310956556) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 855785093397463048) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 7231871355800711905300) (lf 4630683653)) (node (lf 26941055131661) (lf 7527091320773662916632) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162635) (lf 9150539929242110165056) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076604459) (lf 134702523777060) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 864774700667502616) (lf 7453223280784909303834) (lf 385055)) (node (lf 106114751766673) (lf 954857684640038952) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 9150566957436944203852) (lf 15101206733) (lf 15101206733)) (node (lf 1859763) (lf 134703463465030) (lf 1859763) (lf 1859763))) (node (node (lf 116558434312324) (lf 1144008872681259052) (lf 7231889378995314442276) (lf 116558434312324)) (node (lf 69823216672815) (lf 139646433312808) (lf 69823216672815) (lf 69823216672815)) (node (lf 51133398212635) (lf 9372063008604333998182) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 82472499068936) (lf 2105593) (lf 2105593))) (node (node (lf 2885984291) (lf 116555346771979) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9371810780636921724982) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212113) (lf 16442900502) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 7674512144379207122956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3408231) (lf 882806691967041556) (lf 319495)) (node (lf 95119232770189) (lf 9150449835259330035736) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 1116998268758081600) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 1103478676869480486) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 83569997447179) (lf 12349374500) (lf 1695903)) (node (lf 1396180759832092694) (lf 1116992771199516712) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1728707) (lf 8265123246295321624660) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 1130525565012131902) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 100064887128118) (lf 909828290939273254) (lf 6715326495144419672198)) (node (lf 175926223028272) (lf 7822320301741961707564) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321755) (lf 1130500272620437512) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 8191047997842755108872) (lf 3514795) (lf 3514795))) (node (node (lf 55528357437477) (lf 1144034160575987723) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106338197510) (lf 9371864823832450269238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 1130517865746268182) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 108861046964236) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 8781559983183671934988) (lf 548875)) (node (lf 88859811120682653817520134) (lf 136348502524010) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 9150611981338590085174) (lf 14027399365) (lf 14027399365)) (node (lf 13208400238163494748198) (lf 16443015204) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1138699) (lf 3424633) (lf 96767089967126) (lf 1138699)) (node (lf 4228243499) (lf 8486457120597125791768) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 981894677043822664) (lf 7449731147) (lf 7449731147)) (node (lf 1958097) (lf 138001058709546) (lf 1958097) (lf 1958097))) (node (node (lf 5570207763) (lf 123151745089547) (lf 114361021104176) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1008918473160097832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 8486511200076538052698) (lf 2023647) (lf 2023647)) (node (lf 2056413) (lf 1103503968455868496) (lf 2056413) (lf 2056413))) (node (node (lf 120407194820755) (lf 1008916276754251848) (lf 909831590682116158) (lf 120407194820755)) (node (lf 5033746499) (lf 954857686116761644) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451359) (lf 16845471756) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 7010510420318724866056) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3342673) (lf 122055723565076) (lf 1335443)) (node (lf 1333091880732491784) (lf 83569997578264) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99740291233317385788735498) (lf 7822338327135587500096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040039) (lf 16845979722) (lf 2040039) (lf 2040039))) (node (node (lf 112711552835717) (lf 3408255) (lf 90170288537626) (lf 112711552835717)) (node (lf 26941189365801) (lf 1026904285038542872) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412365) (lf 1144024264971468872) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 1130512369932877872) (lf 2056437) (lf 2056437))) (node (node (lf 204821) (lf 954857684640038923) (lf 114362497499206) (lf 204821)) (node (lf 12953559213) (lf 1117012562409111592) (lf 12953559213) (lf 12953559213)) (node (lf 1646745) (lf 1035951066711900256) (lf 1646745) (lf 1646745)) (node (lf 69826438225983) (lf 81372987424776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 1026932874555457612) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 9371981911925203976236) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612367) (lf 1130534357749841932) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309861) (lf 936849886690279432) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 8781397857995132813332) (lf 11074084997)) (node (lf 26941055082509) (lf 8412535036313332006936) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 8486484164185122619456) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355929156955920744490) (lf 1103489671851704356) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187979) (lf 954846692946640920) (lf 6494019610548032061466) (lf 1187979)) (node (lf 864788446912544912) (lf 1035922479140667432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027399313) (lf 1008918473831350348) (lf 14027399313) (lf 14027399313)) (node (lf 2007269) (lf 134704134553680) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 918834384642424843) (lf 855785095276511268) (lf 84022336846697872777953286)) (node (lf 140200686117047) (lf 8043600165833586163756) (lf 140200686117047) (lf 140200686117047)) (node (lf 12765570287955625001034) (lf 1130484879457419272) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17248821441) (lf 828744803935240200) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013838499) (lf 1117009263874179083) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 8265042165009354391606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 1130494776001740822) (lf 15101305041) (lf 15101305041)) (node (lf 3457325) (lf 6125012663782550487052) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3441003) (lf 999900282278887444) (lf 1368199)) (node (lf 103915728511117) (lf 8043681219631762702360) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 8043699260418551283784) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324327) (lf 1130507971215212582) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 1143997877296545816) (lf 111061680865316) (lf 1140957193)) (node (lf 101717107957911) (lf 954868679756480552) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1103492972534120516) (lf 16577781943) (lf 16577781943))) (node (node (lf 153933305774088) (lf 954868683447631936) (lf 7674728331454972461094) (lf 153933305774088)) (node (lf 106115691421873) (lf 8486403088396713525292) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321749) (lf 1130507969201946632) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 96766150443016) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1035951066443415563) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 8486457137089800208438) (lf 15503843527) (lf 15503843527)) (node (lf 1603340847750594596) (lf 16442933274) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3522871) (lf 6272631652368769122316) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7231799298206673846292) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 139647305891946) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 9371981917422762115126) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 16443064362) (lf 16040911047) (lf 16040911047))) (node (node (lf 614411) (lf 3539321) (lf 111060741341206) (lf 614411)) (node (lf 7449600047) (lf 8265123213309972791320) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 8486511190180933402696) (lf 14027448523) (lf 14027448523)) (node (lf 1941681) (lf 1130512369530224682) (lf 1941681) (lf 1941681))) (node (node (lf 10134659219) (lf 126452897726504) (lf 13557497930) (lf 10134659219)) (node (lf 136902151184537) (lf 1144026463994478632) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023575) (lf 1026940568922259546) (lf 2023575) (lf 2023575)) (node (lf 2105565) (lf 1103512765488545886) (lf 2105565) (lf 2105565))) (node (node (lf 981871590588432522) (lf 109958276907019) (lf 936856486981271620) (lf 981871590588432522)) (node (lf 13356277955) (lf 8412697176895033917484) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382577569822) (lf 1103478675124649996) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408153) (lf 8191102041038283653128) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3424597) (lf 6493992585651732906004) (lf 872488965)) (node (lf 96218878664867) (lf 7379472332187444281368) (lf 96218878664867) (lf 96218878664867)) (node (lf 8043708269824413548682) (lf 918839884214009920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040009) (lf 16846143582) (lf 2040009) (lf 2040009))) (node (node (lf 918828891648401546) (lf 9060024331) (lf 104463939911706) (lf 918828891648401546)) (node (lf 91880723694654925561987088) (lf 9150620972045170425880) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750363153) (lf 8412670172889455689804) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 1130517867491098672) (lf 2056439) (lf 2056439))) (node (node (lf 696341) (lf 1008900883859898412) (lf 130855440597066) (lf 696341)) (node (lf 4362592303) (lf 1117015860944044072) (lf 4362592303) (lf 4362592303)) (node (lf 15101239449) (lf 1144037459111002208) (lf 15101239449) (lf 15101239449)) (node (lf 140203773386943) (lf 6493920521460625080328) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095707) (lf 1117004865827602443) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 7379562420672666271798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371954918371161129118) (lf 1103472078591655956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 8191264170624869285896) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7305676346494193844244) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 9371765728147973521432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947084) (lf 8412724209487914467392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 1130514568150859812) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 981868287690473483) (lf 855785094605422618) (lf 1695889)) (node (lf 2523172) (lf 900819985864507432) (lf 2523172) (lf 2523172)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 134706147819630) (lf 8121147495) (lf 8121147495))) (node (node (lf 87421443301523) (lf 954863185889493046) (lf 936849888569327652) (lf 87421443301523)) (node (lf 140200551833759) (lf 9150404810258172526636) (lf 140200551833759) (lf 140200551833759)) (node (lf 121510733373595) (lf 16442785800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 7674521149379438624776) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 1008926172627337306) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 9371846809433940754486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 138001058545686) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 7010456379322219577356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134925950981) (lf 3162479) (lf 7453367392674450538516) (lf 40134925950981)) (node (lf 6936768500368374268044) (lf 900803495471939608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 918844282260521032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538449985582) (lf 1130512369261789222) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5435957257) (lf 94567328481320) (lf 12349390886) (lf 5435957257)) (node (lf 101717107859607) (lf 1116998268757737512) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531274456545771540) (lf 1008922871877861460) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 25233924214) (lf 1130514570432561222) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893321) (lf 1035933476472012864) (lf 855785096081817648) (lf 10268893321)) (node (lf 106115557171377) (lf 7822338316140471222316) (lf 106115557171377) (lf 106115557171377)) (node (lf 761941) (lf 1130512367248523272) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 108860778528776) (lf 3178765) (lf 3178765))) (node (node (lf 125355869642914) (lf 1117015860944044043) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 8265123229802647207990) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789637) (lf 1130496975293464602) (lf 15369789637) (lf 15369789637)) (node (lf 3473723) (lf 7453223273088327909388) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 93468420816916) (lf 1335429)) (node (lf 1035927981531652230) (lf 864774695634141208) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399305) (lf 7527172407557188288576) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 2007224) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 3391869) (lf 828752501456273430) (lf 1663115)) (node (lf 16040468655) (lf 9150566928849641881624) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 8486529204579442917448) (lf 13893198023) (lf 13893198023)) (node (lf 1712305) (lf 1103512761998884906) (lf 1712305) (lf 1712305))) (node (node (lf 10403111059) (lf 136348502523944) (lf 107764890763326) (lf 10403111059)) (node (lf 136351858475160) (lf 1035944469373550632) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843413) (lf 9150621008329054142554) (lf 1843413) (lf 1843413)) (node (lf 2007229) (lf 76974940848136) (lf 2007229) (lf 2007229))) (node (node (lf 156136825372692) (lf 1144024265575612488) (lf 1071965575314260038) (lf 156136825372692)) (node (lf 13624729795) (lf 8412724198492798189612) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 1103490769752735756) (lf 15101321423) (lf 15101321423)) (node (lf 3375389) (lf 828759097586614280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 7674584206371291693076) (lf 1409392645)) (node (lf 94569476931722) (lf 774702705905336344) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982089117834) (lf 8265096213702441074752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 59930565173323) (lf 1130494776941264932) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 385041) (lf 83571943735320) (lf 114359544709146) (lf 385041)) (node (lf 11215908654132547092496) (lf 819749693805658152) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448525) (lf 8265123241897275113548) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 94565113888779) (lf 7010510435711887654948) (lf 954846693886673028)) (node (lf 69823350956087) (lf 1144039658134208552) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950489) (lf 1144039658134257764) (lf 16711950489) (lf 16711950489)) (node (lf 17249067257) (lf 7453151213295266594824) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966841503) (lf 1008922874092453972) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8265006136212335362102) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457348688) (lf 1103486372243030036) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 6124985642184786214924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 7305703368091958116372) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 8043645190834743672856) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1026926275271098432) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 1130525563267301412) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 1008889888743620632) (lf 1071957876719599642) (lf 1302663)) (node (lf 1499191) (lf 1008906378532012072) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 9371981929517390020684) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 1130512370872401982) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 1035927976698888203) (lf 828755801064947750) (lf 10671562903)) (node (lf 1144019871287591070) (lf 8412580083304722071596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9224371956933029609626) (lf 1103473177297993736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 6493947543058389352456) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 1117012563415990362) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 8412634131997808754742) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 1130512368188047382) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 96766418878476) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 7674755343157132083220) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 8412634115505134338072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 8265096218100487585864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 1130517866820010022) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 109955994943499) (lf 114360350015526) (lf 14026940557)) (node (lf 100617327796375) (lf 1008916274136809512) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804037) (lf 9150611997831264501844) (lf 14832804037) (lf 14832804037)) (node (lf 17249018041) (lf 1130525565549002822) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 1116998269764829248) (lf 936849889374634032) (lf 12416393365)) (node (lf 1153027620231151800) (lf 8486421102795223040044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832853197) (lf 1130517864806744072) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 130851011411976) (lf 3326221) (lf 3326221))) (node (node (lf 125355869642884) (lf 125353654567012) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 9150566945342316298294) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1130507970409906202) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 828755799320117260) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 909828289194442764) (lf 548869)) (node (lf 56628540137507) (lf 1117019159478976523) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646791) (lf 9371954895824997842998) (lf 1646791) (lf 1646791)) (node (lf 65427854647335) (lf 1130517866014703642) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 900799099506311300) (lf 3252619) (lf 828747003898052630) (lf 900799099506311300)) (node (lf 4228259887) (lf 8043735262827291246616) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 9371900862525073948744) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712428351662) (lf 1103478677137915946) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 116557561364520) (lf 107763951239216) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1144024264971190312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 1144030862041235540) (lf 1728711) (lf 1728711)) (node (lf 25502253148) (lf 1130525565817438282) (lf 25502253148) (lf 25502253148))) (node (node (lf 221203) (lf 954873081225707592) (lf 7674737344151785357360) (lf 221203)) (node (lf 4765294659) (lf 8265096202707324796972) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1130485979237498892) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 7010501413119470108680) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3178833) (lf 108861583835156) (lf 1204363)) (node (lf 26940786647049) (lf 1008889885857480728) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 900825485704495168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 16443293766) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95117487743109) (lf 3539325) (lf 7674728322658879438870) (lf 95117487743109)) (node (lf 16040452263) (lf 9150593950447406153752) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 1130507971886301232) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 900814492802809900) (lf 122058944790596) (lf 7748434236364146507923)) (node (lf 21072691226) (lf 1026940568519524392) (lf 21072691226) (lf 21072691226)) (node (lf 2040033) (lf 1026943867457142880) (lf 2040033) (lf 2040033)) (node (lf 2089087) (lf 7453115184498247565320) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 1008918476045942860) (lf 7674755369545411149892) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9150611975841031946284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 1130517865075179532) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 882806691161735176) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3162463) (lf 7305658332095684329492) (lf 4630814725)) (node (lf 24741897609229) (lf 7822239225953552613400) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 9371900858127027437632) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 138001058660388) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647199) (lf 900803497418096664) (lf 6494001596149522546714) (lf 647199)) (node (lf 12953460909) (lf 981879282806915112) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 9371927886321861476428) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 138001998348358) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 864791193341919286) (lf 828759099465662500) (lf 1237015)) (node (lf 96114251527134608588390430) (lf 1144050653250650152) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909905995) (lf 1144050653250650218) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018049) (lf 6051207670890045292552) (lf 17249018049) (lf 17249018049))) (node (node (lf 2886000675) (lf 116557561544788) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 7527172402059630149686) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321425) (lf 16845553686) (lf 15101321425) (lf 15101321425)) (node (lf 3326251) (lf 5682272791614206427148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 581639) (lf 3457383) (lf 891813891221798932) (lf 581639)) (node (lf 103915460059277) (lf 9371810764144247308312) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 1144019866924957760) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1130500274633703462) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 1116976279532273688) (lf 104464611000356) (lf 1695919)) (node (lf 1396180759362191382) (lf 1144014369366392872) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1728659) (lf 8412697198885266473044) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 1103512763341062206) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 1116992772475125814) (lf 936849888703545382) (lf 1253401)) (node (lf 21475369022) (lf 8043681230626878980140) (lf 21475369022) (lf 21475369022)) (node (lf 6241869909) (lf 134702523547656) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 90169080578056) (lf 3547567) (lf 3547567))) (node (node (lf 6778331173) (lf 1144034161448697946) (lf 6778331173) (lf 6778331173)) (node (lf 113812943986883) (lf 8043735279319965663286) (lf 113812943986883) (lf 113812943986883)) (node (lf 1035953273856082082) (lf 1130525562327777302) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 111060070252556) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 82473304375316) (lf 286739)) (node (lf 88859811120685952419553286) (lf 136347495776267) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 9371972910223507357750) (lf 14027399365) (lf 14027399365)) (node (lf 15504007367) (lf 16845668388) (lf 15504007367) (lf 15504007367))) (node (node (lf 106507) (lf 3449251) (lf 12349259798) (lf 106507)) (node (lf 7449468971) (lf 954846691000483864) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 9150566955237920948296) (lf 6375989319) (lf 6375989319)) (node (lf 1958065) (lf 1130507971483648042) (lf 1958065) (lf 1958065))) (node (node (lf 1812127763) (lf 125353386082344) (lf 12752191550) (lf 1812127763)) (node (lf 106115288719513) (lf 1026932871938015272) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826967) (lf 1008926170412744794) (lf 1826967) (lf 1826967)) (node (lf 2056381) (lf 1130525566220091472) (lf 2056381) (lf 2056381))) (node (node (lf 86871821664394) (lf 1026930675263766600) (lf 936853188446388286) (lf 86871821664394)) (node (lf 5570617411) (lf 9150539918246993887276) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393756454942) (lf 1130493675819008012) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 7231871349203642138632) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3277139) (lf 130851816718356) (lf 1597587)) (node (lf 1400875) (lf 1116976278524985368) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 8043699256020504772672) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892553) (lf 16443375696) (lf 1892553) (lf 1892553))) (node (node (lf 774698310208405636) (lf 3506559) (lf 91269800181786) (lf 774698310208405636)) (node (lf 35737416605737) (lf 9150611964845915668504) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 9372062992111659581512) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 1103492971191943216) (lf 2007267) (lf 2007267))) (node (node (lf 5704458261) (lf 954857688331354156) (lf 122059079008326) (lf 5704458261)) (node (lf 12886450348) (lf 1144034160575987752) (lf 12886450348) (lf 12886450348)) (node (lf 2039961) (lf 9150621011627589025888) (lf 2039961) (lf 2039961)) (node (lf 1720444884563640414) (lf 6051198663690790535176) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596055) (lf 1035940073810214988) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1116987273641803820) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612319) (lf 1130488178797658132) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 1071957875511640072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 6494019607249497178132) (lf 13221568645)) (node (lf 59926672416805) (lf 8486322012608304431128) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 981890278997311552) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164155175485482) (lf 1103490771363348516) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187975) (lf 954846689523597323) (lf 828755800259641370) (lf 1187975)) (node (lf 12282388643) (lf 94565113888808) (lf 12282388643) (lf 12282388643)) (node (lf 15101206673) (lf 9150593979034708475980) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 138002669437008) (lf 2007253) (lf 2007253))) (node (node (lf 10256524826167014998022) (lf 918834388870463542) (lf 882806693040783396) (lf 10256524826167014998022)) (node (lf 140200686117039) (lf 8264961094718503436332) (lf 140200686117039) (lf 140200686117039)) (node (lf 12765570287955625000986) (lf 1103464381204840456) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 7010438362724686807048) (lf 3162371) (lf 3162371))) (node (node (lf 15235063971) (lf 1117009265149542484) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 8412616117599299239990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821457) (lf 1130496975025029142) (lf 17248821457) (lf 17248821457)) (node (lf 3506477) (lf 6272586616372495335436) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3457387) (lf 1071957876316946452) (lf 1630343)) (node (lf 130304007577741) (lf 8265042148516679974936) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 8265060189303468556360) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076833871) (lf 1103489671985922086) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 94560953106439) (lf 114360215797796) (lf 3288473613)) (node (lf 105015777091751) (lf 981890277923356712) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995625029) (lf 9371927890719907987540) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023607) (lf 1103496271069052996) (lf 2023607) (lf 2023607))) (node (node (lf 84122774184073) (lf 981890277923356683) (lf 7674737338654227218470) (lf 84122774184073)) (node (lf 106115691389105) (lf 900814490588217388) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 1103489669972656136) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 12349145096) (lf 3227913) (lf 3227913))) (node (node (lf 125905692565667) (lf 123152416636939) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 954863183674900534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1603336999258325028) (lf 16845586458) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 6493992581253686394892) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 84672327663636) (lf 1106053)) (node (lf 819750800901554310) (lf 1144050654123114616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490495625) (lf 1116992771199942710) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 16845717546) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 3187075) (lf 114359276273686) (lf 1155211)) (node (lf 11879702699) (lf 8412697165899917639704) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 1008916274808094792) (lf 14027448519) (lf 14027448519)) (node (lf 15906513073) (lf 1130514568553513002) (lf 15906513073) (lf 15906513073))) (node (node (lf 10403094675) (lf 126450682626059) (lf 13960151120) (lf 10403094675)) (node (lf 105565532897432) (lf 981901273039798312) (lf 105565532897432) (lf 105565532897432)) (node (lf 14967005335) (lf 9150612001129799385178) (lf 14967005335) (lf 14967005335)) (node (lf 2105533) (lf 1130534363252768862) (lf 2105533) (lf 2105533))) (node (node (lf 1812111373) (lf 109960491778120) (lf 999906881764573252) (lf 1812111373)) (node (lf 13624713411) (lf 8486484153190006341676) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 134702523580428) (lf 15101321435) (lf 15101321435)) (node (lf 3424537) (lf 6494019600652427411464) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 828752501322055700) (lf 1409359877)) (node (lf 783720904639398026) (lf 7527046284777389129752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 9150503900445091135552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136354878750920) (lf 16443621486) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 918828891447050372) (lf 116557292929035) (lf 107762474844186) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 1116976278525526040) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 954875278302806092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 1103503966308384816) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 1026915279751708683) (lf 122059750096976) (lf 117108257235091)) (node (lf 4362592287) (lf 1144037459110920232) (lf 4362592287) (lf 4362592287)) (node (lf 14295834777) (lf 9372063005305799114848) (lf 14295834777) (lf 14295834777)) (node (lf 9445881521099734106334) (lf 828743704423596040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966579355) (lf 1117004867103031372) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 7527136373262611120182) (lf 112713432342723) (lf 112713432342723)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8781587002582412951560) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 7453250299084138692628) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 7379562404179991855128) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939107644646129676) (lf 1008911876761583680) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1103496268921569316) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 1008889885857349639) (lf 882806692369694746) (lf 1302667)) (node (lf 2523156) (lf 918834384642424872) (lf 2523156) (lf 2523156)) (node (lf 6107586627) (lf 9371972922318135263308) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 1103489673596534846) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615582834835) (lf 981884783653765174) (lf 1071957877390688292) (lf 100615582834835)) (node (lf 864796144030826654) (lf 7527136367765052981292) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 16845438984) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 8191029983444245594120) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 1035947770123173978) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 7822338321638029361206) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 90169349013516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3260783) (lf 7674728321559367811092) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 9150485864056349065240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 9150503904843137646664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538181550126) (lf 1103492970520854566) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436219409) (lf 105562176487464) (lf 107763280150566) (lf 5436219409)) (node (lf 135802102669479) (lf 918844280247222312) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200348022960848916) (lf 9150593983432754987092) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25233924214) (lf 1103496271203270726) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416393367) (lf 1035933476740448320) (lf 882806693846089776) (lf 12416393367)) (node (lf 141300197695665) (lf 8043699245025388494892) (lf 141300197695665) (lf 141300197695665)) (node (lf 761933) (lf 1103492968507588616) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 111059801817096) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284114751620) (lf 1117015862219309152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 8412697182392592056374) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789605) (lf 1130500273828397082) (lf 15369789605) (lf 15369789605)) (node (lf 3506491) (lf 7674584201973245181964) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 96766955749396) (lf 1597573)) (node (lf 8486322024707295297670) (lf 900803493189976088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646729) (lf 7822320312737077985344) (lf 1646729) (lf 1646729)) (node (lf 131407143526599) (lf 2056376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3416479) (lf 828759098526138390) (lf 1155085)) (node (lf 11745452199) (lf 9371927857734559154200) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 1026930673317609544) (lf 14966972619) (lf 14966972619)) (node (lf 17248690353) (lf 1130534359763107882) (lf 17248690353) (lf 17248690353))) (node (node (lf 12013723795) (lf 136348770959400) (lf 111063425695806) (lf 12013723795)) (node (lf 1116998273120780440) (lf 116555346772008) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1745097) (lf 9371981937213971415130) (lf 1745097) (lf 1745097)) (node (lf 1941725) (lf 6051162634893771505672) (lf 1941725) (lf 1941725))) (node (node (lf 156136825372684) (lf 954875280248963148) (lf 936859785516154954) (lf 156136825372684)) (node (lf 14161600707) (lf 1008900881645305900) (lf 14161600707) (lf 14161600707)) (node (lf 17114603743) (lf 1130512367516958732) (lf 17114603743) (lf 17114603743)) (node (lf 3391773) (lf 7231916385199915925512) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 6272640663966070390804) (lf 2483134469)) (node (lf 95668988559498) (lf 9150359763266782461976) (lf 95668988559498) (lf 95668988559498)) (node (lf 1679437) (lf 8412670166292385923136) (lf 1679437) (lf 1679437)) (node (lf 59930565173291) (lf 1103475378200330276) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 253963) (lf 83565568262155) (lf 6125057707475405668378) (lf 253963)) (node (lf 106114751783085) (lf 864785690750451752) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206735) (lf 8412697194487219961932) (lf 15101206735) (lf 15101206735)) (node (lf 2056403) (lf 134702926594110) (lf 2056403) (lf 2056403))) (node (node (lf 116558434312338) (lf 94567328989228) (lf 6494019616045590200356) (lf 116558434312338)) (node (lf 8523341879) (lf 126450951569448) (lf 8523341879) (lf 8523341879)) (node (lf 1117015867118911640) (lf 9372063007504822370404) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105599) (lf 7674512142180183867400) (lf 2105599) (lf 2105599))) (node (node (lf 999903581552459926) (lf 1026937272333533268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840344261) (lf 8412580088802280210486) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556818512) (lf 1103489670777962516) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 828743704692031500) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3506533) (lf 7453277320681902964756) (lf 1105927)) (node (lf 103915728511147) (lf 8265006119719660945432) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849541) (lf 9150611986836148224064) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941733) (lf 1130534359360454692) (lf 1941733) (lf 1941733))) (node (node (lf 1433735) (lf 1026904286984699928) (lf 91270471270436) (lf 1433735)) (node (lf 34638307581975) (lf 1026920777309929512) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1117004865827848268) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 1130514569895690302) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282175639) (lf 100062672109575) (lf 828759099599880230) (lf 12282175639)) (node (lf 9371810785588483047582) (lf 864785693569187884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224362949183415074970) (lf 1130494775062216712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326211) (lf 7010456377123196321800) (lf 3326211) (lf 3326211))) (node (node (lf 2751766563) (lf 1117012562409111563) (lf 2751766563) (lf 2751766563)) (node (lf 12027628456416746422278) (lf 8486421108292781178934) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789635) (lf 1103492969447112726) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 12349177868) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 8191264177221939052564) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 8486421091800106762264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 8412670170690432434248) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1103503965637296166) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 112159246352424) (lf 12349423658) (lf 11879456905)) (node (lf 105015642742935) (lf 1026930672914726952) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803989) (lf 9371972926716181774420) (lf 14832803989) (lf 14832803989)) (node (lf 2039993) (lf 1103512763877933126) (lf 2039993) (lf 2039993))) (node (node (lf 12416393353) (lf 1116998270033264704) (lf 1071957878195994672) (lf 12416393353)) (node (lf 1153027620231151792) (lf 918828889097732140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305045) (lf 1103503963624030216) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 1117018059967332363) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9371927874227233570870) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 1130511268944838682) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375425) (lf 7453250294686092181516) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 936849886958714892) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1117019160754192486) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 8486529194683838267446) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219142) (lf 1130525562596212762) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 900803497552822404) (lf 3375481) (lf 90170020102166) (lf 900803497552822404)) (node (lf 7449485359) (lf 8265096191712208519192) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8412697192288196706376) (lf 5302214727) (lf 5302214727)) (node (lf 1958125) (lf 1130500274902138922) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 119856096297000) (lf 108863462883376) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 954875276826345512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 9372062998708729348180) (lf 1728663) (lf 1728663)) (node (lf 2105595) (lf 1103512764146368586) (lf 2105595) (lf 2105595))) (node (node (lf 745499) (lf 981894678989979720) (lf 882809992917844030) (lf 745499)) (node (lf 5033730115) (lf 8412670155297269645356) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 1130488178260787212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 6272640657369000624136) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3211601) (lf 111060607123476) (lf 1335435)) (node (lf 1333091880732508196) (lf 1026904284635398168) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291179273090748661770) (lf 9150485886046581620800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892581) (lf 16845946950) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787525) (lf 3359103) (lf 7674737329858134196246) (lf 112709673787525)) (node (lf 16040583343) (lf 9371954879332323426328) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 9371981927318366765128) (lf 1712209) (lf 1712209)) (node (lf 203417570787410) (lf 1103489672657010736) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1220629) (lf 918828887084204043) (lf 130855037943876) (lf 1220629)) (node (lf 172627486654490) (lf 1035947767908483112) (lf 172627486654490) (lf 172627486654490)) (node (lf 1843353) (lf 9150612004428334268512) (lf 1843353) (lf 1843353)) (node (lf 69826975227999) (lf 7674476113383164837896) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 4228112411) (lf 1026932874287022156) (lf 8191264203610218119236) (lf 4228112411)) (node (lf 1613893) (lf 9371972904725949218860) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 1130525561656688652) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 891813890416492552) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 7453232284685629177876) (lf 9463472261)) (node (lf 59926403964965) (lf 8043600154838469885976) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 8265123235300205346880) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475754) (lf 1103486373316771876) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647215) (lf 900803497686532120) (lf 828753601236353050) (lf 647215)) (node (lf 11879686289) (lf 1008900880973791272) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 8412724216084984234060) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056518695862450) (lf 134703731900490) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 30238247673875) (lf 900819990092513334) (lf 7010555471708161441828) (lf 30238247673875)) (node (lf 106115691372719) (lf 7527091331768779194412) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 1103458883646619656) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 6124994647185017716744) (lf 2105569) (lf 2105569))) (node (node (lf 11208532131) (lf 1117009263874179079) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 7822320307239519846454) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821471) (lf 1103472078725873686) (lf 17248821471) (lf 17248821471)) (node (lf 3375405) (lf 82472767504396) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122439) (lf 3359083) (lf 909828289731313684) (lf 1122439)) (node (lf 103915728511141) (lf 7527172385566955733016) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 9372062987713613070400) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 138001058676774) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 1116976278524854283) (lf 107763145932836) (lf 7600842271574581133446)) (node (lf 105015777091763) (lf 900825483422728232) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 8486484175180238897236) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 1130534361105285182) (lf 17114783927) (lf 17114783927))) (node (node (lf 13745439023113) (lf 1144014370239397942) (lf 1071957877524906022) (lf 13745439023113)) (node (lf 21475369008) (lf 8265042159511796252716) (lf 21475369008) (lf 21475369008)) (node (lf 6241869901) (lf 138001058430984) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 91268592222216) (lf 3383707) (lf 3383707))) (node (node (lf 6778363941) (lf 1026943869403299936) (lf 6778363941) (lf 6778363941)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 1103512760656707606) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 114358605185036) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 6124994653782087483412) (lf 548883)) (node (lf 88859811120685952352403462) (lf 136348770959466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1035927976967716918) (lf 114912455598217) (lf 114912455598217)) (node (lf 15504007335) (lf 16443031590) (lf 15504007335) (lf 15504007335))) (node (node (lf 221195) (lf 3473785) (lf 107762206408726) (lf 221195)) (node (lf 4228243495) (lf 9150539907251877609496) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 9371927884122838220872) (lf 7449731143) (lf 7449731143)) (node (lf 16040730801) (lf 1103489672254357546) (lf 16040730801) (lf 16040730801))) (node (node (lf 5570224147) (lf 125351036780555) (lf 13154844740) (lf 5570224147)) (node (lf 136902151184567) (lf 112157300195368) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023623) (lf 9150593986731289870426) (lf 2023623) (lf 2023623)) (node (lf 2105589) (lf 1103512764549021776) (lf 2105589) (lf 2105589))) (node (node (lf 119857371897994) (lf 1035937874518523976) (lf 891820490707484740) (lf 119857371897994)) (node (lf 5570650179) (lf 9371900847131911159852) (lf 5570650179) (lf 5570650179)) (node (lf 105785658228184424664121374) (lf 1103473177566429196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 7305658325498614562824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3375445) (lf 6125057704176870785044) (lf 1597603)) (node (lf 7181017131) (lf 1143997876691861528) (lf 7181017131) (lf 7181017131)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040037) (lf 16846028880) (lf 2040037) (lf 2040037))) (node (node (lf 918813498284261508) (lf 3539327) (lf 93468823470106) (lf 918813498284261508)) (node (lf 26941055115281) (lf 9371972893730832941080) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 8043735291414593568844) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 1130514568956166192) (lf 2007251) (lf 2007251))) (node (node (lf 5704458261) (lf 981879286095626284) (lf 114362765934666) (lf 5704458261)) (node (lf 1564735) (lf 1026943867054456872) (lf 1564735) (lf 1564735)) (node (lf 15101239497) (lf 9371981940512506298464) (lf 15101239497) (lf 15101239497)) (node (lf 1720444884563640382) (lf 6124985639985762959368) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375858207) (lf 112157300195339) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1144008871808679980) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587343) (lf 16442884116) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 8191210127429340741640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 828755799856988180) (lf 10000375941)) (node (lf 59926672416781) (lf 819738702179123224) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 9150566950839874437184) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130512369127571492) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 981868287690473479) (lf 8191120065332397817882) (lf 1302673)) (node (lf 12282388627) (lf 1116987273641295912) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 9371954907919625748556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 134705074077790) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856673923078) (lf 954863182198259719) (lf 891813892295540772) (lf 10256632915856673923078)) (node (lf 140200686117023) (lf 8412535047308448284716) (lf 140200686117023) (lf 140200686117023)) (node (lf 12765570287955624935450) (lf 1130485978969063432) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3187075) (lf 7231799291609604079624) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 1144030862041055243) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 900819988146356278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 1103478675795738646) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522861) (lf 6493947545257412608012) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3506539) (lf 7305766418486741418004) (lf 1122313)) (node (lf 103915460010125) (lf 8412616101106624823320) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 8412634141893413404744) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 1130511269750145062) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957261) (lf 94567060045864) (lf 93469628776486) (lf 5435957261)) (node (lf 105015777091735) (lf 1026926274868150312) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 8412724220483030745172) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1103503967650562116) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 981890281211904064) (lf 828759099868315690) (lf 101715094462613)) (node (lf 141300197744825) (lf 9150485875051465343020) (lf 141300197744825) (lf 141300197744825)) (node (lf 794717) (lf 1130511267736879112) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 104462731952136) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565637) (lf 123154631311456) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 1130493676758532122) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391803) (lf 828752500785184780) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 90169885884436) (lf 1138821)) (node (lf 1035923583015338118) (lf 774702701744554008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712329) (lf 1144014369366818870) (lf 1712329) (lf 1712329)) (node (lf 16577781959) (lf 16443113520) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 3219847) (lf 122055857782806) (lf 1269899)) (node (lf 11879702695) (lf 8486484142194890063896) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 9150593976835685220424) (lf 14966989007) (lf 14966989007)) (node (lf 2105553) (lf 1130517867088445482) (lf 2105553) (lf 2105553))) (node (node (lf 12013707411) (lf 7113867275) (lf 14899675230) (lf 12013707411)) (node (lf 136352328261814) (lf 1008922871206674472) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966907031) (lf 9371972930014716657754) (lf 14966907031) (lf 14966907031)) (node (lf 2007277) (lf 5460866824533992112136) (lf 2007277) (lf 2007277))) (node (node (lf 6241345557) (lf 1117002667811340360) (lf 1071964475802632260) (lf 6241345557)) (node (lf 14161584323) (lf 981879283881033772) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 1130507969470382092) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490073) (lf 828755799051681800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 7305649324896429572116) (lf 2483101701)) (node (lf 783720904639398026) (lf 7822194189957278826520) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 9371864829330008408128) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030211084363) (lf 16846274670) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 139275) (lf 119855827861515) (lf 108861986488346) (lf 139275)) (node (lf 11215908654132681342992) (lf 1143997876692402200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 9150539935839179931724) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 1035922481624170540) (lf 6272640672762163413028) (lf 117108257235077)) (node (lf 8523358271) (lf 125351439925288) (lf 8523358271) (lf 8523358271)) (node (lf 16711852185) (lf 9150621013826612281444) (lf 16711852185) (lf 16711852185)) (node (lf 9445881521099734106302) (lf 7231790284410349322248) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819095703) (lf 1144026464867303500) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 7822284278442500816950) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457348688) (lf 134702523645972) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408169) (lf 8781650052977196253192) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 828759098391920660) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 7527136356769936703512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1130517866685792292) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 1008889888475185176) (lf 909828290133966874) (lf 1433739)) (node (lf 20669825044) (lf 954863182198259752) (lf 20669825044) (lf 20669825044)) (node (lf 12470404363979179180050) (lf 1035940071595622476) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523800679) (lf 1130511271360757822) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 1008906381418037302) (lf 7674755351953225105444) (lf 10268893331)) (node (lf 1144019871287656622) (lf 7822284272944942678060) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9224371956933029675210) (lf 1103472077786349576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 84671522357256) (lf 3260675) (lf 3260675))) (node (node (lf 15235113123) (lf 1035947770391609434) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8043699250522946633782) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 1103489670912180246) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 91268860657676) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 8781532965983954173972) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 9371846792941266337816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 9371864833728054919240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 1130514568285077542) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940489) (lf 109955994943495) (lf 108862791794726) (lf 9731940489)) (node (lf 105015642841255) (lf 954873077803057192) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531274456545656852) (lf 9371954912317672259668) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3080313) (lf 1130517868967493702) (lf 3080313) (lf 3080313))) (node (node (lf 101715094446217) (lf 105560230330379) (lf 891813893100847152) (lf 101715094446217)) (node (lf 869299194305118384) (lf 8265060173910305767468) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305051) (lf 1130514566271811592) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 114358336749576) (lf 3244301) (lf 3244301))) (node (node (lf 125355399856260) (lf 1144037459110920203) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 8486484158687564480566) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909316706469) (lf 134702523695130) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 8781388846397831544844) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 12349243412) (lf 1204359)) (node (lf 26940786663461) (lf 918817891967893528) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 8043681241621995257920) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 16443228222) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3020005381) (lf 3441021) (lf 882806692101259286) (lf 3020005381)) (node (lf 12819226795) (lf 8412724187497681911832) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 1153052362329948336) (lf 134702523875376) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14161207443) (lf 139647037456424) (lf 108864805060676) (lf 14161207443)) (node (lf 136352328261784) (lf 1117009263874179112) (lf 136352328261784) (lf 136352328261784)) (node (lf 2040021) (lf 1117012562409242714) (lf 2040021) (lf 2040021)) (node (lf 1941693) (lf 6272523563778688778248) (lf 1941693) (lf 1941693))) (node (node (lf 1279072873453092876) (lf 954875280517398604) (lf 999910180299456586) (lf 1279072873453092876)) (node (lf 15235342531) (lf 9150593961442522431532) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 1103492968776024076) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 7305703361494888349704) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 6494001592850987663380) (lf 4630618117)) (node (lf 1417261) (lf 7084369463003828371480) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 8486457142587358347328) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 1103478676735262756) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 385035) (lf 774702701744422923) (lf 6272631660065350516762) (lf 385035)) (node (lf 11879702701) (lf 900814488306286632) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 8486484170782192386124) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056371) (lf 138001461477438) (lf 2056371) (lf 2056371))) (node (node (lf 954846693886673028) (lf 1116987273641295883) (lf 828755800930730020) (lf 954846693886673028)) (node (lf 8523341871) (lf 1117019159478976552) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 17249067233) (lf 8781316786604770230280) (lf 17249067233) (lf 17249067233))) (node (node (lf 1335331) (lf 1035944469373550603) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 864791191127326774) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556802128) (lf 1130517865612050452) (lf 193520556802128) (lf 193520556802128)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3539301) (lf 7674638249566820237332) (lf 73735)) (node (lf 97318390292621) (lf 8412580072309605793816) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 9371972915721065496640) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941709) (lf 1103475378334548006) (lf 1941709) (lf 1941709))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 93469494558756) (lf 1695879)) (node (lf 65425170161687) (lf 1035927976698888232) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295916691) (lf 1144026463994724428) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 1103496270666399806) (lf 2040055) (lf 2040055))) (node (node (lf 12282159251) (lf 100064618692662) (lf 855785095410728998) (lf 12282159251)) (node (lf 1144019320927797406) (lf 9150449846254446313516) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224371956382669815962) (lf 1130496974085505032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 7231817306008113594376) (lf 3350935) (lf 3350935))) (node (node (lf 6778298403) (lf 1117012563684425818) (lf 6778298403) (lf 6778298403)) (node (lf 98531217785703672605851654) (lf 918834386655871030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 1130514567211335702) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 104463000387596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014209030) (lf 3359091) (lf 8781587009179482718228) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 918817893981454360) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 8486457146985404858440) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 1130525563401519142) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940553) (lf 112159514787880) (lf 107763548586026) (lf 14026940553)) (node (lf 135802505322647) (lf 1035937872303685672) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295802005) (lf 9150621005030519259220) (lf 14295802005) (lf 14295802005)) (node (lf 2089211) (lf 1130534361642156102) (lf 2089211) (lf 2089211))) (node (node (lf 828746454143238280) (lf 1144019867797536832) (lf 7305793455477668479024) (lf 828746454143238280)) (node (lf 1153027620231119024) (lf 9150503889449974857772) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305037) (lf 1130525561388253192) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 6272631650169745866760) (lf 3211535) (lf 3211535))) (node (node (lf 30239321546787) (lf 1117018061242564708) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512069) (lf 8412724203990356328502) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1130512368456482842) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 828759097855049740) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p41304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4c03e530d81920f7c3c0930b910a203a984c7b51092204a983c06300ca39ca982c1bf04794c0e0e28208a603180c97e5293812a1c0494952ff8e1a1c1c37f86bf0d660c1c1c08356a5fb0e2c1f152fb80c6081c93f81bf1d0e0a7c11e52f98e02122c24792f79d5e47e47554193812e064a97ad1f91df54b26082810d254237ca6c6ce372592363470e52f380f200040a551d580964752978c0f5090a0ada977d2851bf14bb63ba92dd912e1f4a96bc0490101363695a9287054601ac38086ff05da0d7c10a80d501c606ec0d9802f038e10ec70c8e151c564b5c12082431b194b26151806b2592071c96e8e1ca5cf4b9c06452eb910a1e32974c8850f014b9e3c191eb02954b9606487810eaa1e340a842b781921e1415b87d78eb61f5a96dd2d91c0e06b46e052d9834a06a46f252d3800a0f7a968c08f012237ca966c0f501e235ea964c2a3012a4b240358e370e1a1c2437f86bf0d7a09d496c92db06b60d7c1b082ed05fa4b34073928525a249e409292d31d16374c7508df9051a0694047847d012a1af435d806124fa03d40788ecd1ace011c24984950162479423383a4a5a73a849698e44a4f3025493c52d384823a2a3c4c8950f114b4637f82a306be0bb4969804725a14b6e96c870d0e120a8c04a92c904ea01ac0678e0d25b6085417692cf25c7011c05652dba5b63862953c061254d4b860b28080a5b738dc151809525924b6496d81b3036e06ec0d180e30e1a1c2413a806b04824b7497080950e0203d496b8e2f252638aa970c28d01224b843e8874f0efa374c768806109220322970c28d05694b7e151806b25bb0bb410a52db854601ac10a82ed1d154b66386870905460254964827500364b4c06780aca5af1c043218b971bda4b562a38e32a5a71c3438482a3012a4b2413a86ff06be0bb496680aca5a33914967cea1044a359a966c70d0e0e1bfc0679264a5971bfc5668ad10cd62b2a964c1cf04794b1e37f836d05da0d5a962c41d01094b0e8f982b2a5830a0c03186ff019249f43c083610eaa0d5c3d882db040d4a5694a87aca57f06940a552bd85460c1a95dc2b323e6081a95cc8950f594ade0338080a56b1c3438492b384f209f404c829f255d4ac613e92af839208f2956c89510154aae44b877ea4cf1c3438386ff24cd4aa635f86b300d201ac1839272a54f0434952c0c90f021d543c6814ca547014404a80f701594a860d9925aa53f0144056529d82ee020294dc78f253321dc3d95297829601e43c49295912a1da2943c099250d4a4e22d8436a3bb026c8ee52918eb61ed2947d1f90a314a360238080a51722ac434c89d10d14a263da80c90eb61e120c9c70103254a1e14f823883e707cc00d81faa50b1c04941c097031d4a0604b8192a4ff071410341938236064a93ec2b324f703243e888950ef949e602780aca4ef1c04246848924eb3bfc8fc8f08a4e71bfc06d80dd06bd49c637f926f819e03441af526d838e0852935c067010d49a627f813ea4cf034407e926587020d6a931c7090d761aac025804d0bf9498600e802f03e1103e026840ea4bf1cbc92ec8a70ece226644c8704a4b71c048d9c09703250d6636891b286af0d640708356a4b31bfc153868524af038c1ad52258aca48923f5c73d0cee1cda3b2c7650fd54956192923fa47e1fb2914d2290fd9494e0e881d30d8d49463689245249f48fc453524d8ade16e2925c15d060d492636986f0a48f061c0cd52458da21cc290bd2170fd9490e4449241913a1f6a3b0c88b0ec220041b1523f8ece221c37a522d894e1a7a2ddc7050b7648b444d523d824e0b5291dc84d0b711d8e428876310060d9291cc6d10de948de0e680308ffb1d9c3fe52358db21cc2919c7670ffa0d92918c36505c61ff43f2c8a90fc948be418922d913a21323eec7dd06ca1d84400522b914e48a645487d8a44f0b548f0c70523c21f72912c4d309e5488e32f8722a443080c170488391061a9a90fc4c70d3d48763cf8833911a20ca90dc6ff0dba1cda3cbc7630f2d4866417883b915220ea90bc8a9110d48563b087e905c5484e353883f111a220a905d20b0d8d48463cf920f911a1f72906c2c90582039a343c6870e45482e015802d0bc908d614f8234a4130a7411b52078b02198c1e18470a40b16dc901c88b111a213a900c6d906760b828ffc019005a0f328fec06701fa02028fdc117027147461cd91d0a3f3026c24d839b087547de09c802b03ed47d615a91f38f5a47c644a87d0a3df1bfc3a091ed86561c8a8f5c8770f1d47a6036849b23cf0fb430bc60d0c2e1b1a8f2c0d901be00c22f8c5f123c71c1442c91e1911a227a0e6c1cb039a1b1a8efc09b1afe477624e843aa3b7129407351d98afe11da422c8951089475e2bf847aa3ab019c20d8084a3a7019c07e8084882b019c20a8084a3a3026c24d84328b9317242e18722a39f35dc2a38d7ea397026c1ca91ca87f7125403683fb07260fb2207c06701fe103c04251cd80ce03fc2078082a397115c2498432a3931c141b1889b113a1ffa8e3c5670842194c2a58705107647164548898a3870a8411c51c18ca6108432451bf8de617ac8dec88910af227442b51bb8e0a1f2c43e88a0a3731af43578667236f15fc39151b58ac615328d9c6f30e5e46c644391af9152229a8d6c6d50de946ae26e84df006108760e7829d0439) (q (ReplayFast.packedGroup 6 0xc6c75f8d6724e2498c0405361a46a4d8431487011a32161c2928d2aa6c31c0468985870a4a34929a3c6d90de6222444e87ef0311495637f93471a8a1b5492a53478dfe063c19287ed11521f6437e8ebf1bf206cc1af82a30532399c9b98ea0a403063c37f9361064a1fb43fb88a9100e1f6444388af26da46b49b8920105a607943178d3aa4030c943f8888d0fd21fb445487d9031e4d1c9009373843e0b4a9b8c6ff1a8a48d49b7c6ff1a8a1c0468f85870a4e34c29b6c6ff06c20d5c18a8ebea6c31bfc60b9361182a4dae368836526d32004446888b0de94d9e118814b26cb4bac3df53638da248fa9b0c18f064a1fb445487d905a607943178c08a46748cc3f6535f911a222a3c2c7850191063e37f8b430e1a1c1c0c7832f066e0cf45788ae106f60c3c1868b410da24d7c996d32d05a94d7e0958a2a831f24643808e211bda06cc0c7534f8dea134c2b2888909e620c644e8830a3e308f474647bb8f7647c4159534b8dfe4d2c198833d18c94d2e37f8c17066e2efa9a3c1890ffb0d8c3fe87eca597130c34f52c19dba122c773526583660d7a0c9c1b1032523b604b87010d5704540c84189867a0c92043c32f0e021bfc04392651c6e0a1c9608ad1158a2b3447888ed25964d3c3378acf0da218b43138ac90ca21754355925503124cc493d52679be6190c70146ab8e022b14954870b0d561af49338085009201342808ac30ae6134c8e252c1855249946c680871cce087c1118e451ace4b04933c0cf24cd4b0615487070e12475434f5265810e0aa438686ff0e0e0a9c9609264a5ff473c6a852c1854e021c15486b30dfe1af407181b703761a1496092fea62f0a041418e60a593018474c92c9035a0542043c2a9010e4cfc15392a30d661bfc35e8e1100d60bb41af821b03764b063108518a5471bfc0db82ef06bd4a8607b92d283f70454950408783f605f4043458b8dfe4b0205ec6ff06260c441ab408783f602f4153934b00ce1bfc040808701a618b434241fb8b1602f4943933103f6006495092d11c2a47d41118d5483f702f415386ff03f64a8c960c35f061a0d6a951c2a70d661bfc35e80e3036e06ec34286130a31496e03481b726bd07ee943925b25424b4405e82a72662162c14180631c2a47d49a686fd03f60c7c1b08627056f1bfc342847d056d47d6153828300c61bfc0e292c108fa1a142ff91f52605496e05e82a72662162c14181fd00c64a1c38086ff00560094016925b01c61a1421d85ff03664b440f8934d1c2a1c045628acd24f6108c98b525b805a009401580bd054e4cc42c5828303fa018c94387010dfe0d6c1b081f1269a2b1456688f124fa11f42118685087617fc98b8e948b1702f415387010dfe068c1af82ef25064caa05ec2a9254602f49a381a324b600b404b87010b1638dc94387070e1238543218e2b0876124c34f534780ce068c9a38019265605c49afc2ef02c54d1e03393468b174a8c3808b97159a087c0c4858aa68f4cac0b882ef24e202022c5c32f267102f695180bd03460a0c03192870e021bfc9a38b97159a2ebc111934d0312162c6af8d51038a496c118802b003200b408281150f7e07d48ef8d4b110a17ec6bb87531ade0e1c0218012a68f4a8c0d18e37050607f403192870e021aec3598e150c864d7c995925b005600640f8934d268d4cae9958dc4a6bf38dc94392a31c2a190c0d181fd0d761acc0c99361035238cc6aa851704464d7a9b0c1fd0e021aec3598d511c06088c8fc935f8c4a4b2a9a3d2cb0bfe4b7631291f9262d4a8e96e821f04460aa448a87011aaa4d2c70681771b624a8c0f88d8b004e00ac0c89346a5bb38dc0fe87010d761acc9658acd0c4a4b748fc935d8c8638aa9acc23101924aac3de5357912a1eea978c0f701012cf603380ff083602223aac7011d2a47e4749474f80c60a1c06487810eaa1ec43be874f0fa24d5a48ad33f00c638dc1438d8d0e021aec35992f12662355411193591c5647e43128e27091e180c48a8b3d26b63854117927aa6b3018c1438093091603243be87810e9e1d543e887b126b238549adc099053e08e411e823f037e4b029acc063050e4d5e37f927f05b60d5c1b082b8a6ab018c93f820d0c063a4a974d2e924fd4d4e44287b0a6a30434972534f8c564b2a9a6c21f04463562978c06700c60a1c37f934b0102033c06880f701fe0d6c95a8d8b1c5e0d84943808d25e2090c70a534b8032011c02492a12693362c6d89347832a37b29a2c17101014d0e442876ca6831c046bb91f91ae54c9e0318223264d4cfe6c68e10a67b01840a6533b8e02122c2478e7723f239ca972c06125c94ce61699337a4520c9299ac8a90fd94cce1ca847aa66303c46aa532f85a64cb692186f2a5bb4a1c70a4775a5ba1dd2995c1a51bd94ca63de92dda5ba0ad2993c03500f14c963ed82d2a64739dc3018ef2a643225c3ba527ba4f60ad298fc7011be2380c30191f91bfd47163538705238a21fa92ed25d0e61229e92e92448ecf1d9c4538730a63b3bdc28b8f0ca637225c3de52e9a5d21ec298cc06326054c5e73b8d77260603c48fa53158efa22543b9531380a602c2971c0ed04960ad2969c09525c54a4e24992928f5b122c2478ef28ebf2054064875f0f0d1d6e3d687b50e9e1d6c3b4881325a54c463c080c8a61f03243be87810e9e1d543b4880f25a7) (ReplayFast.packedGroup 6 0x4e1c5725377a6ee1ed2572c6ff066e2b929c3c22304423adc72d9399251f0c8474c47b385ba0a3c086808f0346017c2848e27251e38bc0a8878f10ee1ecc9e182230d363862947c1a301e6120497241bd865e051419f858503792ff61988bfc97731c0437f8bb9067a314293bc05f044200dc03c51f1a6861f5272ec0e101aa06fc0e291f09b97142476d48118bfe1a121a2ce9d2732397219fc345036a064c9ce93cb10220cfc248929724ed204638086b30d7a0244049928f1d290cfe9ce8e1503264e1c9dd833f1b9606cc0d180e301c2036c06a805f0e020644015802d020a10ec0a5878f10ee1e0c40880c905160a3410b8edd1dce17fc31092fd1db54eee037933101d64eec70c53cd85160a0475253bb8302063c0798e2f1b164a4c9dd8e2aa79706d471953c98c421a1219fc33f068b0d1470853c785263a729ddc6430d1e38da19fc2db036a064c07080db0d661af419f821aa72f0fcc1ef52ef8bfe085a6e5c193068a372c9ce8dcd0302063c07180d50e024a5c6f486431bbe10ec0168190a52f038c07086ff0d57185434243458326371403783450d564cc470c46ab868a1aac1118e188d574bbc0c981a301aa1c049dd828f252e4e5c35553c381c2035493f820725e74c1470a529780be4bcc42487b5040e00340019296868b06d41a28e32a5e7017c3b7879125e54cce2489276868b0d149dd92ef032606cc35f86b303fa0c2c37f93c315c90d160c0818f036608841a29333277e3922999c0e1068a08843fc8181031e06d49dc8091038a4f043219333278e4dd472d4bfd8e021bfc19b8bfca66708843fc8181031e038c0da93b9038a024406a870b0e021c2432193c71e0a10dc21d869b26654f1e14792ef0346017c380849101921e0444287b1041e180c9e2ce2b23f2389a1a2c2210ff20d849dd8345277338549cc8e0c8ff303cc34d8e2e868b0a3c9778181031e06d40d180e301c2017c9dc88770ff20d1471993c38e564f063468e36a77706cc71052efa7764bba9dfd3991d1a038c07080d50e161c0438493750d1a1a6c77386431dba10dc999843aa77b03243be88950fa20ae29ddc1b305ba38829dcc289038a024437f87830f66032410785ff0cda1a1493b8f14a76f1bfc14c9264a76b0e1424092ab8026032495587508f8721243e14e419c823a1c957c099255d4ece17787eca73307249cc53b1839209e29d7c2951cc14eb6089925aa7570df418f53a98ff620529d3c09504be08e298ad31501914e960288263039207c29d1c77f01914e86743939f86423a929cec09914214e6e9b88366a733026412d823aa72f059c6e2539586da0c2a9c9c2c504f14b7e0e392dea723061c54a5389a6861dda9b3c6ff0fb706cc3dcc29906b5089e113888e831f1ee43ed818f264b48e4936c8891b632274992488b855a0d9a1a0c0970e020d023edc7db031d1ff619b83628fdf0a5411e418f8f720b7c6d88ded00de49b4188830d031e318c19b87fc8fb7063c16f8ded00de36c493687b92472222c4468801111222743f787db03c20774112830d02ca017c16a8ded03260b7c16d8dc506ce041c4bb8329064a4e4414593668f730b7c6d88ded00de49b4188830d031e1bfc6328d4527120b4c11283670f7220129c4c2df1bda01bc6d8926d0dfe0c446a2936d8fc61ee640388930ded089e43e87b9044d1ff699c8325044a1ff2936c1930d7e1acc0bf81fb060936c66f6938924d91aae3558db0a4db37b49c981b503664db43808a990dfe2adc7108e330b0e1cac551926d1c6d4e4e9428deca72306b40d59245271f0c949c6c8ab26f722743f7536d9bda063c9c4937b14c24e2c1b1822526d94e2e3ff889d0fde0c929c4c193270f37140b388ed1b614e164449383913a1f6c16a538180aa071c9bfc2c503e14df6415877b8ff61dea9bdc6ff24014de602a8138a6ef21243bc537581f209a41655373812a03e4134929ea6e34d7c400536f8dfa0c7a9b6c6ff156e29849b0c3372671480655b833714c128460e7829d04792586444923892bf04ac0998a8c8eb321243ac495d852e08523f4c6f30f831c14444889d11351bd643e87b8867f186c28c42df8fd2257c9a5832f031e1c3437f870705be0cf41be8ded0326371416e8e11240238340f082c5175d0b7e4b182df0fd2257c9a5832f0e1a1c04383837b06fa37b46d881931b8a0cfc6aa80fd02fa02041a0c01903210cfe083870d0fd24d2c383832f06f61bfc60b8341067e25844ae818f02ce293c0a583130f1e305443b86d10dea1f04444889d0fb61fbc169832903ba078411842df8e020b7c04b86aa85bf1fa4197934b26da4d846e081271bf20c4c16f495f8dfe284419e895e85bf1bfc16f8c17182a498e93182d485bf1fa437f833d05be4cb46a2536d9bf21bf418d52d7819e036c96b53618e1a1c1c9a3c16f06f549b6386870b0e0e49b41be52ef83263712936c68f0b9d498e3f18807112648e2900c29724d9282e90185b88fdb1bfc1b683568fd31fa40ed93388fd31fb437f92010fd2282c6f681b306be0a7c5df836d031e1c34384827516a249560f0933894171fb46fc81b325dd1fb675f87e90dfe305c19287ed1152221c91c86fd182920f644e883c8fd3495436c818f268e0c943f687f10fee22a444688070fb21fa445782d305c20794110820326c2282c69c873126de))) (q (ReplayFast.packedGroup 6 0x1a349fb93ef0a124fe69fc8ef308fe1a2c77b53f9890e12043458f02a7ef0a141478e64a7df1a3425281a7011e017c37f80c90f02221440787b127de4fdc74993f1054220429fbc4a5034e023c28b93f31cc24fd69ed8dcca7e71bfc15086130d094fc602f8e731d263aac04c82a1047a088c0df8208a7df1c0437f818f094a16cc02f833f07160f8c1ee85ff07ea1a1415093ed8b8a3a5a19fc68b067d4f6e08682dd25c94f0678a93c1051a123c047805f038a4f6c301928904463ada9d3c295274d4f0673f93c11b194f6e0c786ff05324f6c1ad53d784864f5c9f3529781361c0494b53eb8c06384294bc49302024a5c21d52c986be0bf428c52a38f1a063c37f835f05b64b246e692a31d154fa638387090d3d4f9e01980a2a7cb017c93f82231d920db475753e3a6861efa9f0c2230e9d4f7623f805f07164f729efc05f27bb0fd41ef474f8e9e49fa9edc36d1da14c4e11f9312837b06f406453cf912a209425a4df5813208f4010870d0e12026411c823d01ce07246fa52978046039a702c241010d37d607d827c9b0f0264150823d005e1c0424f843a867f017c74a8f030132284415080f3047a0fd473b81c9051e394c0648221006e06f63c0934300f9063e19f81bd01e203ac07992971bea361c70292930d1e063a6fed3bb1d561a3c77b41bd837a0cfc07180e10e0237f494b8dff23f24eec0c75297837a4a5c9ce8e5d279e38523c3c78701914f1e6f285471bbd3b9e9e3828b051a3b6c9dd8ee6a78f4e747468e9327764f1a9ecc7b31c6d4f464428752a78b1d542458e9ca5df4f1c97752758e0249d2977ce8d051a3b9a968c43b25de0e5476b4dfd9bfa4a5c0de8e5da58e38726fecdfd1c41164e39585929bfb06f472e833f273a4b449e281a300be4f1c06493d1278a39740de833f01c6038406d80d50e02063c21d92ef072a37f29ebc43d086d4f4e9ce93c2a7a30c840de939d1c29499e31381f6831f06f49ce833f031e499c70453cb8c8610aa9e3c28b278d4f262c283d70d661af428c52ef8f0222144078383005e017c1f992ef07bd4f1672e848f1c6d4f069638ed0a7771bfc9e45297837a4a5c9dd530f80be4c3a3afc75f07c14eee19f81bd1b1a4e749dcce21278637b29a8d3511b994e1e8fc8f048f5b1eb477f84871e114bd63be80c89cbb4a5c0de47f9a79a0a1474641bd9c224ee4719833f1bda4bd40de80e301c21bfc3fc86850bfe068c02f8701011e39749c39289091212349e2538781e203cc70c868f1c5d397607080d5037e071472e531f8c263aaa97ac7f90cd2088c9e08e18837b06f40db8e11051e38823fcc1bd036e1fe46f7cdef05220a4c7354def9d060a3c77347f99c6e4f2c0de81b727720cfc3fc8e7f1dc6381c6f7928ea5e74bd47824def867e381c04781a301c6038406d80d500be1c0411e802f037e072421d8e5b1e0a088401b848b251203242ff86030efa3bec44a93868ff34f2c0de81a300be12446f7931f2776023c0648781110a203c9e88e1101c24bcc3fc822304423902979c0e101aa4bca9cbc54718a11fe624881a300be023c0648781110a1ec43be88950fa21c1c38681b706fa081c16d93970e561fe4715854717f94e5e07080d51d1a3a9411c823f05691fe604784910e021bfc62887f90a8e3aba98fc33f27a637b26f7c49127960cfc0d180e301aa017c38093d7031e37c46f792d11be6499c064864323f210ec3c0931f1bfe0e0c1ca88851bfa203c9cb4def867e068c07180e101b6035402f823d274e4e6401781bf1b0e37bc046803304420324944877d0bfe180c44a8dff270f1da49c353d789224f2c0de81b70346017c04780c90f021e0c4428877101e211c9e993d11c4238ac39585470b254f5638086ff1d1a3a5439585471a394f4607180e101aa017c380841f087600bc1c18395047a3a4473093d10ea94f4e0de81b7279d4f463019396a79f0c8471053cb837a06dc19f80e101e203ac6f68e211c32362c9d393c386423852944d289041106f60de8dc4a77306f40dc8dc48f671c04245848f278906f670881bd051e0b749dc87b3277508363a7820ca7770cfc6f653b9867e37b411082231c324a7e19093b89c8b3a2c9cc8e44837b06f471051f38c863a323fcc29100be03c49de478f8482365c94f8e488e9f47cc15c41bda77638cc0de8e11067e37b43fc878f0e9e0a0c1448e191c2a4efe16292868e9f0cfc6f6808f0346038c07080d500be1bfc70e836d1c3203c43a78e370d0a17fc15c87d5110a1ec4104930325e5397611e8e148e9f3864248935b0e9e38523fcc33f1bda043404781a30446088470e8e1927721fe43f641bd867e06f49dd8e5d1bd94eee0dd8e209cbb043404781bd06c238440d186ff1c664eec11182211cba0d5c70c93b90ff30b6c3fc8289278212449724e5d8346033c070805f1cba3a9472482cb27324dd434693bf047e3a346cb8ee7051203ac2489358a77706f471983610f1e38829c3c3ed07de01f294cc6fd0631220644e88810d4d1e3e0868e1101c2017c38587010dfe1c241ab82db0f1e38ac2a387b305060a241488e191c2a38dc9d38d8b0d1e38bc23b844516111ece02f810d03464f0c3da88490f2205423c7c1a301c6038406a8701087600bc11e81511c2a1e3c144929924fd06f67088145067e1afc359832f05ba0c2c0de8ded0f66) (q (ReplayFast.packedGroup 6 0x39fc73d8e830e5604044f089e501ce0c849d7414d834e023c02f800f067e1a346f780c90f0621dc4238437029a0c84036818f13aa3c3474c81010ea927560d381870b2510de0c3818f0e021aec35986ff0c4a50dc71b860313aa3474190872b286a3a6219fc1a7001e023c02f80d901ca1a346f780c90efa22543b4833f1c9e125473d83211d2e4e6411e8e57003600ac93b8165025604e46df433f834e023c02f80c90f0621dc42381870d761acc1eb8625285a069c047805f01921e0444287b101ca03640c387010dfe05343018d1d06420cf43958e99260a083a0a6c1a7011e017ca1880c8801f10dc0a68e6b001e063c38086ff1b2216cc34685b51b960fd4a0f833e9b23061c04784a1094a127476d8e371dba180c1c593dd285e1e36406875f912e20620a6c14d086f1204242847f0d1a49d20a6c00f029a1a346f78509086d1d5604c829501cd10de346808f034e017c0648781110a203c19f8e7327b614346ed43fd813610da19fc05f07ea1d7a0a6c1a7001e023c02f84a1094a12746f780c90f022214407814d1ce6507473b414d811e069c02f80c90efe225c40c877d112a1dcc24e84a101ca03640c3814d07ea502c779932308521094321800527d5053604781a700be03243bf889710321df444a8769094a128424e8187029a3bcc9918d9108490536190808f034e017c0648781110a203c9fe93f50c064e6498793dd0442394a007c4a7030e023c02f8701067e50ac2c783fd1dc639ac76d81a900da47e476e868d1bde38dc064877d0efe1e0444a8897110a1da440c878d285e0e0c00780111e0a0fbc1f685ff0a224a246ea80770299163e380848308fe4bca1fed42b067e061c0c7868d1bde50dc708870123f2023c0d3805f01920ff43aa83210f0621dc423877f112e20640d38187011e163c9fe475587de01b404781a700be03243c18877108e1e0444287b1030e1c0437f838300220fb42ff8321041e4a249ed93fd067a01dc1108593153a39140ba8de487fb4a7c190870123f201b43bf88971032061c047818f0dfe4ff46d3872b191e50d43aa842507fa10fc748529f8efa22543b4805f000a01f4110929ea86f1c0437f8efb1dfe1cac4f083211d2650d614a8099047250ce16380e6a8570cfc0c3808f00be1c0437f80d901ca11f4a158ee31db606a48fc84a31dba37bc71b80c90efa1dfc44a88970ee61ef440c942f000a00441c7839128663a343218d21046210a4393865b08824712a19d3a70472365c11f8445014550be9e584251d1a11149d38d969e0b1c048fc8edd00be1c2c3848383000a0e1c03e8ed7044239241ff85fb00b24dcc23b83ce8b1f129c38587010dfe1c246d3872b0b1e12bc2128cc50eaa4e9c23b4da79e0a3a6421293a7088a369aa15c33f00be061ca15847d011e069c6f780c92862393c3c18877108e50bc0d3847d27b6164c2888de4a8630c849fe542f834e11f4a16ce7f0b263a0a727c1870e021bfc77d8e731dfe1cac1908e932732393c1108b2ca857069c23e80e501b2023c24f84a31de639cc14780c90efa1dfc44a88970ee620649918425000a0c849f5ce93274e08e46ce823f01454c8e2228d9d274e3c261908e929b23017c002832100fa3a4c11093991c9d0cfe047805f09020fd419f868d1bde3c2477181a91b213c2619f868d1bde0fd4240808f00be069c6c8c0c90f022214407875e902b39849d38d908ebf0f5c1ee83e107060e2ca1193231e110cfe1fa8481011e017c19f8ee31cd606a43468e371bde180c3af477b9b2e4e9c746433f8902023c02f81a7067e37bc0648781110a203c1fa848100be0f8419093eb27f90cfe24f81a701ca03641fa8481011e017ca1480c905160a3c19f8e6107164e9c11c83dd1b2208fc40a84450ef64f9aa14c05f0f02221440783dd284f069c047838b06420cfa98fc68b1c6d08360c7805f0dfe0a9c1ad835f0d0a0d8416d85ff0c264c7c73982230419509600283dca8130fd4240805f28120a9ca0f83dd07060e2ca118edca657060437f932b1c42508617e835ea7db4e7438086ff27da16caa04c4810dfe1a142ff94209cdf123c1eb87010dfe063c2d9805f1cde0e0c1c59423264650241f054238e0210ee04d843a9cdf123c38086ff031e16cc02f83e30c0639baa10c3e1283f202c44a8825097150761fa805f2831506e0648781110a203c1fa941987160f72a0bc28705223992a0ac49709423bda6d2cda5274e3a5a6d5ce9d274e36aa9fdc6ff090a4fec93a541381361c0421d8395004610dc3848297252e039c07c91d6a7770a949dd54118a12389aa07c6ff27f54c7698e8de2a81b017c2ff928904464c7a9edc1a7011e4f6aa05c4a1094a3bfaa04c3f50b8a3c0aa03c729238950162e28f10a807125c2528f10a803142474953ffa73a017c1c593ff031e017c38086ff0b660f741fa93eca7ff125c74b83f507b949a62848e729cdf171473d4db581321dfc44b87510efa22543b4808f00be08f400d802b037e072471d8037044a004c03c807d021205941f98db524d239ba9fac293011e069c02f80c90f0222144078e951cc24ffc749851727e94ffe02f9300a7fb1e0444287b10efa22543b48e9d01322844741832f1bde063c02f8345052a08840e09277047a081c0b2802100560b6c16e81631bd14fbe37f84a527de4fee15286aaa7df) (ReplayFast.packedGroup 6 0x22143b4880f0e9e0c847358223284a01f23a7c00f273d0e3e007838f0e9e4fdc1418e6a8e9f0e3c15b83f5011e017c37f80c90722361c15088111b210e46047805f01921e0444287b10efa22543e887691cc23a34111807d0006081c19882b8871f003c7528e871b0e0e3a15bc4a7001e1c1c384869f056e03940c786ff094a0e446df942125b10e4625282b701ca0f5c0c786b30dfe1af4964849f001e023c02f8391279a03243c08885101e0fd402f942928323b721c8c49f056e4e741fa8390856f129c00787070e120adc34f466fa82e38da15bc0e5001e063c02f86ff094a0adc06181a91b7e39fc75b835b06be088c1b082db05761d3c74c42bb81ca036411e8239037e08fc95d42b7801e0adc11682bb262e0f861448e6485770adc0c786ff01ca0f841af82db06b6127c047805f01921e0444287b105764f9473b42bb811e017ca0d42b781ca063c37f83e106b60d8424f80d907ea003c047805f0cde08f411c81c9047e0adc40582831c7600dc112807d0eda22143ea82ba90170394007805f1cca3abc720838b006e088403e8769112a202c1ee42b781ca03640c786ff06b60d843378239047e127c02f80c90f02221440787b110360adc93e85ff04464f7473b481b831e1bfc072835f05b603647328e4104424bea337c05f1d0e3984141822327790f8624f80e501b20fd4007808f00be19bc1f0823d03920e3c7358ea51c920a0c111803703790e3e1fa800f011e017c9fb838e8cdf127c06980d907ea003c047805f279a03243be8895104a12d4a14843d1cd63b747528445087e088c93d8d9726263b5a1f0c49f0723003c047805f1d0e3a34142838fa8520322007c187031e1c0437f82a9001e01ac14b838f08fa0e4440d8dfd266638dc24583e10202039c4f2866f13b1206e1c8847d052e0f5c243848d07c24a5c34787ac87c31c0437f8f0d1e06504c2d9439188fa1c0437f8481090a11fc2c792750b664eeca098ef2871f003c14b818f07220e3c0078297273a01ac1548187031e1c041f0881b1bfa38dc70a8e2f02024a5c073935d13b1206e71784951c4d110677084951db50f861c7800f052e4e74047818f0dfe206c1af92c705b60bf41f089d51c6e372c08693c908824fb414692e487c3206c007818f0dfe0a5c1af82fd071e4e740c3808f00be0f8471b93c90882125c24e8e971e060a346d3475f8ebe03226e5c81b001e063c37f829706be0bf41c7939d030e023c02f8de31b9a4a5c1468ddf1b4f0324221875f8ebe1dfa1f0c3d70d661af41f0481b871e003c14b939d030e023c0c7805f10361a3497780c90efe225c40c8da71ca6023c02f800f273a1a349778e4490370e3c007939d011e017c40d8dcb25de03247278ee1092e3b8a727c77f112e20641c7800f273a061c0478e95251e125c24e940308863c0a6e5c4a509323c3240dc38f001e0a5c9ce8187011e063c02f881b25de03243bf88971032393c6d3ce8d1dc238dc94b84431db9206e24c8ee106423a5a1c7c00f052e063c1c78391834e4caa1c7c38f1cba003a1c7c00f1b4e0e3c1c88dcb1dc50e469ce928f064250021c7c08f00be0e4400782971b4e3b9c064877f112e20649ce81870e021bfc346881b1d1a38dc76d91f9071e3b72729c00f273a063c38086ff251e16cca0983211cad369e1c8800f052e4e740358187011e017c380868d25de03243bf88971032206c7468e3708863b7404d92d090374f4c0074391801e39741c8472789463b12221c38b279511069e08e9887c3129428c439187c20e440d38dbf09423b6a1c8c3e1001e4e746d392ef030e023c02f87010dfe03243bf88971032206c7468edb1c6e47e42508edd1dc60e3e321942f1a4210a41c783910e4e110422191c49037003c9ce8da725de023c02f80c90f0621dc42383e1030e50c42c983211d32128474943e19b4e003c0c3808f00be0fd472981a7034a36fc71b8dd5093a3b741c5942f1036221440783e09ca7003c9ce8da725de061c047805f0192394c3bf889710323b347718e37093a3b741c5942e9d9b003c9ce8da725de023c02f80c91ca60c8474ad39d1d32127472bc781110a203c9ce93ff1d29394e1fa8da7001e023c02f80c90f0222144078e4f27920f861f08ebe9c9f023c02f8e4581920c843c18877108e061c2c993fc87c30a5c03582f3043617fc1f04da7801e4e7425284a31b7e369c6f2cf091db536fe0d381a91dc5369e047805f1b7e03246d38de505163afa6f2c00f273a369c7454dbf9b4e127c1fa94291d7d369e25184a5001e0a5c03586b30d7a19e410d82f30a3136463c08885101e4f749ef94271db927863218e8a93ab1a3c7664437831e1bfc21b400f831e1bfc007843785320d6c1b68e1c867f0a2493f414d8e0202648f989d8801f003c0a6869b1dc105360078187031e053419f868d28221c0423e86ff031e16cc2479404867f11f4380868d26663c54247848b270e50da0a6c1a7001e023c02f814d067e1a346f780c90f02221440784371cde49a40a6800f067e069c047805f031e1a346f780c90f02221440784371cde1c0437f85b30b0a4f6c2e2931c886f1c0437f818f280a16ca19fc1870e021aec35986ff01b2039424b84a1094a1274a0194151cf63c0c31286031a323474321833727ea312c1628238829b003c0c3818f0e021bfc19f868d029a)))) (q (q (ReplayFast.packedGroup 6 0x31c9ea420d82da02020c7c5471da105369b393b706da0c1a007c18f250a003c6f640c79d3a180c73040c5a55a1da205ec0c9279e1df2007c00f01e2386421b800f01e2386400780f101d603cc34d8eb31dc20c846d2400f830e063c00780bd08fa031c15d80c51c6e36341c383e1091e4cec3b693c504461102062c68b001e083405e82bb029a11f40628187011e1c04759940f1cf6088c8fa822f16510536334847d031e053498f82b685770aec19080bd07221c049608e3723f2123c71343918d160e4415d444397fa2ee215dc0bd05764f621f0c0bd041a1c04788848f0916389c8fc8f02870f4be475d42bb817a385423e8d8727e64fe20a6ceb31d0e0a846fa40bd801e061c05e814d070e38dc6c6866f05760f84220c05f00de1c0435d86b30dfe2cb4594866b045e190c96e8b268577003c0a680bd041a063c15b82bb0eda385215dc20d017a053415b800f070e3634337808f00be125c15d80c9035238ca15dc18f0dfe0534072835f05b60d6c1b0820d017a0adc24a8497001e0e1c6c6866f0f02221495182bb0e4e39ca15dc05f04460aea15bce97053e0ada1c3c14d017a08340c786ff054e0d7c1c3828108821a2c16d808f1cf60bf46f1810d034a4b92220c0bd070e0a040c786ff029a0a9c1af82db06b60d84214c05f27c10e1e0a682a7017a083434582b7831e1bfc1af82db06b60d8402f8e9701322844943823d1cf608fc0df822305064aea0a6c0bd041a003c0c3808f00be1c0420082b7273a1fe4064877f112e1ef440c83870882110c1908ee11c6e3b6c8fc8edd029a190c9e58429002210f4118823f0486365c07d80b2888711041c3820d0802023c02f80bd001e0adc9ce87f901921dfc44b88190efa22543b981870e02163c7708e3708863b7404d929309264f5c6cb458f8642110615b939d1d160adc9ce8e8d080202f400787f9030e1c34383844117fa0df45dc4441a73a023c16d82f326a10e1e10682b70dfe0a942208321070e3b82220c2a5273a1bfc74b838789321aaa15bc20d080202f40c3808f00be1c0415b8def01921dfc3c08897110a20643d8858f08820c847708edb1cd638dc8fc82231dba4c0c9e585ff070e0fec76b44418b1e0834200808f00be0adc6f780c90f0621dc423877f112e20643be88950ed202f40078187031e1c043a78ee11db611047358e8d23f237d41118edd01a21e3c1fd8ed700720e1c03e842507de10f426785090b6a1634771478f813217fc3c7474f8b1e1004047805f056e37bc064878310ee211c0c387d11d0649a43a747d18802023c02f82b71bde03243be88950fa202f40c387010dfe088c59683370571163e200808f00be0adc6f780c90f0222143d880bd0b1e0c847358e370446180c981458f856e37bc20080bd011e017c2c78e6b1d1a38dc11180990c061e3e94481bf047608fc93d458f830e003c10682b727d21004047805f1bde03243c18877108e1e04442880f017a163c7418e610e4e39bc3a7c5931cfd1c9e07284931b6a0e2c73b458f830e0adc35986bb07ae1894200808f00be37bc0648781110a1ec43be88950fa202f4111858f013249ec15c823f17fa08ec16d81bf040d163e1eb87010dfe3a749aa8603067a3472200c1a71c410ade15b868b072308341908ee0856f1a2c05e820d1cf63a5c770828f01320a8411e8239034e06fc11f8390817b08340078187031e1c0437f8eb30b1e0adc75d8d8d1cca1d3c7558727092a1db474386431a422ca41108ea10802322c03b8a99017a4c9468f476d853e37d23a7cd8d1cca3aec38687010d761acc38483d70c06189468c8b2704421d3c1168643045e3abc5ca929304f11d3e743829f1c81163e007808f00be3a940d382b71d760a4c064878310ee211c2c78eab1d4a3aec0d381870a12164c75b458f801e3a940d3808f00be0adc75d829301921e04442880f041a061c2c7939d2741163e75d8eb30e9e125c73742b7801e08343458eb2841b003c38082b708fa031c240848508fe163c93a93fb041a1db48fc8edd06424fba3b6c485090211fc93a8edb1de6361c9e147278e024bda15bc4a7001e1c1c38482b70d3d0f86111933e8723023c02f80c90f0222143d88187044649f410382db17f90ade15b818f0dfe0e44153835f07c2503c176872687c3003c1f0876d041a4c5c14193f31ce51db60c786ff054e0d7c16d808f00be12942518e731df6088c14181a926b603249748e9287c33aac25193f3277608341f08e8687230adc1c8939d281e128c6f24391856e0e440d381a51b7e3b6c28b8dd487230adc3b6880b001e023c02f86ff07223b6c73593f304460a0c74681c5281a1a1406b80d124f608fc121878e87230c84007808f00be0adc3b6828501921e0444287b110162044749839100da184c1f783f707da0e4c74848118dfe0a849f986850bfe4fc2405c187011e017c06c80e5094a128c6df8e731db60a3c11180c90efa1e0444a88850fa21ec493d82b9047e2ff411c82db24fe3a4a3b6c00f1d56128c9f993a0856f129c00787070e120adc34f474f87ae1acc35d86250e021bfc7528e651d763adc1c7c72b0c06347215bc2b707ea061c38086ff0cd20e3c19782a70d0a18b43158c8f06b232321c7c2b7281e063c38086ff071e069c6df85b30b6a50221c7c3f5001e023c02f838f279a03243be8781112a) (q (ReplayFast.packedGroup 6 0x4c9a1f2c32b04e90ed6333827486ff3f940ca902686830d0488e417381ee05ca1bbc31522250d068808193864242e20c7c04701ee019c970416d8b6613842ae41558e261c841bc414d86fe1c541bb4081818e1afc359808103260532040c0c70dfe02041ab93bf0102063c0b68155018e1fb43808bf90886011c939927116521a341a08d19040638421a0c6bb0d66110431241559bda031c14c86ff010205520b6c0c705321bfc040835f02da0aea0c7c0c701021fb434689e11c6d05b69a4817925ad05561af81bb0fda063a040c0c70d7e1acc0b692a9060e0d0407e815501321fbc00d815d010105561a080c70d661afc0b6830702aa03f420c415581fa031c35986bf060e4aa496980c7036e0a6407e809501ce011c35f86bb0d7a09a4978808503b2055401880af07ca0ed41d24419a5524d24106c04904190d06221816d818e0a6437f836d06b6035406d80cf02da031c14c86ff06da0d6c06780db01aa4ecc38586bf0d761c2435e82bb0682011c9469375010a05dc0ec8125006202bc1da84c108e10d0606382990dfe0db41ad80cf06820b2a0b6d3a70fde006c15d816d01010d06386870904f6012c8fe816d82ee4d22063c5431d92150c75f80c70a2e150c221841903021afc3598193060a0b7c383870d06f2025c380816d03220d04033802b042a03449624419818e0d04033870b0e12152406780850832104c238463780261d643da4549a50a031a2a1c0c7057605f41a080670102033c9424443801e359a0b6c16d0885145e06382bb00ce03f41a092c482db10846e9816d05ba399a0b6c16d176912663198316818f031c6f643e1838e0a940358615042d031e71093d3018e37b21c7c09923850e1e02691cc818f031c710434585421a1215bc067009602120b6c6ff066e2f8a063ce2b056e038406a87070e1a031c1be816d0d7e1acc1a281b906164f0c11c838704c6384470c8e371b8a383416e821f15ca110c2a185490dfe0f849a54345868a4f0a15bce2b018e05b49fb81a7011e003c38086ff278638641a2838f1c22355471b804701ee0adc03187b30132039424b82391c5e08fc13180f51c1a087c93d43e18c8218dca038bc2871f4fdc0d3808f1c2238dc3d98d8b00c603b406493db0f0237144428517101e4c047134345818e0d141f082ba868b0e1c06e80d1057638cc2a383452692012494e438781321c3438492b1047106fe24b869e82db38ac06393c301320a8411e802100361bfc0b680cf01c61a141f382ba82db1c243868099054208e411e81c904fa06fc010801b02da129407380f7057505b670c82bb01ee039c24c84a3260e384404781a727ee05b43c088850f621c1c386837d0d7e1acc1c7830b0886151c1c38e5b043e081a1c7ce330a8e0e3c1a2458f808e0f9e3168084856f16cc03382b687c34b5402380670e0e1c341be86bf0d660d14221830b071f05c497843458e1a1afc359870706060de422142b78a4e148c0414173847e4b4a0b6ce2f08fe032407a8e18818f37b4710816d018e038406a82bb27861aac11e40c79c421a6c715868d0d661afc0b9830b056e4e9c0638e1105ba0c846e640c78642031a15bc6b30d76189471b8e110e121c2c23b87290e4e163a0b9c16d0d1a038406a870d0d7e1acc38381b9071e0c840b9823d068a0c0c1bd92d5088505ce15b8e9882db003c9dc8099052a08f40b68d510d564ee404c8295047a0084007816d1aa203f4073868d1c1237c47018dfb274e1c2c35f86bb0d661bfc38486251bfe180c0b9830b1b820b742c78c1308ee1cac24b8e0682e705b40078d512772026414a823d068a37e20b6d3b901320a5411e800f02e635ac35593b9045a05cc3bd93991c9200f473580630d1a4b0471b8edd011e026414a823d037e3b6c1c5860302da375408680130ea2225c40692fc82db1acc0078d6b2772026414a823d005600849d386bf02d905ce047868d2772026414a823d004208e411f93a72732069c0b9843707ce0f82355c0fd0042006c220c40901090f8600783e11aed10de080849501cd0f9e9dc8099052a08f40108173003603f407383e701090f860078d830916357403183e0868b03f421b4173834e023c3468def2772026414a823d00424e9c35f86b30f5a05cc18584410cde0d1473b8ddf1e06368407793da868b1c2438593a708ee026414a8239047e08f435986bb0c4a4c1c0df822d068a1aac70887298e121c2c23b86ff05ba378c6c28ddb088a180c19e8cda8d574e9c11686ff0b1e1c9c40a86ab1cf5163e380858f17ed1c9e37f86031dee3674355c44517be19ac5f1458f981e10845ee4345811e37a47888dab068a3bfc086858e8883023c0d386b30d7a14640b9c6b30d1a1eb498393b901320a5411e802b004208e411f93a727321afc0b9866f088205b607e84370606058c0b693488cdf040424b80e682e71a349dc8099052a08f41c780fd02e50e3e35986bb0c4a003c38086ff1aba360c6b992ff071e35fa2c7c38b007a111407780a300264f443bb4441801e0f846bb41738056008435f86b3086e0c0c0b98162886f008400d934487c3003c6ae8d7b1ab23524147803d088a03bc1c8d31501450e1e2a393c705ba39fa063ce9d0e021aec35986ff1d2618940638bf71826303c2a485430e52190431b91c48577003c6aa42b79d3a1aec3598e930c4a) (ReplayFast.packedGroup 6 0x353c11f82310f7e4bac13b90a09abb011c14c8289038a018c1b682cb010a08fc6ae82309ac706948494d5d8f8a20ac1f78047015e10f42609093225e069425a8d5d090606ec8984d5f847e08c26aec0670122025495080e7047e11f49ac4d5981fa3dd26aac5630eb90a6e14d82ca82e3019c0b8887a9aa344bc24191309a9f4a847ba46958d3a1a543914d4b81ca133a6a4c7410e6d34660dd8354977316043914b278dfa14f2572c299037619ba3e8c1bb0fa128461c283dc93c30e5c1e842ff85fe0be436347d1854e476a209c41324d51ef601781f68df307340fb4697a67a47ac3ab4409892a133a1a0c6970d221c8a138c27104de1c8a19fc36f063d063e01783ce800b214c3c38769275201f400283dc8193442488080c9217105ce0bb92b6821334641aa40c9a1f20d04064821f044604247158e291eea43ac889804b06fe05dc37c41098446087c0e28063050202447ba90eb222603dc023880b010a05dc0b887b50fa210248139093225e44848948109034a03d402193b4819343e40e2817301e203247f2824312b903260b980f121f207141408091031e05940649027177208fc1208a1121d503260318109006a059c84985110a1a44a489881a90191063e0b990f90682352488987bd21260cfc16d817b031e43ac00789e101a2033c0788a11047e2c9c57249e19c52014450880af028609c4137858113c21c8a6a4c173031e43ac02880f121f20714031828101220d0481384190ed24ae49ab820704620b6c11f8183015a214c06880cf01f60d7c8978485090644cc399913093ab4d0c03e464189460dde1c983ec831f03c4140824113a905ce87c81c5050202440b98165031e3f9412180ed046219043df836126a6081c16d8376831f05cc0c78f749a330a9c39a417382e603b47f2817301ea02e487c8f75225e34643da90ea9a330714140824104621efc88992eb101605dc0b88bdda04e2f748494c0f847e02b25fec6e50e692f76084933c82e743e40e28281012205cc7f28f75048608c432087bf06c24d4c10382db06fe2f741bb4be3834a09de086933c84e709dc38f827297bb05dc8894173a1f207147ba817312b92f0e1c983ff07a12ee60e2895d850225725cad1e30bdd0cfe19f929b10191fb62fd83d08df321f43f681390bea046436382f10df20c6a593c36106a92b961408091056619043ea8003268601e254cc39307a128460278143027202b405a802b01f6481c0fc49e186de0c6439d835693ab070c01b823127c601e24aed329046124563828399900a0d921cbc399072e1b1a454c73f0dca167439a48a585c2228e3f287d89143012495b489f8642447244ec0fb01590c26376830a8327064c88e430186021ae4184489ba6120f7a44bc10d02a119061408640872302341c8489580c64a22446c06d23cd10a614184288eb701943ad4885873647a22c9c4910b25220e14793da90ff0aa448a487d80aa47da2c7c0670b1d0f9e03383e690f703f4946443780da10da43cc08d27cd21de02a81f090e71c048ef486d801e473a03ec05f00f901e602f807880f7017c03d407f80be01fa103c063040d028e04680a28463024411843df80ca0f7a213c093084d0f7603283dc87c701941f1420b80c6082a107c063041d0826031820882a301840a8414f80c2053a0a5c0610295109604984248857024c215420d80d20832433c88d11051e56446879490b3223442c4815913a205240fc89d103d1e7644e879c8ea722143a947a9910a1ea2429c89525e91d3644a874c900f22544394805900e20123fbc8070fed1f8e40387e28f9f201c3e747a3900e1e8a3ccc8070f31214642988509083214c420483790a620da411c85310451e8642987a090cb21f4436486190fa2192410c87d1041205e43e881690b721f442d46a791521a9a425c8a910cd212645488608ff71fec43d48478ff6212a415c7fb105520b642488788f5721243d544d790ee135a40dc877108d1d4644b87508f4f225c3d34705914a1c1240cc8a30e09205644d870490232284382475d913e1c12353c87f0d4d135e41684d680271d7400947578eae004a3a9c75300251d463a880128e9b1d34009480f853e08f219fc063067d20360868061257d202e07b8047256d1fe6035895c8fd71bfc3f547ef8132482211ac09904691fb602a91fa8fa3016420a4433813610ca05ac095016902c604a80b0842b01ac10a4435813610d221cc09b087108660358218842f01ac10b421b80d6086a11ec099047908de04c82368473026411c423b813208ea39bc6ff0e6d1cd637f87348e731bfc39c45598e0215622adc7010ab51576380855c8aaf1c042ab43ed80da0fb20b1c06902c5020e03380828113019c04440af812a02ba056c095015902ce04a80b28bfb1b2c2fe45018d9a1402042c0670109063604b818c8323025c0c8455f8e02157a040c41f01011f2e00793408f7b05bc9d647bb8096474a3dac0ff23a90876035821c8f67003c6c147b1801e35fa3d6c00f1af51e3e0078d768f07003c6b94781801e35ba3bfc00f1ac51df60078d5e8ef7003c6ae476d801e35623acc00f1a9d1d3e0078d4a8e53003c6a44727801e3542355c73f0e4519063dd82308a93198c39140c9891a0324944877d0efe225444b87690ea201f41ec80128a87095c28bc7df088321f43e5441981e2))) (q (ReplayFast.packedGroup 6 0x44327efc095012e3f7c85951bd828a46f28e1c02501aa058c0ba91c50a261434898814512aa44243a49021065e0cf439c89e4a0431b548e14fdfa04206547ef510992aa0514884896ea39f1d9417151cd87163a928e2c1872015470e17186f10ecb1d9444951bd830e0c9490a87f0a34b009400b8140a2b319544b151578ad2489a8a4c025002e1b340a051338b0e1532898c09b012e44a6270855ca23b00cc03d938910f1442636a8331246143ae19582c5070138ce719875ca17339ec27850a98e420e02850c6570fd1402e04b90b0a0130a740e782169ebb0a5c7864f4d96322c1c1d68af684a3490440a825105b13c5632a822f11324cd41914f1183aa075c3634f0d838e085a215c48707160f8c3c6842a8e9b018c0e0874c9ae70e4c6b94f0989160e2c30183e29e0b10d421d8f038af6383277fc0930912214a77dc28f035e4c4277bc0ed1e353bce07880f322913b9e0d9818c9dc71b5c3974ee1a0d20fdc8314edd8096020a76dd1bd0de5269e2ea85ee93033b6c4c083af134d3b6e1d883ab13193b5e222843f1f7d3b461d6842123493b363e091ac9d9320cc4354ec589461cd275fc283050e412a75dc509073e1cd430e83ec9d6f151c2124eb380aa04fa757c85110313aae04c829f01cd3a963a8876a9d4301849524e9d8bf607da74cc73f0e690b0e161832b0cce02a413c4e978bfa198c33280b49d2b092c3ba80a29d0f126c7434e9383660a7c1aa4e218ad638842db4e918a36148c1e64e8d81f202c26f2d20f1001281619e91ad23621cc24f5c5d30bd522b642888ac937f1d1439141438afa1c8a09ec143003204f24adc9bf12b637924dfc7f51c0d256e4ad8a050ae615bc4df853113d53a1e1cd83ec9d071e8c0cf4e7f90b221aa1eac65d0e450f2e1e5801d07a91d0e3a187229cf720dc40c4e778b0e158c2dc4e738ca2374a737c83110ae17a435284f09cd7136c2804327866e0c9a733c3c30a01207e40f884c9ccb0574730c6ed0a313976376830494132044432864a8f8f212c3e3495b92b6282436886f31cb722249bd8e069caf0f0c2fe4e53822a0632727c7f11c93483c16a4e458b0a1562720c8330fe138ee2c3854e9c6f023c0498dc109a620fe41f8e33906613ca717c29f06b538ae44486f09c4f1d243914e21909a213c418935f09e61a8c378495b8e7a256a70cc5df0bba00c270ac4a70b7d384626d85569c1b13842ac4e07811e02441944dfd857e50ca6e0c5651b8137ee33f80e692b7372c4f5859d1bf626fc2b9808f011a06746fe879f0e724d7c37386dd12b646b45024dfd865e37ec4df8573011e0234048819d0f364cd41934dfb9b96146c4f54df9a6e20d926fac133033d37b637287389bd321944084de5811a1e84047819c9b97377c381808f0122372c1948de3a66a1e6a6efc56f011e02446edc899266a0ca26eac5a70e71374e04980911b8937362b78dcb811e02340ce4dc58baa192a6e0c4d30aa1204e14f92648013018c409930b25224c4400482089b7f024c24588529b6b00640f84dab8e3e1c842384da78af615726d2c053015d36861fe843b072a475a6cec05503ed365e6cb8f4d034e3d026cbc1a503563d721efc3df018a01f26c8c6cb03ed362e0768447007e028a6c2c03907e60f7c062807a9b07011c0574d7f803e46ca6bdc5a51aef13842ab4d678362046c0c64d638cce11e26acc6e50e6d354614c82cb06e2488a20ac0fd009a10526a7c1ab05ba052a44fc5fb08220f3a43dc4e10aee16542ab467381de00fc22580a286ff063494181230aad05c620e8084817302e488040c98ed201f205cc0c90ce605c485c80b901920dfc6b38fa90ce603a443d80b886ff0dfc7ba46738ce642e23e1c03700f919ce06490f90d360a240e28063113e19cc06781a303760a640488d5122261e141b687c28ce7227c339829922260db41ad83550d1a1cf41ce46738a1a227c6b18d4f051202440318785105a0a64889836d06b61c9439986732265353e89784810a1244a25eec167204d1f0e3e18d4e914309ac391487b82ca22821bfc16500ce21ec1bf439d8dce1cd20c9c39f073a1b1a05cd101032602e4064817181e635da05dc49507d902e685c819321f2032444f80b91eea356488940b986fe3dd48898299038a02e405d80e906da05c4165823f04621efc9758bdc9acf35647ba4d5d8cfa1cd23bcd353040d08360e09277252a081a0c9d10121f2032410681932172444c3bc8d671ac51de614481c500c635743bc91129ae70ffc1f647798ef2033c6b9836d053202443c29311105a4bac6b3835506b60b6c392880d0ce61a348544d73820244bc242868d22651de61b6829901220b2c11f82310f7e4c6c3e1934327461de46b9803310f201ec2548d778d3644ba6b9c69b0d1a4024242900a9abb444c6ae8769051207149ab8231047e03e414c836d0595357614c92771aba0db49b991509abb03e414481c50122018c9ba82cb047e1a6c346823122ae35748ac4d6f86e61c8a6b5c6e50e7e167439c44b98ee220ac25c4d5f8d321c8a106d0f90192064c10690b89ab303f40b9420d9ab208347ba4d5da63612149d14d4f9abe0b2a13bc26b015908361069113013a353a106c2771aba08341bf4d67836e0a641b682ef06a935760b8911284ef09dc8028d4f86fe05ce024817284ef35746b18289038a) (q (ReplayFast.packedGroup 6 0x2e449082e3125a15cc36a863c91ff026c04a8029002e025c7e890d7088e111486a90d909920f3231ec09b01321bc44448815089224a447f8881127a18ec31e917091ff026c04b84d109a6369c49742e38172035c01390b3125e0854479892102de035c06a809b0132025c0c390cd21ae4214863820305ba24dc869835f0cee436c321893c817344ec0b786fd05c623fc05c493385aa05ce3f18893235902e64bf892101ae032c00b8027012e085447980b921be24cc1b481f1128a049c0b991a505aa42cc3ec892f266a061c19290831e8243141128f58926723cc04d8017004e025c87789330e9645248ef892d0d9a42cc391892f030e455c32e8929127a07d421090c92186087c86851df926615cc8ef81870e0a1fdc0c4832512860cbc6b551578cbe48228a4c09b012a00a400b864f08921c8c49486cd0d9611e423b84bf07a143be36a856f1d9a193c8778fc5125943be3668e26a1bf1b542b08fc5125a160449484490fd13f16099932c8173035c013821512fe24841ba836d06e602e486f44498ca624f205cc64f0136025404c8097128a45248d28723216616044978929030e194c7e284490171437e4bf80d706da009c10a8921128a049c8d290b322ae24ba85ec6690e6d3f7e2ba85691341259e04a80170132009c0fb827a928b25147ef832112cd3f4e04a809904f209cc33291f49f9f216c3ef497f8656025404c82c512fd280609582d4922302842108ff2920f483c16948ff812a026404b891114023f3c4a291a52166160448388ff1f9b061c0508fcc9f9f009c11f801703e2437c06b8027042a02647e790ef013208847b44fcf819605cc4a24fcb867a0d62500c91102de1bf417180d7004e08541178a0106da3f3a7e2cfc51f960b747e94fcf8ac2258c93e8967024e46942c089b10cb60284741ce830e09259e04b89671fbd280611789110dfa0b8c06b8027042a08fc00b927f1f9e42f40fa8963123247cc1018627140149fe117927d8ac2258c3f386d50af626c4939c65b0fd13e16110821f1f2937ae8f082d2922305bc37e82e3047e44ec00b802703e23e1493987491bd6197448890dea4e708bc48c81e124e549d60c389a0a4e7258c85fc6d5265d3e1604a8099012e0dcc93a8f85217e3f3e04a8097048a09047e74f8586d2061c7c29273128949d61b48373047e005c01381f1217a061c86f8f8524e70c847ef4f85847e005c01381f106e60da406b8215019646940b990b312aa3e14483491183c2079c4885255845e376a904c09b012a130c23b51d593b2470e11789449fb3026c04b85970ab5251604c89451fb2065480d4fd9812a02647ec50df8132437a6f5c09b002e026401380970e461abc6c8855d1bd6276448381e1045e38f26f5c097030e37aa89dc0d701aa026c37f835f018d44de04a8099012e061c05090bd1f9e09047e650998caa26c27c2c09903c242f484c832122763e141119146a133450484c82dd226d42ce04d80970af242ca8dec87b12a90b8e0b7896505c6061c4ef91bd0af2273404d809702660b543ec91af23d2138450a855f067a470a8dec16f05c6061c904510989e6432e16a90c18fc620e285fcfcd0496432a85ec0950132025c7e490bf04864302859c4db0ab90b8e85982e324aa2472859c2e312ca035c01380972166085448e81e1210542ce11f8017004e07c2171c96501ae005c013894106560b8c19e8a15042a247485981f70cca475488450b3812a026404b827b0cca27fc0f29083a17a0b748414f4185ba3d04110908292cf47cc16e908085c70cac04a8099123a4ce40ed81e504f619944ff416fa166035c06a82e312ce05bc1af8741004a47a437281630a5a25944ef8569030e0c943fa8841237a1a8c36d854d140e161433b8734a37b259c17180d5004a058c296896501ae05bc1af91e9237a277a938c03300f105be01280d502dd48c63a08738a167259c8595209a262277a8e1c5852469259e171802501aa058c4b3852d238547ce04b90aca3872594198897c92cf0cbc171802501aa058c8e1850d0a5a144c39c8966a3871d143a08966a2130cac04a80170132009c8f790af9b2209ea4bfc66104f125e632a822f0652191c43287f292cf259419e8a149247204442d85e885c7259c8e182e3065e1584389892312f225fc8f99109067a250c8578944a3e7026c04b81872411442649091590e0a1fdc19490af845e48524bfc32f246125e6390871306f9251604c8097215d248e4b391c305c60cbc2b08713128a1b948f487370fd64424334818712fe0cc44bc897523e6248a934c8650c8d25fe04c80971242258c11790ae92cf0b8c8e191d524d225164bf8967066e25124bfc331067a25fa934c09523861c74390809904f20b8c197871324631b943468736a42b258c19e8a12a4134824270850d0abd48264f2833d12a947ee2ed86c6a3ef09ec8fac017004e07da8f9c5d70caa47ae11791db9bd2191a8eac7210e3a025404c939285c7035406b91c3216647541af91db05c51f9e0c389d885c747a42b08145102a1c143f387f7064a061c1718954a3d3026c04b91e789c2169c2af51df813624bc43d8932a3b7470c85991db028a40828edc7210e3a025404c9159272624828eac02501aa058c7ef87210e264d1a171c6d505c5474e6d887fea167035406b8355004a05be0b18fdf02de) (ReplayFast.packedGroup 6 0x14f4011801507a217cc36583cd252e4b4406f80dd01b601a4033801f0a06142c2d986c70af61c8c3c8835b06d205040bf4791804600541e885fb0c4e019c7b280df01b616cc281853d02ca008c00a83cd01ba01ac034806725ba0b6c97085551b2e1a147b3806900ce07047a1814f0f224a447bd82910c06083a970c0db003e06346d352dd803e008416852d981ba036c96c52aba5a24aaa96cc36906b94b4606f80db00ce1bfc38085b30f614aae1f7929709f613fc95583f525a2463c96bc521063d4b560f282d2a5a74e1437b52d18d9a1c8c06d80cd00ce007c00a832b015a0634964cf2b258f3c6c0ca8f56a5570fd48ef52978046005432f85f9079d4a3695d8fa687bf1f7416a40118022000c1ef518f8dfa3ce628f8f39003e0054296813e9e7314a48c791c50046005494692971e714a36946852d1189463e955852d251a4714294806d0046005446283f507ee18bc1e8918ea55714a495592c582662612955d28d00ce008c00a852d119618bc1e892ab11b94b0609f92889e7301b479c907187ea0fdc8384f3980da019c79bcf3907e23cda95fc56324b94aae1d78fa4828f05240a392aaa5770fd41fb918ea5631da495683dca553008c00a85f907a14a9633291eea54707dc94fc6650e454a7609784f6a52f18bc1e84d85870a36124b8c1e512e14a4e7e782d2a3e347c415a528f825e2402946c1650a3e1bf493f928980d2477c942d01f02ce423293fc01f002a04fa93ec0df019a197c267527580ce3de27d7c06900ce3d5416e8faea4ab21442b785b6915f20144575231820e3a8290ac2d52413483c42751c58dfa471286ac12b21a94716294851f238947ce03b8f6ca3db01b488851c580da01ac0338023002a008431783d103ee47148cc91651f56464c8a983f3044223e28e2c015004218bc0fb862b00ce1a2c34d91c523ca47547c1821f1f35479603580671f1245741129138a3bf019c7b651d5844608848a251c5804600541e8806d00d623e4480890d12260ebc89390f50c06447a8dec22322ed469600a802103ed42be38d90aea32f107404440098506002244ac28311291d6e3ad820883b31b0436281d8a2e307044eac291041120a64ea8828a2cf011c07b8082882701342095163a3ca0fb28acc4a307d9357639e8d5ca2af0a8ca1051498e661a128a1c395086544ee37387368ea71d4c3df8230905b0a1c0769310903b046426d81408ce3494c10a4427884e19c4416881c912f069444b513189c60e8c3634d7b8af610bc6bd510981ee02123fdc2310f8a1fec33850fd879201542fe50ef9bf21bda262c4c50b9d437e24f83a30869436e0c0841f0ab5212e42587d8a1af04ac0998a88a1ab04cc46550d39112215c2f450d18cee43363718734a193196c22850c789b2431637686c693df195c4f750c38e9647b284cc04924d542167e782d4a10720e480ac7e305ad402e1d78ffb8baa17a27ecc15d0dda14ac5094fd18d4644227acc6e7069648c2509c4e10aae3a1c28c49ef875a17a2277c6a509de17ba4b1c33b06c9255e02980b491ff465c7d683f3233523068ad91630c86459a0b7c97f017105562b787e8817305bc292816f02aa02e44a088a7136a0284460822f141d230604a80991ff505be0aa88ff02de27d450790b313be158c4a08655045e42cc4ef8255830e376a0b7c15511fe273412a89f50ad625040b780b90136025432f88c108ee15ec4ef81871e82283a460c4c11181255619787eb8dc61faa4a9c32f0e6d253619e8f149183250406b8027141e08bc10a8099123a23043138a070406456a460c91d133227344a08029002e026401389ff07a22302497c24b1ff5095605c815511fe0954318891d136a27344a08029002e009c4ff83d303ea0ec40f1914c84ab26d44e689f501b2032c014801704aa266247fc0b911fe402c0c3892e928b061c866492f804a005c497851f0a5a04ec8ea493787164aaa0b7c15512ca05bc4aa88ff8e8a02e406b80d5226247a4390835f06f523060fa83af03c6450a171ceaf0b71095626783cd095e0eac8c9416f804a005c04b81870a3e14b44a988c1027604b480a41558172026c171825502aa255c0b791bd12a615cc8ac81870e0a1e8c453894d01420672453c57f22ad05be8598955030e026404b90cd045e258a0aac16f01720b8c12a86d502aa42cc45389d30afa23fc32d9157213123fe859857d0fd2455c7ef48a781ae025404c8027012e15a40c390cd1fa2421412487050fee0c9416e8215218d055617180b902aa08bc04c90fc82ab09540aa89ee8fcf1c143f1893682ab271417180b902aa026c04a80970ae6455c4d8865b01423f443f38fd90ab6284c90a88a682ab02e41718255128a15dc2bf88ff045e19542b08f150e0a376c19787cf02aa49d247fc2e304aa02e44a2857f0aee26c43f388fe928b15844a2857b13a6061c4f78f418caa49524a2c0b9134a028404a8099012e3fec93f8fd0927b20dc278493783ce0b4a31ec65b2131095605c863d04aa254c85991c512a9229e2c288a684ab0b8c31e856f126e1964766415582aa02841548254926f1b542b787e901360254327865b0caa42644fd89c50b020f0c23c463d85c602e431e4921902a222437b463d8ade18f441b84eb012a009400b8133028213cc35186f11f7a0944444463d912220648d6915885c7))))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc02e868b0d363cfc7998f09261620b27dec08d01263c5c2308f3a909f303c1fa884e9d7f07041034c0f884a303c75f442580da416482591df1f7a10941f78023002a41641e883a70fda4044317869b11c2240448d89090dee15ac7df50118a4e49fa7dec42507de008c00a9059079a119c21e800700d601a402e901120823ef40d6803301d61fb481a822107b6414282cc4ff203d414634d9056884b01b4033842509fe413e79a906507ea41a2212d115209e019c1fa84251e69413e036904b884a4192823c6c50d721462000c0f104460a0c4298ea10ed2000403c504587ee3ba2815c28926310836110820c9f63092c43c938900f11f4e2bf83cc856b07ac15a87a70fa53c9e0668015015d0f6e14181c104960f6a702c0cd002a02b21edc39101460f6c3bb9353041126f601180150d9a1b2c1e8499d9c0a1df2040c0810f1d26067d884471e4d22564c0899d075a26f2003c00720562252821c51b24fd40f688a83f5222140de88f83f52245303e27f8c0ea057146c2124c0f82f649fa3cac4ff02f604ea003c007231e27c43ca89e90da64cb23cac89507de008c00a902b000e22543ca8c0f00d6019c81b8f891f4a0fc47d5869b0c4e3e6c484821f234a3e0a81bc9391129303e1f78023002a303c815c4ff2037189c1e84fbb8442454a607c3f307ea01b4035890900ee235c0bd8fe322c21a6c6074795912a10943ca80070a423eea3cac89500da019c3ca4895912a3afa807c23f06c20cb27dfc889106213da75fc06d2049225642783f3000e0fbc44a842707e60fd475f90749f77235c03b89089d7f3afc464903a9d7f01ac82482211211225642783f520561714814400b8de21a9c44340078b6a002c003884f80ce3caa003c5b5000d1e5649c8fa68b7b175432885ea800f002c003918f00ce16f4427935f0f2a05ac3c2817b1ed91e1637b88e48c0b1a4c300c6990e460dcc18f410f850601749d18785112a1d4494886050c02043c10386a7028e221c37888e49c4315548d9400b8016388449cc17b1b2d23f692082d88017001c8c7800b00d601b482290790d36416c11189388017001c1f783f3084e41d400588fd1d7e469481d4ebf80d64124110918f127340dc48d48fd80d641248c783c30bf640ec110891b11fa1bdc2b6920480170fbc1f9842720ea01ac824918f0fda40ec110800a884f037c06684cf0d1624e4035904320ee180c148848f087a03740108ebf20e60e2c2138643047a414275fc06b20861a6c82c822301e241dc148843d01ba008422d8fbf1d7e08dc828824326324ddc43c4939887a1a6c22b84671272406c75fc23f203a03c41118283056a1f4c99088791f7124e606d806b00d2017400f903f201e411c7dd80f11d7e121c0198939047e0e440c681a5215924e6035904b208e03740108237207a090c3218938a03740b481386030522123c06e80210716109c32182372035388600383ef01be0374066806d00d60084710906920ca410426783f3087a418c22b868b20ce41b4243838b0522180c2138643047a413a710c3ef231e38840b291ed07e614f427f910e9c43001c8c78e2111ca40de37b925511213f8e8cc8faf87e6464a710c5210849303e11191748fdb008c00a87ec91c347548f2400b9236388448040098012002c1f14425803e00540a0400780da1094003911091bb303c15a48c98bf646921ead0b7032a3f8a003c79107ee10941f7918f00da001c3c6911e846b1b2c1ea4007800e1e44212820180da01a484881672049001e3c883f7084a12b425983ef00da008c00a8faf1192148400383d1223d001e00383f700da447a003d2d100da01ac00390f6829f11b445040078bf617cc036806921221b2c2f3806d11ba08d411f88e100da01743b4876b0f121e9c99e814f000e0004006810710a640dc10081ea846b01b411a876911c349dc874423580da01740108789267a053c003810705ba214c8378289046a414a46ec06d003e008406190e9225a08842858503041a1b1c16d82d091930fdc21284af07de463c47288c90dee2224447888710ae21848d788e111ba14f4733c4d911d7160473348e1a426237c47086690cee23ac953c6d10e59484e36985d30c1617b411088ba91c301b403586e90c4a17442f4865111c13ede38185610ad6232c26c8501078623742f485d511c13ebe8c7817b11ca35fe37b889112b3214492648838dd218d23c8c06d084a019c7b9478d82f613fc29e4425896612bc25683f50f221d24344873d1afe220c7b184e10f1a1554212478d81ba036c036806900ce3edc28c86030dda1ba41ae8faf12b1109629f80671ef63dd41c58f090f1a10927c9c3372489220e25984ad07ea1e443a4873d0d1201a40338f631f260a447a18f6300ce3d5c06e80db00ce023c08681a511064b9416d835d1edd3e4e0338f7a9ec701ac0338f669eab1bdc32a87c09aff037c06d806b00d2019c02e80230b663e4c7aa8fb7052222dc7b1808f034a1e1c9d4843b1e123eca3c8c7911afd365e00f8015027135fe03383f107ea3dc245cc6030ce922d60d292a68f234aac1f7918f096612b41fa87910a7a0594011801507a2189c93a85a7116e01ac03480671ece3d0c7ab88b5034a220c9538f6f05221ccc7bd48b781b635fa45ac093011e22e445a88b71b82180430284d324251e460338f79231e) (q (ReplayFast.packedGroup 6 0x37c06e80db019a133c345845b1ef6123c78c88b71ee615541ad82f10e691736348802301be508c06685cb099e11641a045cb8b961732470c0671ec20e1449c848f0d163dea019c20108321e546df88b902ca001c033803311c2121c1c58f711273041c035806700ba010c7b38f6b1ede0a0c0d58d4f05ba4b9c3c58ef70ea235bc0e08f69274a3d92470c0671ee900ce20c80671eea09dc2c5820108321e546df8165000e041c06e80db00ce0e2c01987150e361c841b488e1181e3d84021835505b624e4132878b101b20347ab426580d6019c02e875104ca3e1c0e281c31ef93e1e03580671f0e07047bf426581ba008413282369ec3019c7b848e181b6007c0c688e0884b07c42fe403384ee162c20c8795000e0fbc06f80cd00ce109401984cf24fa11e42bd8f27916e4b1a78cc06700d63d9c7b58f571dee0a0c0d292308067162c2e585330682019c38b86cb1ada11e4019442587de3c640338d5308493c6606f80cd00ce133c2348d530681162e06e80db0b16031a2e6c5cd0e4536fe047808d01b6019c00f8dbf031a3c626dfc08f012603340338015181e02bc22d8f608f2b10643ca491f901e0df245cc4190d361e5220cc1650402001c1f783f31e4e22e413684190d36441220cc06b04da43d408380df019a0174078841905061da43c488dd224a1714267868b08b6449c8908c0f1b7e069485a48b99e4e08041f98007006a05941f7806b117243d47eb88c91fc603ac86e843d0d3643c41128fb091733c9c34d8f270402001c45c83ef1fc6115c0b2891f1fb53f8e06f80cd00460054267853307993f6e01a81071fb640ec46490e0923f00d408384190ed2247c7f288c901260e2c3a68fd4923f041c20c87690f12353c01a801f2076065446490e51dce42aa45cc20107e6001c13b8165020e441437e841904460a0c3b48789100e246c46e8d4f24a2449488d891f0e66449c24788b89e4f0804003827702ca4034752c3ef07e60fd47f18035020e01b4035903721f63a947f388c9207643b2752cea5119243b2752c06b21f600d4007805d03823c9c23784611f7a44bc885809307163a9420c503b8382088404680eb24ee1da43c492b90e9a4cf41ec80c304114036003820107ea0fcc01a8165020e0fbc036806b00ba008c00a903721f613ec70287ed079a3f9c876845d011a03ac93b81c1239a44ba7f1c9bd1dd93ede2b785be9e5322dc470c067258d1a4e39e872284ef001c093928900ce3db447080f101d608041fa83f304ee45ec8ba826d1ffd09de34d88e101d608041fa806708860fbc066806d002a3f8c76590071c0a1a4c34c82770e453816011801508da4032470c20107ea01b40358e0511c23f8c8b292771192454a470c0071c0a08041f9806b11c2458420c869b22e9238600380351c0a01e434d88c911c13816702820107ea445278bc107267938160338007024e01a40bf83ef04020fd41f980df019a3c5c26788d7211a38142c291c50f0a2224448885710a23edc2db4f1780d217148468e05800e1da43c48107222e23760d6933c84db033400a8467015d080678b800700da4444100910711ba3c9c702826d00da389403387831f7a11a42368f28a0271a4c7de4f29a23e0fdc89548dd80da036c00f8f288403001c03680db003e3ca40038f1700da049c100806b21ee10643b787d70506088c07880cd002a23726afc6931abd404601180150af6403627d83cc9f7f0cdc9284f7381ba036c1aa4f5388d20d02212c5cb08493ca60c683d49e2f019c0368f729adf02440e28750981f036c00f818c8fa7008c00a857d0fa524e600a802104e207c247fc6c10a01225632a87e8909f14f4416c58109b214023cac06d00ce109e7b88f7707e23dca003c007084e019c49c8f2a8f0f019c7bb446b811a0a0c0768786884f001c8ef44258b9a1c8c2358f26801b0a0c006420580d2019c7a7807187e23d4a019c3ef112900361448f94800f001c006806d12724092006c00723d9002612580a2800f0fcc00690230012001c0b290428013001c0b283f507e600341f78424800f0fd41f98007091a0034036806b00ce017403881ad00663f8c8b0868b0d3623fc8ba860301e2088c004800080670fbc00683f307ea00cc0bd8527040900ce1f7800d07e60fd401984250986410c83a44259b2e0816213907480e301a484f8939202500ce1fa83f3001a0fbc06f80cd00da408c019817b0a4e133c7f1403387ea0fcc00683ef2246037c0669043099d00361f78023002a00341e68521002a0fbc011800d084a1bf41e684f9000e161403680690a321bb418d400d884a007c00a8795109e01c4033800d09863cf2006c4250dfa001c607884f00e208140d6857f087a12341f789bd00d600cc4168fb908ce1184824905f20f6024c1c5800c905b0fbc4de848d087a15fc10281ad0066130c78b905e8067019c3a786931f7a0dd434d8fc3006603ac794420580d24032038c84f000e303c6b7882c801b0a0c11180f100ba0004988816500e24c2c08783e3001a08149724fbd81ba03341ba82cb11431a644504d6f87de0e9c213902886eb0dd46b74f2980d6412406e80cd00ba0b2c346823f20fe0a441c84f1781d600cc035904900ba0054010822305060f6c1c8903b047e17ec0fa482d80ce12340348f3d1e523ef422b8467035a3cec78b806700d6) (ReplayFast.packedGroup 6 0x1f4e0f382568f5f049c16c47a98cba1ea432f89a88f53197c330864f011a024449381e7135e095c3e38dd28f4b0d2c89d479583c619644f54791852e086a3c3c02b003207da3c2c6e51a911de60e382188eeb1b14183475b81f602ca008c0110eb5181625281bb0e6616ca300c5a71c1917e602a81408bd30ec44d345c7826631f22c8c3b1075e2bd2147c1c1051e081a2c5c0f71b0511be55c8077168911ae26d855888bf06d4729441981de12141c843f98ad2491a1edc5e30061043e368810e87b31d2434f439d8c264562178c1cf0fdd09de1ad839d06a909b624e85550b65081600e813884031ad435686bb0d82494c14b82168293014c0564147870a1204339877726160f7206fc0fd232d033632b85e880671b4c2e990d30de5004e30189d4800f004c100806900ce001c1f98f42800f00cc0348067002608040038f4300d20fd484a803500d20fbc06f80cd00d6133c21e814704da42247e3869b119203ac8459087044a092c1418418828f01a48474033802608040038033028e17140a4806901b6007c84b81a9031a42020a4c3f3006a1714034806b00ba423c844909704da1a6c2468fc72116023407582230506214c3b4812b00f1051e034806700263d0a019c013028e01a40338201006605244648f44829301a40098067028e0fbc13b8759040200cc4de87d30dfa001c29386051e9201ac7a3821f1176146c94741478402004c03483f5212900ce034820507e60fd48524013840201b4009814707e640dc0198007002609dc09383ef01be03340a484cf105a2c9a132c5810a0105260198007028e059c458820107e6004c2e2806b00ba449487a81ad091a1a6c0009104828f004c0198277000e0fbc0a38b27024e036c0668067003e005426c85010b0215e48d980af258d051e019851b028d004e1f78023002a0bc480d851b000e080413b80330026052437e826524061e12178c2770dfa004c1d380330402001c1f78023002a052447288df0da61bc4444888f112220c440b885107f209943e9851b1d223a94465845710f6234416ec56509a613c2132cfb711ad052637e83ef137a041c06f80cd00d6019c02e81671ece3ddc94b826d0d363c6c7b5803b1dee0b7429e84cf087a0f0c0a4826485bb019c0358f67050602340d2805d0b6a172c2e29275035a123423592e5108e0b6c16e85911ede1c9496c41a580ce0aea0a3d0d5000d043e927872c802708041fa83ef137a00cc0038277024e019c0d2801305763c6c37e8e05202614f47b580f5028e10f42308e671eea024c1c5810f04cb46947b2410f84020fd4033806b1ece03d413b86fd090200cc00381070082070410f874d021e20940d68791096d051e033806b1ece0a0c0668023002a0f3c05885e70bf608fc7b280410382087c0f587a50f524ae43ea820705660b6c1b08318802706941008277000e008c00a8e9107ea019c00980410f29004e03383f51e3611847ba838b012611bc21e806b1ece0fbc15d89bd0fa6404c7b5828301ea1204253810700ba099490385fb1eca070410f80130ea2051c3d7820684cb024c03382bb20263dac07a85b50e8e12dc3918827234a09920d2c2010066001c08382770076069417884fb07de019c011801505761bf41ed83cf0bf20f621edc09d094e0fbc94b847685e3001c10082770066069427d80ef00760fd41f789bd01be01ac033802328460bc41ed843d07863d9c37e8601234a3dac7b28283043e3a5220cc77500110f6e1f782f10046037ca118007040209dc01981a509f600ec0838015079e147c1ecc5e7011a0fd41f789bd00d6019c7b385fb0c023d947b581c10506087c12581eb0f4a4ae43a683d904110bc606f802308be10d20a4c1c10506087c00483db0eee05243bc41a581de00ec04e83f5094e0fbc4de80df00d6019c02e8023002a0f3421e81a52846117417887ed1ece3d9420c87150b8e357c7bc8f6b035a087c1ed441988ba173c2ca8f2885e30fbc59341a587de4aa40118015079a129c8ec8b268067001c1f78067083200cc2c5809d034a404479341a5800e080420c82f1006606942c5809d094e0fbc2908023002a0f3495484768b1710647b18201000e09dc20c803305e206942c581650a42004e1f792a9090226f408380df01ba019c02e8f751e36024c1c58e050fda3ef47b28f6b0082070407a828300263a849d481ad03563c241f18f791ede3dec2ff9148834b019c7bb878702ca1a6c0d2480d9d5e16fa0d2c06b00ce3d9c04e80671ed63dd477b8283090e20340d281ab1eae3dbc00f8ee6901b017404e808d020e019c00f92e705ba3dbc77392c68f0f019c3c3826d1e350bc601983ef00460054178852107990bc61f7803305e2008c06f94230832019c21e845d08be118445b88b91eee001c1f78033137a106413b816501de00ec1ba80dd01b60334033801f0dfa0b2c11f80a3062e06343bb82db25d6203245cc41900ce3c6a45bc03308c210f41f782f10832080400380db00ce007c7bb8f6b1e36120407a88b7035a06947bc8e211ead22de01d806700d63d9c141805d0722092c3cac8c91ec90bc622b8fe28067106413b8165000e080445c87951b7e0bc401945cd8d5e1aa428c42f191c2041c1f780cd00d6019c00a8f671ed60a0c17885c51ef206b42468ea11dee116c05742f180ce354c2e683690e2a))) (q (ReplayFast.packedGroup 6 0x7841695303902a4c063ff8366a5e74bcc0d052ff82560b6297ec51f1a894bee12582d8a5f30e5421c50e98e7643a260bc6d10daa305a97bce910ded4bd62b6856319814bce3d18704a5e315bc0cd47e78cb21f9a563c1e703ca2b1a977c12b20c14ba697485670ac63332974cd0f0ada330a970c6eb0bc61b1a96ec1e703ca2b3a96cc56f0ad2343a968c07702d5084636086b704214aae95585630ada3312955cccf0ace3442954c4af0b6d4a5e0f38ac4a52319545c9421184221892947c12b25171fbc0cf5289872a4a0602b83cea4ff15bc62b4cdb8da21b4c66d527d83c22cba93ac12b14bd49b62ba856f199949562908aaca49f15bc9274c2f8ade15d4617524f8aea331a923c56f0aea333a918c57909b648b602c80550a01109632e8424a43733bc5c28795162d484e32986511965357e6af8236935f19741fe84390926127c4d78424a243079c89052038cc226ba8fdc5690ade338a3b0c7610de547b633491e585521a7a8efd205247147362b788e09db7194476d8ffaa38b4e6c91c51bfa12e4a2c896493d8cb2205242ec93d10b92af60f381e5157946968f18ffaa2f708543125161825e13ca6afc5df1abd216642c8800a2af01641e851498da61fa2896c66b0dae1cb2892c573207544860f08b18a23f432c27b511b83ca2b423fcc01b0ff144263ef885b13d5441e4458b1ea20b15bc678510183ca2b0a87dc12b150d43de32a88e0a1eb201444550ed8dda47ea875c1e7217d20e626185ce8f3320e43cc816aa1d31b7439a50e5a1ca1f7c16950e58baa216c2f550d3894e4346334869ea02b405438250c79022219484b50b78c5618cc64d50af83ce0b62848c65121211096017801d0849425e2eb866b0c8911560508454a12b04041654cd1855248b25beccd10cb2195c5be4cd19746196c66850918caa194c5bc508fa376095a212c3a3072a1092844c5fd0c620f32843c5730ade15d4658508180a202ba83fc575196d41de2ba8cb4a0df1944470506d86762452835d01510bd419e2708e60a0c30cec1ef505f8ca619446694fe382663f447f1505b83b60b4a82cc493093e1a7a828c1e513d5412e2498434a0931b9c39c50438e0a1f8c4d450418dfa407a81dc133203539ee73d84f6a0373f449964e33826638ca809c4af08a140461cd849b0869403624f8684a017194440a4ff789a63ca27fac1e51fe717543288ff1a3c617aa7f6c2a70d3d3fae34587349bc7378c7034fe98bb63f9637486c69f7b033c7de4fc78dfe3f1a7f1ce910de13f6e21d84bb08f53f1e37286c69f7b46cc069802d087526fe19589be9f6321ac42c8ffa9f0f1cf46f649278e76249a7bec00713353de6003899692d3001c4b44f7386762c9a7b8c00713213dbe0c383289ed3038c0b14f6383660d6a7b0c02d003a04fa7abc4e3006137163288dc49e930c7c7214f478db20cec3974f45874610ea7a1c7410e693cfe37486249e53175c369800a9c9339244354f27866e48e478dd21706453c6624f82a1047a00bc21d4f09a4561cba77dc1b125013bde93686f69dcf4d7c37b4ee1a26210ea75dc52d02793abe37e8f6c9d4b01dc79f4e959dc23cd2748c8fd11113a0e27286c69c7713940af8e609c6f19ac1ac4e218d82057c0924e0982be13940924e059a62161c68f4dff8b0e49426f9d36906cd1d0e36487429be304b49a74dd3803a07da6dfc7470b9d361e3548722937f1b244df4d83865248a41694d6f8bae19ac3264d5f839217f21ccc399107135260998932964f37e48d64a05878e27560f785fc937b4184836872b20d526be16283d8935304cc16a49a78da246fa4c9c13305b12616099893ba10613da49cc007130924d606880cf047a00ac0c649278dba1ce2487c33d03124e3439748f182663a0a470c6d10fd1237e2878eba91af1b64502489f80b2227a468c717215d23260318efa885303c421445e98ca217a2004c03d001122ee328900a91731b3486348b78ac638ea2c9c1af0b2509b60da826c91631d2487548798ca2269a439c1b722ad209e19d9234902f03ec05747ed8aca38da2c7c0f70b1d1f3607588788f53003c43947a5811e1c040498e0323f237fc0488df3273a37c46c38e090d761acc40b44498e020644016928301c610ec0d980c687cf1d043d242018c1e0802178c65b08910a5639e90d08183011c88440bf8e76486a008c8b10022023404986610cba02fc0f98ff2817f197433087ec816f0ff421a84db072a1402008c66111621ea421e808d0122197400880d3116e10d4017801d017d004600888b1011a0244330865d03e602da05fc1f9016f1fb47f540118cc21ea421e871f0e3a1c5c38480b70682004205bc01b003a08dc072843480231f34008864f012602441f3882712b5004633087a9087a0044017843501ca08e2008c66105e2197445887a9087a02dc06080bf011a08dc0fc80e505420a5421a839b0fda3fd47f88ff71e3a3fa47f683f50c06088c00848b1917222c406886610f5210f40498091016a006c11b910091731ea421e88b101a610d400e8661016922c63d4843d0cc202ca3f6c8b103ca078449a47cd8f52193c049808d01221fb432e89f903ce095c3e6882308aa0ec41d689c30a3a264a45bc0d101a608dc01784349163243c0f388f0904f175c50448178c0618944ad47efa4220b523f6c6611275) (q (ReplayFast.packedGroup 6 0x19848f75489865e4d22a43c0f100f952162b5901aa90748440cd548186620c92104c48f03820822a3fc18103114c06093932c9417282c9244fa789c2169c28c4f898ae613da4f8c6c30d6a0c1a4f3d2410d4e20542b0931293173e243018fa6819300dc3a680c8921324244f389f1000e18cc4c549e986620b824f3c007131618c44f3930113d21b4ca20c6f31112490496a53a7a5ce076c1168274a603001c316898aa5f71b0c185463791fe17f2147c1c10c6e0a3a322c6510c894b9e32893a68d271bfc34951fb8ae647ea502c66714093fee3288ffa9caf198c72b400981da002244dc577288111d603092e688e711d438e84728413180c44d801280f30fdc01c807a800701e40018208916b023c45a4251a5f6093e127825126014bee40a875d0ffe483c97d8366915b16dc4568730a8fb1cfc2ce85cea8f7159c3ae5479a3fe04eaa3bc04901051a0e37186830e6d51d63f783f8a8e704ac9964dfb8cfa37eaa38c42f0aad51be2d08d5ca43b13cc90e83f8a8db0d3c1a680e6a7334e648c242bd84fa09ec15e823ca8d7161c91a5469809a49aaa33c095013611e2a32c09701361572a31ce87017611c2a30c15f060d3a0e9f78e82a8bf1b1472e545d866e1f72058c0f70161516e611866b1849516636186b50609515e26984f4a8ab06ec1ad54538926133aa28c3310fb9513e10b8300a89b19ec11e51d3a3a6319a8afd15f04423e8aa25c3fd018d51262ef9418a88f197413d827d0bfa0afc2ef823ca6cf1bb49b35445a7be1a7aa21c27b04fa0afc11e4f09866e3c241694253845e094aa20c5951c194a169428f6ca87f08bc982884b9096191a043c77f010e1ca2a1ec527063d50ee1e1847aa8730eec26e85009867196c32a8c32a86f08b41915183866e460aa0cc65d283124be8b7892f227d507604d941ca85f1c04a175435866e0c924cec77f018e26743b654338ad616fa165c0cb01ae0b2aa18c30326820c7aa17d3ef218b1384862416d82da156aa16c4250869509e0729426a85708bc1915373819e4dcaa14c2ad04550a6e9ef829aa84f034c16541b1884a10ea043d287010e090c3be411b8362046c0b1542581a20394267869ea84306cc8d9541f845e360a6dac02b1b6950761ca8030a83710e42ee83950bf9506600d802f2111505e162827ca82b4f7c1ec54138e920b14a08c91f04e92676943899ca81f190c118540da846031a1d0c3a108653d5e034811f1ead1f763ee82d2a8170c0c0ba830aa49705749258e5d28130a8c10b5407854e1a12a02c4a107d94fd69fa8bb0a3a70cc460c5185866e0d928c1d1d326553e867d0918307e6461281ed03d1ed9500e82c83fca803001c8ae88f8a7ff180c59f51cf8da2473c91c53fd96062ccc2578b10a7f71bac9f786c6a7c70cdc9f153518ada4d428eac1e11b0545768ae8f8323aa44e29fccb2105ba2cb29fbc0d1019e0d6a9fac22f1a893a0e3768e82a7e7304c3f453ef859a4fba06dc06b01ba036a9f8c5130a0e1b1a9efc0d101a61a128aed3df22b94fbe1678030a7db125c26753eb800e23e29f4c2a5042d496692c80c68003018c00053e7863e110a9f2c56d27c14f8e19e8bc0a7c312bc2df48358ca620d29efc225043e3e22184c6ed09ca0b3c36341b98c0a16cc0dc8308a4971bb492553dd8dda1b1418153db9cca14f28aed15d23aa3e6a1cbc2d1072d04fe02b813e82c3058473053d9822e046436351d989c60e92852c68d04e9428e59982031a59036e03480db06b60c026d0c4e7086910b68ec8da1085a47727a7d0a51e9e0fd485153d783ce4c929eaca9b0ace2a029e9c0d1019e0d728a8d13f22aa190c8a846458baa19129e5c3b127954f462ce8294a203079c88053cf915e1cba9e6d3cd0aca159c65b53cd99d615c466153cb875e31d23b3c5850ecd4f263a4837c9ed34da47b453c78e9248341c053c58ace332a9e1d2930bd50f6e37486c70bc20f6a9e0c3b70a0121e61d3929310f14efe26093bd8cbe11ea9ddc6590ca22eb29dcc58715354ede39e8738a76b1cf439b53b38e7a44ea7d8cfb1274d002e36a800aa75f19643288b8aa4471cf491153ada18213d29acd3590fb1446e0f3911aa52f079494b51b58d4646d29d4c65f0e854e9e2ea8646a7430794872539f875e0b729cdc1e721c949a640885d524d14e666f282d4a72749043c953878406182240fc81f08a142460f08afc96fb42445be5385a3c617a29bbc12f223d4dce07184cea6d312741fe536789c61b1a9aec49307f94d6e20f83a708e14d6641d854ca6ab04bc865d0cb24494d46257880ca69f127421a534b8a9a4d262c28738906b134c21083ab095e13c4228882110694d1e90286f0a68b4d1432d865317154d1665a865516e54d060ae8308879b006c01783cca1db1b2c876513389a644ca99fd33f0ca619545bb533f9996196c5ce533b960607845b74beb8daa1b4c5f553338daa0b82995c2ad06c54ca668784d319e9231600388c4a64f15ac27b4c138da21b543698c12a647127424f90e8a63f13647e34f69a3f20ff47b48518a63b0cbc39c4fdb9fb611e2349c6cb0cba1a4a98dc3c326330e5421a522ba4560b525d7cbaf0ca619545c04baf975e196c66f5317a62e194c32a8b7ea62f2eb432d8cdca627134498953158bbe176c8b15313a47a1402987c1cd03e14c260f28acca60b) (ReplayFast.packedGroup 6 0x414365878702e20afc00f80251bfa19bca97847d02ca00b400c86cd002639546d98dc7006a01e41f7807b0ed21dc43c4882b11ba12d472c843d093a0f4c728843f1c9501e623e86cb0d521b3435783d11c960fdc03c8771105612d421f8e51093a126c28c40138d621abc09282c5020a1b2c0b882bf003e00946fe866f2a5e0594016801900561b34250801307a211f436586c905521a3431a83a901861da4a5a927700f20fd4736861b1dd1030e36486cb0c6a17fc23e8789100e082c3a683eb0bfe1ab4354917b05b6052c06181ad035619d492887a707ea41123d3c6cb0d92327c0f28b028e9b17fc7788e811b0a186c77e420ba5721e241108d4f041645c481582db1dca3a4c74d43a98bfe379c6eb94eb00f2186c3b48dc9257208848b8401382e200dc23e8105005a006401586cb0d9a0afc154823f07de101403d87690ed61dc43c492b9105612d421e83d30d1a18b410b80131bce37646e4860329d5004e0098e6d11ba10fc73e849d1ce9004e3d3803700be1b3411081c103d6004c77483b10752240c3a8401391ba004c7788f13087e127478344a182e200dc08282bf003e00946fe866f2a5e0594016801900563784a9887690f1212842028ef511ba3c2c24e862d1e02085c049838b0e9a39e2250c47d00be1b2c36486cd07a23bb434686351e1e17fc6c28ef50936128430d8f011e1639e40d682911dfd54c60b8802d00321b2c36486cd296a49dc1f78e7907a218d430d8eed07e63bd2a97c0f31c5919be00f80250d521abc21b866f2a5b055c28c4db78d920c7c6db552b826628820b8c019058e05c46a955298d920c5c6b24e29888a38a27aed0091eba09eaa93c31f1cb92346017801d11a12a660298a98aa4b1c6436586cd0796016423b839507a13666253847b1b323ba480887cd088a3baaa91c1652a430c7c70d483f866e28fa2a5c4d3107e152aa8fc5b302da039aa8ec17d1679546e090818caa33085c185551797e20cc46224aef957a2bbaa8ac0fd2a27013404251c381fa022289bc01b005e0f427f2c4d91fc927ee32b865313f5246609994d091e723cc8e189189343198c4d04fcd845e025404c80971f99267e2b985750ade267c45389ba934b04ac91349a18b020f0ca3348af915e26942b189a0915f159c2b689d2904f22bc41350ab8af6156a0b6c70101b2035404d809702d9405e04a80990e221c5413d4475851611d27ebc245048640ca7eac34b1ad53e062b789149e433f548558195202d24de24389369e3f15bc9814f1d832a3f5a1eac3d52049279678f89e51e3a090479049e5848609147c049b781ae035405c8354928727944db9137128554460ca82d69f2b13fc1e84f7fa66a0c9278fcf1f1efe092c7ca550f89c2157aa86c1e51d233a4491c550b805e00b416855098cc21d0a47fc581078623fc72b55078ca615d440a53a18ca24e82842d0851ff5541601684e71b4e0e5c2ab55038ade30eaa80c703298d1aae37f86aaa78b15bc2b48c46a5eb4bd49e28d0c93ab19941e489d4a9ff09eca7ec0f9015d53ee2ef81ed1cad53e62d38bfca79f0cdc9e79184a9ef15bc40a54f5866e4e2c8c25389a7121f32a79c3f51c9953c60998a44a9d753ac6ec8dd701e63612a77c657293d53b607980f11d6153ae6f0869b1b9d53a60e082d284170704110820a8f7b01643de83d0a4fb088c7074ac7958e49f45cd5121a2421b2c36694e91585448636586cd224153a60f28b8687bb04cc54740c5818a0f72737c6591cdd4ab6054827c90134ab440454e788c20f4aa72c4671b49538e2e98922a9c303cc03c51a58ca24692a6fc5af1ab953760998cf495331b2c3668a98a9b7079c55654d9826633fa375c6eb0615535e28c851d22b153561178328a9a7079499253878db64e1a424c6db04064c1430488490fb153462b99226a99f049c96954cd88be155a4a9c66912a539be0f3949e9c5739bc715418f8036063aa65c1872671532602780b4a98b189c54f8a250c562a94a6294c783ca527aa62c627153e19445514e839d0600c27bbc6e50b621ce23b2c33d0daa48843b29238874313841d046fb81e23dda19fc6fb067d3dde07a8f76a21703cc88554c3838e3672a60c34b029952fe36687010af21c8a572d0e915ca02fa953c587254d02c638e872104f1011e02380b0a97b50341ca80c6a9770cf419151b5a9763f7208cc115023215624f4c2a10479258e36d820313d11cb62c391af107646d439648af915e258a85ac57310293f8685a81951fc152ee0ca90b0a97307940f08b4ea96f012c98754b5806e01eaa59cdb502710bd610d821705ea494aa58d3d9027152be2248726a95b028451e54ab831a0a7600c829c872f06d40c641f980b200c41dd81f8853b00b41e74215805e00b41cb41cf839e0a7410a411fa91e086c08f80e102c508061008f5d0bf952a61ca934ea94f018403182e487cb19841f254a58aee165c2ac42a5854a086aa51c5790c0152860939262a93f4cbc35093c2a93b15cc80d51f181e247c403e549b88fe12d20fcc05903f11e662b782e289ef1e6427b54998cd2480aa4bc569102952562ba88e0a74f175442d8865274e17aa9e4c32b058a4f22a49c0592839524669c865719b906f602f81bca91f494c10c43dd890e0e2c1ee548d81f6124c22d80af003a10ca235c57908d54d269a485b8a917)))) (q (q (ReplayFast.packedGroup 6 0x310c2968a58a27b07cc0fb8661276139067208324a24715b4954511d8d962814a1750f1a8da12a46fd50e18c2a0a9286ec6810e69423e369932ea0f71d041bd5045893a39727a6c18d032206d42ab45918b223d34586502b80ae3d841e84243813a090c4974f4d9e9a16441d58afc8b2316447a64a8b826604ac54549858ae626127e1c47b0af610ec239410982121ce27e0c331067a30a27b3c49308653ade2448eb68f571eac24092b0926f024c49b4f658cae194c69d4d3386561984a5f4d21a99a44a240bc04f102d11be02780ae87f315e42c083f91a4234cc23784210a3e348a237c58107f234cc27d84fd0af215f428f8d350a42147465684af195a11bc7b283fc88df32b4897846f167a3dd27b2c0e301a647e421c8493005a00748149123225646cc057808307e64b1a699c51f19c1348697e83f98af216042be85611eca34cc66f8d210a422adc7b3884d0f3a04ac1fc4f67a7c214746554f658b023d9c7b2865119aa189c66d852128e62a0a7b3c6531ecb15844904f498dca4ed2789c6250cd2043a787d3e318313bfe661865b1731207e2b684af103e4f8276bc1e51dae0b6277ecefd1dfe3dac11090f09dff089410f8f669dfb43847b2822321b93bc6025926a9dd706ec3f54ee5874610e274dc65f0e8e46da0a1c74702853a4e3289268878b0f141324d118e2611ea5fbce931a221b4c68587eb1d262c8c74986d31a163b9474d864f0daa3a4c5f98d1106a60d444e9890917ee1b3c32c8657172232ec39e94df1bfa487c4e24ee59d261b4c68594c71d37189c6844e939a222fdc4544d118da61b443508d111a3a3a6c68b8b2d03ca0b4c3ef885b0bda3a4c3168c8e9daf3f3c2f64e9b8da21b4c3138d1c97ef2fdc36886d31a3a348431386d11a2e1b449d08b2c9d270ebc28d8cec97ef19dc5fb4e8f8cce09cc13e87211e3211da740c47b08ee39761ca843a97ef1b4c68586d30daa2fdc2ce8f59189635ac72cc32f21dd081601682049c53101430d8e86897f12fc8eb4e13836a46ca707c2c506f1379e32881e729aa08bca8887d29bcb50bc18b4dd98ae604cc88f4dd18cb602842ba908e9b6f19942fe4da9a3c24c126ccc22f297536562b9856f19e90c0e36186b50605214e24181af10a5363e0b2813d2509201e23092f88f9b1f3419e8806800b017c002420d80720fdc10647fb89f60f2a3d5c3f50ff50316062807c83d708840e080370ff607ac3d5876e9b1301b4073802907d9188e929821687ff0e4c1ff461f8c3e188c3634d85893e3c12108c2cd04224b826a7c223290d2a6600e808290eb0fc4508481b9e2208f233ac81b0ce9083e107929b112d1fee079807c8ff31fe4042428d851a1fea40dc81b10e9294e727832487ff0ffc1ce4a37a656379498249c58e7a039c6fd81bf1ab9240e32c86571701237626c94d691a30cdc62e4845981a0cc462f483f866e0cf45de48298a1e141436348078f9a0cc453247cd907e294a3d3d3e323a51e268d68c0c8ed704cc621475582662a423a6d3ef1cb919be0958133146d12a639e8f76890b46d480f44759dae41d21d4c3a920f6111c7e143a9889610fc7e0428b851644f4142914085170a041459146841b03cc4148152820b00bc0e9941907a501e609989c48027004c6a982c500f2386a061c6250c6901e6364817d063d004e70d82c50d920c5c06182ed05b60c7c0b2801304be04147098e0f0512083407980788187386c36482c5063e05d46e1817b1b5e041c70f81ab01860c5c16d81650d361a34716952f1c6a121403d40c38026097c709407b812211d2009cd890752030c11f807901e6041401b807b0ed64c84339911d002610f438c86af1c52388c105c395041511f6364952087530b14364952281871a6c71686c90d960fbc31a868d020a004c36682c501e60fdc1fa847d018612a40b2831f07523b0c09f8db70a22059c6e844a98d921b2c31a92771c1e186c71240c387ea0fdc1f786cb0d9a08fc3b4876b108a4c843e6843d095e12a422283cb1dd63ba424d91d100da1424061853f1dde068c2c6447d8bfe11f46d48d9b02ca186c6c7822124ee4a548b844a180b20f4a1d4c6c9075111f6364831f1b290ea618f8ec0841710d49a7843901c606342ac41578d923d220a5c0530d961b340ab4105857e0b1408280eb1c164dd46c441058d961b24330869b020a052c1f7868d0c6a082c1348e4b1caa2a64a79420b9c160fbc38c823f04b65494776847b1d1e3bc41fa828d1dd2366430d90110ee639b47759357038a503a0a5c69b1c5a04140a58e0b1c46096c46886cb0d921b34162823f00b20f4c21e8d892a4644720b8c0570281052e08286cb0d9a09a472580530296055e1ca94e6829704141348e4b00a60b140a580130d9a39440ab807b006a05046d9415788fe1b2c3668771105612d421e84110795041634d82bf058a08fc082414b8d92052a0a9c43f2935052e0b28f48820b00e43648e0b1c5a4dd41fb8d890ce61ddc9a1952300f5030e365871b058e19846fe8755012a47da009c6c9058a004c70d817b063d01e634d8e2c80270b1436495210d360afc01580130d621abc0a9812503661aa416286c902e201bc0bf83170616085c0da87190e1e1b342e7861b27b60afc01580130d621abc0a9812503661aa416286c902e201bc0bf8317061618b410b401382ae) (q (ReplayFast.packedGroup 6 0x4e62468d22b2469220e5de8651177d164ea3f889a84bb138466a85a729f2448ca9e40c98a3e09746bd87210a3a138438d871511a203242d394a32a7a359c46f8e6081930cac468931b01b61c3438d872104ba10c444186ed09c251949f080c9078a54cc01893ef0e9a0c1c09282131ec503269f0931b0e42234429080c909c2348443e85932a3d19d630f83068b2717fc29f95330a12383488b8e5303660c04886862122321cac2c98491052619d2a8fc25d0656234498d80db0e2a1c842188d7b09c2519438f851b2a6639842d48dfd296209cc054845b0156547c34f82a70e9952c6717939d06014f8628e80c90c694c6e29092a986560c7a468c32b062e0cac38a92a906ae0324468910d107e194498d8c1728e5234629088d0a6374f8c6a248d186561c5446892a98b4e528c708c6e50e72365e0d9810891a30d5c44fc7cd2219220e37684e1059a494ca9983068a170a74280425d81921384390851d11a2049c280850b0192147c28e888301921c8428e84e111a2049c2808395079e005444f94f32a66097413992a917e31384a3285a50b5237f212ec72109c22344093850101921c541ca871f04ba4d3c28e84e1024e14041ca83cf003254cc28d8e0d0a3206341ff93730d3d2346195820b27c2147c96981188a170a747a64119986a4e6467040c98a42082c06483c30e42147c28e93e10776138438d870d2a6613fc08c85a90a162344363951b269e44a24b1c6d128e523462c283c30792176c93588d114fe2a0c5408a7d0cd6043a468c32b063e4a1208cc7211c2254cc06483c309c24aa43908e110656032427f95330a3a0f0c9f083c90a3e082c37683192636034c041928514ae290c5418f731501032627087210a02148406486b50a160462064c7210a3a147c27085010a4254cc69094650e361c3446886c30bb6221450985a50b520322468c71b0e1a2754a5840c986561c6c38686c30bbe176c2fa80c9063e46da064c45f06560c646cb9099043237f4871915d221e440c84690b122223db4879838507e603c4047810d0191113e935928484171c84468820b0a3e10f49f084e128ca0cac38d844f0a0250e42909533079217cc4b1942f063e036a4b1c43d06ae0c6488687cd250a162c1c38fdd089a4452227c72111a2082c28f843d0a3a4f842708d210a4254cc27f82052022113c270934f1cc1113e19583190c4e3a1c84c844f06ae3db4888910d221e4f8c1f98cac889f049c3818c130de622243ce844e8233275408c8138889f443c22781a084172344317954111a2082c5f889630e0640ea4b1c62706561c8438a871f0dee22244438891112649043f28851100a10f427082d303b6258c2fe85a729f2448e86f855697e3194c68195410ca654d4654420baa8210f4270872123fe082c7a6496385aa448c8c28b211a02258c0958bf115223f642c28595249a33da891caeb183a30fc622812b0eca29645db8fd90b0a16548918c3aaa8318c4468553f880a1462a9ec4e10b4e180437287391f8e54ee0d9951aaa6f54cc50948d191a2195c32995372a5d54e60998c3ca45f48bc7c455378cae234429686fd027a435c80f553587563762a99c50d1ace3832422d12519f920fe41f8844aa63449464f552f9a7254968928cf891a30cac39088d09c8b060472248d18cae10f428d851d0a4223449f08ca1155e04ac16a8d2924124f929f0c4e10b4e528c3728e111ace4aa6808851891a3147c290851d0a36195c46886d12a4a4aa42c28e0d030248e4444889126f62144a1a86570e064f846105525a8e62a7a468d25502562342954c6570e06494491c889110a24aa419b8c2091a3317446883deaa471ae435886bf0d8a206a762c5af1d893d367a6855caa0b04840c852fd8dae4bf26c2c3a31b09152e2b2854a9fcb1b347f2443188625412129c65504a537d62b98df4aa4315bc0ce4d338e9234ca43ac48110e91fe607e87f8a78316049e04087a56a021a885c0f122150f9616283e4a82f1984a0b44c58afe1312708c5791c21537e37294dea9cb03eca7254138cc2504a0a3c3f1028d0af619582bcaa231984a2150e58ca243920dcc4a503714e1632b9384a11319748444fe38ae63f8a478c57311e14e6e32a939a8fa719643e950c58e024312a0bc32b282d3ec63288fb0a62b177498a48358aca20d2899c56522654b8616692e0898b1d2c262523780aa48daa79c053072a11841e7477583663aaa1b8c36b06e21c8a35bc6b70ee94a369469198a9d70a8c10d4e2b8ada0ec471554e78db64882a6bc6271425533633b83e6a96b16ac6ae549b8b0e22b2a43c661058a44f4a0b54798afe1aaaa0cc5db1cad503e2e99386a53f1b2c94f51e386622c9a4f7c5d30cae478c4f741438d9a050a9b8d371230920e63a3857f10714ed6054842c9c1f0cac3a48e0e9f1304cc7c45375826615cc0cd45eba0d617aa9abc57b0cc610c41dc8478a5fb175c3358608a37704cc622437f86fe156a12cc0a10aea46ec12c52c78d921b7c1d086c68bc7178c11e52b1823a0b4294dc9e904e54a5627f902a9f2b015c7ca5277aa16064a934c7ff0ff947de02b84ff28f1474e28f8eba860b1b841878f5907ce0d2c315850d060a0c0416693e8a3a313fc09e51b7860a0c1c1518622a36b06cc1ae517b83ca37aa8b8c5a70af63f6225ac4810969451e4029184a283) (ReplayFast.packedGroup 6 0x1c8438a86df0a4a062c2d3860107471ce41d18d9683170cac011818b0a3e14b448c908714fe1c144028b4382561d548c28a5894ff489c064856f273233da30fc337019114a609594d08317008c0c5420b8d8646da0c5c5250a5a147c09e86fd0e4254cc31986df09c21c6c386862f0c5629fc50992850b0a16a408c9129083e1e645538aa1237e2a8a08cd51b24160632064c5732a05008e01186330a520e8c064820b0656062c7ec81188b4b18e4118418b804618c45a187210862062c2d285850a520e8c064832b18be194430f8fbf224a341262fc6310982161438a871f18be19a434f826b08223f0a62fc10f10892d0e011818b0b2a161429483a301920cac3168b429857064c4464bf194de19445394a8999de1944679427195121944546421381da0e42011c213004614a41d180c9065609c42968bf118ba33ec6bd8d3c97e319446818ca9115b0ebc6ec42718e4209c4011818b2a6616a42d285950b0a14a41d186ed01921384a32853d231e29fc6fe918f065604f439084310e06519438d870d0e3e1bf43159285236e4fbc05594b104e6016423d84a70d1622b432890d715522abc335902c915b2a8c5588ab724021b5c4564a7f8e421c7c442d16728d22cf423d42718426008c0c587212a6616542c2852907461bb4064820b09c209c4296862b027a0cac38d870d0dfa46dc166888501124a1453f865114f5221606893f7289d09c66698ccd196e31d41d7922f2499084e109802304bb1bbc31a421380461c84a99818b0b0a14a41d186ed0192082c195871b0e2a097410986c304e24944197860f061509c662f88450ca2221212ec61d1f7e09743288cde8427062c28485a90b4a161429486ed09c21c84a3287150e3e09c40878f130cd201ac1098bf1243e039a138c72108620cac06486ef0316165429e95330b52169429483a309c2519438d870d01b6001c13893fb1bfa52c4055827300aa012c0bf42718e4210c4294871b218a062c28485a90b4a1384a32832b02fa0ba479f867b0d1a1a2c6f280e70156040a06dd1251909008e0c585090e4216542c2852907461bb4064820b0e061384a32832b0e1a1c7c31780db004609c46158ccf21da176c174911d1e263df2667cccf21fe043c81d9123987e19ac62050ffa24a3112667cfbf1afe449467b4c2b8e3e1c84195820b019214a41d1818b004609c42ca858509c251947bc911d0bb62d0e5a182d50ed604cc67f8d031a0e1b5c33593ce96871f643f091af10a249346968d31225a34d2138c271023332dc099811884e32d0c30e40238a521384390871b005e008c016801d0bba3d34a0e827121892d0e2ca85851686176c66d86f1110e22448d788511f2649346674b438dee30ac444889303b620c440285fd230a0e9c7c48cb881b703240c5862f0e4254cc2d4852907461bb410584e128ca0cac38d870d01b62d0c361951b225209c41d38395223a3f646ec8cb69fb318744688e11a24a32e2138c6c30a520e8c10584e10e425194195871b0e1a1c5438f85fd03b609c40f793ef26ae30ae77b8ce128ba30d25a1d0ed236d062e0c584e10e4214a47068d671cc21bb420294d68c3b4494615418b831614a427087211c1a359c2ab8e610c3a38a418048858dee22244499241100a0b4c8c281e51685187e3288c5f18c6534c5784261a6c650d20c5c61d09c21c842ab85291c1a359c730839b00da06041d186ed28ca0cac80888850a5a3f640c5826727de546c05580e12a460984139865103b60b4c3f188930dee35149b08c6284c314a427087211c1a359c7308557202201b41cd94650dda18744428fd904ce4fbc055817b02fa149c29687030e3e09841d3847b00b6129c0ed82d30fc21f8c42888930b7e1bdc69342678e361c3430f830a84c314a427087211c1a359c442852d019254bc0c5817b02fa3f64730855720220e6c03694650e361c5438f86130c1a1a7ca17845708b6016c13090ff0c72449a0c5c4e10a521c6c3868721110a3f649708e0d1ace05ec0be852d1cc2155c19580c90746126c1cd806d28ca0aa413582671bfa062c018805b074e384489186f71112224c920880505aa0d9ca9c51239bb233ea708c6511c22079477b8db11a8a49a46314e119bb22c72632d1251631221637e92a88c3b14a427087211c1a359c73085570e361c340d9951b080a22121d1c6ed09c21c8438d87150b4e53e430087392a7a0d4c2ab849f1ace0e8c0c68e610056237c30e86310bc914a619587210e2a14a42d38e110c0114a60648703065614a46328331066e545c099901b1e1e14b409e91229c8b14b45434c65819214a438184e10e420d943ff880324824dec42882d5064a060444d85590b0a16e40998cf7104e2f9a468d3712471220e36c833d0e4249443788585111238349bd947e8a530cac064870309c21c842948e4520762eda294c32b01921c0c4688bc1176e14940998bbb0a52161490a85b88a5314a436f832b0e4254cc509862911051fbe09987ef26e9234606488d1027a0cac1ab831518ca0cf4886529982662962632cc450266407a62fcc5f0ca23192468c32b019214b494c8c6717821dac9f1931b0b0a234298dc32b01921dac3908e0d0302294a94cc32b01921c842708e45245744945db4e458daa1bc49968889110e46ec9bd91af067a06247229234a2474a6480f4d7b8266))) (q (ReplayFast.packedGroup 6 0xca40c388ce824b0c64093818b00461c5448481330256292446a88d9150e2a4c46d86ed0ad2061c098812904c22a9ca628aa10da6492477b8889111e4dec41e8861064a0cbc39c8f772276161428692830cd2153409286a509aa2a7ca20828f0c11049639084d90a021c6c1e4943927de3f1c0928e188f33194c8a443a38bae4e1a18cc1330316008c19591e3278a1b5439087150fd21bc4444883d063222041d18c39030e154431d8c4087471c8419586d50316478c38a802309b214841d1947314c10c6609384d10746310436a86f111124dec16d86ef0a42147418c8799064a0624858832f03224a0c77d8019019e3ddc041928514c91e660c3947314b50e8e37781270daa1bc4448885111124dec9e287e90ca2194c1d18187187230b47338c4887470b6c9e283250652062419786390c7e37b461d8799074616e26f6c5010a420c6488c9113093e39726cbc09504e50d6e1ad82991fd9317e0c3813319d52eee1168bba98a3146c09e4bc3805a00740a04a918d86388252cc18726b20b524dec6ef062d062e293818a9107517c15186b68dd3035c9f786e8905f01642fd8bc28f33314462291bb21951dae8ff81708dd31bb495e874c8d9f03ac9384675825604cc542462182564a6224dc44508fe0e421ccc5690855065e2b48187025610aa0c5c1970316149428d80231c520e641ee813304c2061c54243998732498c54743998ae6406c54d9225030e20bc99a9434832f062c28d85230a4a008c38a81970ae604cc80d849b0dca167439c832f07322a6c91281871c810e6609985732036008c1cc8c8d05aa1f843cb860d82d601dc595439982660e64912449b95724d546914197832e0cbc6b58cd128ea33b20cbc3df150a2a3c54881870b3a0c943f8920f26be065c16a43df82560f7a0cbd249052a2a2a0c5c51b0a4a008c195818b0a361c540cb912518722964622812b0dca167439c818705aa0cbc99b43a38b0a37b20cbc51b0a4a1c546278c4307ba319c91286e50b3a1ce40c3882f065e3dfa0c5c32b0316313c621935514c5062e368947314b62964019c56509a604cc90e40238656008c0c58033032e183428d83a30c42126c2b98a5912c6310a24dc75d241e238424d4621988a14a4532460d8a4e00ca0cbc0330a4e146c44d818106560e8c0cb860d025609843aa460da5a6065a215d48305a9065e0c587210066146c29385231136359c2ca832b0746008c270860d032e1bb47308a13063e10aa1eec12b07b910ae09e8d670cea546c06781b3060218844de8089250a0f720cbc35706324f8c88640338656062c01180330dda10ac374876b239a1dac1958023031600cc376842b0dd21b3c44187e92732065ca7a476b8656008c0c580330dda10ac37483a30ed631648f18c048ed700cc376832b0046062c367842b02aa1ba23b2c52106311ba61d186e91a6a319c60c856f16691ba63748c5718064bbc6cb46e9a7c63e042b7922702561484531442b80661bb437486cf03160cac0118765074610ac1d187210ade226499a876b24ba1614706818127e6317a3b5d3f327c51d96011891900661bb4195818b00460e8c374842b19ea33c45f38765162d10ae719860d0ade4fca019c32b0046138439080330ab21614215876b07461e64719c91919ed334609587548ed710ac39084e1006615642c2818b06560e8c011876b0a421e645538ccf82564b4a59ac33112291dae2c283a3166910ae39084e1006615640c5832b004610ac667876b0e42062c01184e10ab216142908cd10ade2a94714c12b2731334617189a51549333e2c2879918ad1dae39084e10ab20cac011818b0b0a36543b5833724ba1a8c1718e3319e91dae6ca875d241e126a215c42b0da2008c0aa442b88561b44195802328e6297429080c911c1117e18f90b088571c8427080330ab2101e2c28fbe8067008c0c084070b0a1dac01988e10da20cac2b78573085630ec290947314b910ae7c9938d286900ce3b584070aaa117c19583a300461c84667924709c214fc2b7857319ee14842808e670a122a9c1d38d29025600cc84290250856409a667c4070b0a0cac1d18023199e0b8c62c4ccf8302008c6f581db1bb608b440c87a1033a4c0c04e8bbb855209ca3b5c4070b0a062c19583a300461dac59ac7991a691dae0c0818b0656008ca7a8c570ade38a224dc76b05a9101e0c0818b06560e8c011849b0a3a101c6ca8e290c1b2464683440789c2359c28c849b0a56101c28e832b0302062c1d180230c1a0c7c09e8d8f0eaa407a306c8e104c2032224dcbbb09c21c842ab8d670a320e6c24d806d03020cac01194650e361c34509888d0c1a333c9f78cd10dee222492082d5024e2cd4470826101920f148084b35824e0cac1d1802309c21c84a328921248e44741e28845298e15bc59a4cd186560e8c1ce81810316008c38a871f1e1e38a46684f0f83160cac96b8d949c53226499a9227123204aca1a8a630a424502668cd3518ce15bc78f8cd1101919d638d870d0ce9333e1cd849b1ace38a4446953b06012eee0c0832b0316008c1d18ccf1e1e2eec62c8c052902485c8d64bbb84c2220e4418bba9e1f315ca7a8d349bcb33d46cbc5211549333e1d1856f11321d7499a935f0dee317e62f8f0f0649317e0c4948118cd29fe2b78cf687471c8438a85a70c021b941d1418b8656) (q (ReplayFast.packedGroup 6 0xb92254c3530951376e878946d1e9136367fd8c5f9cfe1912625cfe7032a40a2616c64322f12fc60508fb8977736340634bb984823fba553c04b154e02140688f0d038e499a5dbd1ab0a012aa61c28aa896874d9c7414aa980ca123c9864aa78096071c31881f689cf1c0436384e909ce00c225fc667097d01ee0d5807a9543012c0fb4a7d8bf205c42fe4a6588da3692524c05103ed282e266869e938f05ec8e84231838a0a24118495d8ae604cc80a48d5893e10d22f6c5d303ca17b23ccc6cd17711cb68d691b11e8d106e39e869f0e6a03fc20d93ec89ab15cc83f44ad9fae3ee222fc1b702c510ae04882812621052623b814908e10e661cc8cd30cb62e921ccc6590cae2dfa0c5d3bb174a195469c412983ca442496a4125840a02da011c18b024a008c215872d02524b641cc8a0b025637921cccd0f030e1c542758133135225743ec87e1180620ec99a87a10dda2352094c125004610ac3968715025204cc1cc89a90fc2490442887ff27320d94691832f0dca151439c4399830e1fbc094419d8dae161c3984129825210ac0928023033a2cac1cc852115350e66461851d191906763968197030e0494011842b06561c543cc94f5065e06742908ab8833b3ddc941852108bd04a6396818b024a008c21592d90e2a08fc67589c9138e27344e58187118e1e64a7a84ad17de0cbc1998d070dda3ddc39b87390b0a12941cc8131025213540ce809d1bf6340c3298cb7098e233a215c02303161cb428f842b14fa47ec5248a65030e12b4296862f04e129260b2812b14912a4e9208260950f099c5484a7d8a3e008c53e863318f22c54461852d150929f629681330a3e2922215c0230316147c8fd842b19c62996099852d149304f4820442b8a3e061c019842b02563912396c02306561cb40928a49189e312c28f8c39026629946248aed0ba6079416b87df10b618cc2f683af183d29965248023065604943178c4e94930494524832b0066310c28e8c270a42298c4618af294930cac09280330a3e18cc60e8aeb1186450251fc2d5241216fa4aac1332449236e8609224824706449418efb024600b407183ed0a31233e390871f1d0121060da92828e5b0cac092862b119e008c62781870316315c96c895518ce236c1958ddb10322264420872d116e190c63149558656049431588cf0046313c0c3818b25b2236c44c933512aa0c9246dcc630ca2189c62e48cf919e0494011862b147e4e6446d4a3f919e51d2505d4751a1d257616a92292901236e69182d524821ffc4aa836491ab0c94a1a92f1065e34d468793292695233e09280230c5604cc4678c5f29ea1e644aa8d06919f04ac01181250c56148454d818729ea1e644aa8ab8918f0cc49199480918704ac440c2d527264b4241ec6e507263b141f64125824a4b4a2dcc5850b71203600492ed25c518fe18f901e8c773a3c34f454d8e7221442a2c58524990c6626883d71cc9099e0c88123005a1bb4a8292831df6038c0da81610366099c1f641258632049c011832b0e421c34092880d0a8a136428085210a3a50e41e4863b12d215340958a3e8c7704ac461454d89b24fbc45c90ed1c322a4494180e3036a0fb40b04545824a062c011832b278a04cc61d8c390a9a15143518319176e1bb438a923f030e0c9419788c70a9e20f491d45458d460cac0c38545188248fc194863f05c51536195812502660c645db86ed004630e40c3818b187620349e287150a9a213446787f10fea1fdc42087050aa2310431d88670c4e2202467c187064a0cbc46385b88a9b4dec41e83250a9a0cbc463c5850b0e1ce462248818da630fa406c133024a0cac406852124ea0cac0928721024e148426c8501074e062c01193c5234a04ac530480d8656049461e879b8f361944620479ba98e2baa092c18b0046049428e91fb02661e6c4068881095a061c67294c716292206092851d026604ac3cd82710a560492406ccef162e2a248bd479b8c620492130c84d0ffe09841b2412582660492130d4890b71049613080230316049429091fb06321c54468879b17ca33b437686f721de2244197885126911e6e13081870dee3bdc444889303b61e749bd88052a420ca41b3809d1775098609285210316008c1308133030e338a130c1330046062c092852123f61e6c197826106321c546718be719ee1bb439c85850dee2484444937b107a0ca42a7863f19e51e6e19287539dce1fc226ac79f0f361e8c907883b266a1c14169854d0a9e0ca426a863f03861d4a24dc0ef09351e669c58364895b3c7c6f587051bb60aa40ed87a3045a09cc04e9520824b049418c80230e2a08fc2b7812b11a212b43cc8a4b155e1bb44068a0b291243ba406c8d1155e2aa472c87ea8f33049c18c81250ade04cc095823f004612b43cc88c50656062c37787210e361c3438a8881101a176c18f853d09b250e47f289d52a0a42c42428187012a4fec523480d8ade049c5458e6714fa12bc40686531561220646881272492282c8778891112616141978851100a4f944408e67148a41245a14881948641245414799918a1c8438688c714de29a452094391cce13642808a6707924fbc8768a710f3229ca256c56f0bce12b45f88920895b15bc37b8ef7124243bc44488911126077c0f2865106660cd43ce937b10a220146e685bf06ce12b4259895d24f6) (ReplayFast.packedGroup 6 0x487a755c3251d070cbc9e44df99d06327c39e80cd0dfe37e4755864f0cb2195c5b78f0f18e93aae64b856f0e0a1f8c96a8b02920316844804e839d0614840664c87830e321a741ce830e7a033437f8a6f1d5628cc3308ee70cae299c787c0230f313b9ea638a1c9d5739bc5374e99a97e321a741cdf9199e327c64b856f0256489c740c65119512a4e54982d49cff0cbc6eac6e51ba939ae11792e687b713641ed4c6b8ad215d46354bcb8ade2f2a636c5750ade31b24a3c5a7128d39962b48c869cbb16bc0734e419c823974222843f200139768c8844b200926064c0843f08963c92720d007233a111c8c94e33a13a426c1128f4a936f0d2c4db89bc9c431b942d790dc9c3350847bb91b29bfb20541304dfb836e14626fcc51b019937c63f586349bb70b24607d4df181d2ede07c80b2800f001c5db44e7800e139a5a1c0071685368600392368dd3001c3744775800e1dd21edc00707b5303e0038dda95cb001ca49474d800e1d324e2c0071389276e0038e189393001c57241f9800e07e24dec00728d9266e0038dfa932f001ca0e4991800e4fba4c7c007278d26360038eaa92f7001c6fe47d1800e1f42459c0072419039e00380e68063001c01844e9865e3d2222fc65908bd12662bd860088bf079c4ae40cd8932033436e94b50d921cf437f88b30af613842d394f9124e0a54274855f1b0a404421a92c70a3200b429682f908bd22ce459849889d306cc0c684e9023125ce2cb94a51b42156a066c499019a232e2bd88b38b4e25ca066c499019a31f46348657190615d440a88891166232c63d48b38b2e22ca066c4990ae625eca9885a7052a03324c3d0110abd03364b1875d26be03340f491a5195103369248c71019a324a4bdc4990b2e15dc4b9c295128d258e32b865118e5251e37295369273199c8f7491b8b4e3d62486c667137d2426444885da48226a2066c5710762388435086a310ba033224cc499121200cc57c93a11915242664385c72195240600388a70986197c39e85a31bfa1a7c9da8dfa91df4b547e7879491cb1594269812f21064582465c75d05c64d7c2c288b3a4920a5463f47c7847a27a414f87368ec71f4c3e38dc48c1319643288b6c893331f464093a115ed0ece2108d8c871b0cac1c0428f826629f47dc4209879243f428041e999064f2c64f41118b2e3a6206ec6e51c1a046c509406d8ec616fa034c65f23ad001e8c7800680bb0fcc8b54021870a0eca00fc385041100560ed90be800f001c20b801e800f007c318806d000e007c03488b301ba232c02e8015004224340fb849924060f9436992490ba619a41168889111e221c920937b10c2181c304832905a60c8c353811103d20e3414748cb91de39bc318890c80db001c00f80690daa1bcc4449241135214744804069800e246a033c65f0f31007e9f58007803e3de40338007003e01a44a3806b8daa51ca034c01f00ce01ac00380dd00da01a426c8e610b0a232c197834b24a2266a465c067000e007c46594730da61fac4c748cb80ce001c00f8963133501ae0038165127214f40358d6b13362316368836f825e4cb2035c00701ba0cbc1a5899b0da249442c2898d1be2261a033c01f118a149c033801f1212265c49c4067803e1484462401f8a56007c472851d224a232a00fc165003e0c6c033851d00d615841b789c921aa4b4a1b7c12f2036432c4ed40678a3a148c033898c803f007c00a836f02ca1474960436f80d6158428e852b132101ae28e806a834b087c6ad406b937a14ac035801f002a04ec18d90d5203d01ae00f801502760374036806b00d21bb44bd8e610d8a4354185836f06da06944b949bd8a4614ac033c01f002a04ec86a8585121201ac033924d20323cac426822111f9265e2b5903a9323239481d88ca931b01b40349066834b005401081a503e125ce035806712e62634797821f1e6526361108225207d069606e832b034a00540108d91254525ce0358067205e3cb41119032922740fc7998221206523e61f9912a81bb25cc06e936e91eb15e47354499922618b49f540dd8a560372188c6530fd1037600388f9132207944c68627093225cc1888f79000e23e44c888f500d6019c4c786d3132e0b9c06e8761044a087c7c540dd92e6001c24c899705ce0c447bc88f911ea263c924888f10c21b4c4c880dd00ce008419b899b0e7a44ec334868d1ee208f42eb8609181e087c1108f8506423d6a4cbc499000e23d40358069132e0cbc18586e7066e266a4cbc97309320c447bc800711ea263c6fc9248932325cc24c83111ef2001c47c89970c4e2634a808ff31321265e0038f79131e4924444924105b214849624499800e12644de89970dfa25ca715c66704f9388632b8e2a893312644b949bd937a25ce7198e4112e6388446549738a5625ca720c9731c8214ac27590d49c8b03c46f94e419e7225cc719852b0a462394a4289089c67059400f80152582388628e897292f701b403580690d6e39824b9cf391ef223d4003897b12e6251a4bdc06b00d239641804973a35a224c40290bf06ce076c154897292e325c48a7497380d6019ca0049718c0645524b4c74709921a7a47ac9690c5a25cc710897b0c6223d44b8908e9c4318cc4b4485590aa217c99a87cf0fc6379a56fc6d30daa2b7a6f6c29f2a453796a268634914721849c342e59146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa941518f489437088c89344d78afa050c50d84d69463198406882c72a4609d22a0c97b04e9002e36a86ef063a1bc444492410a82002c51890d705a928c636a86f11112490416a812705a6224c40286ef09b229ec1e2851d24d60d9c7b98b271eda18d419782250fd62cea50dc4130885002e00585408eaf15bc490400b8daa1bc444488570b7a3fec4348651110e1f949bd92410fd20e2400545418daa1bc4444924110ae1d5c2a085bc8eaf280452f454183ca13b616a812b1435135e0a186bd088614042979098871319448d688870daa13b43f441df82aa2972085c2d5025628c2005c0451ce6175436a82d503be002ca53838902161d5c26b8541290139762d88e5ca41b19543298b46a4131954a7b4ec5861a530246fcec511bd16662bb85989dcf197c77349018b2e2402505c747141504160e38104a40306cc9414069898601a2762c6e51d8910c62bd8430994303346504fcf8e7e3f3a26ec4dd278124de0328936a3af0caca0947ab87ea1eaa121c2a90485041600d8104a39f15c49c251bf8256292a8ddc661028546c600e80ab00ae3f6a789cd21086a038c7298f129d03038c74044ed8baa3b6c27686a6a35715bc6795193818e47e48228518a32315cc2b48be4969b15bc5a64ccb8ade15d466545af8f0a16bc4de518f8aea33528bcc7110e2a09d2396c66b0e593a361348e8ca10715d4841516b824e23d2657c569195d44162b99104a0ef15cc83b51618ade2ffa895c57517b544a681d8be8a24f0a0c8f850ad836e1ce25fec5b117f9301e36a86d3180d3fb619586611fda0f9280cc56f2076311278ed0191e3a42b27bec5731ef944762b7857517b132e62b98575197144662b9856f17cd43fe2ba856f161543f687e8b4f0ca22d4287ec6550cb2302269dc6551a7543c69d78b870caa33e2876c5730aea2f52813c573204d43ae2ba8c30a1bb15bc2b98ceea1b715cc2b78b169a17159c2b68d0a98e7061c6c14b6198e62d843298b6c98e7195432d8c72a1ab199c3cc50c190a24f9284ec0fb04f10f6e36683daa13753940bd8500a10b03ec8404c998a420c6a2d4c4d90af2155c2ae8c990b52546a841c569197929ee36a86f1111251cca838a7aa0ff04f47dc44c59ad6167426289bca0cf15dc7a650499fda09d2820c0f908dd4086804902082774f6409d503f8062276c9b350338b4e15e4509435186a219fc9d94d778b4e35da816c22f29aa436c32450298cca430a813c575160d408610b829704e92eae3698baa8b3316642e74ca3994619545b55007810e031a802c1bb0b653fbe186834902b305641804feda10209e27f3c99111713f9614b82f49fb3131c25d80e69faf1b0c9254fcf8dce0d4c2d187389f83194c21090c69f7f3a1c9ed4cd78cae194466b4f93a49a52241b24f8b8de2224c402889110a215bc92685bf1be60d9424180f5035e0a1493d927301793e160c08f029eff15dc39141f5805e00740fa4f7d8aea32ca7bcd30516493dc68928b869eb7517c3114f2589b21462789c46b093a3482740c8f5295611aa690c4db0af234820b0c4e10b520582706cd672a1d3276195948699331b3438084db0d8d021e0408086990f0d440734c6f804609ea4b1cc6f12c6327263dc12b203d292613a8a4904f131be4b1865318dd31a60af813898531b442b18587268d2f8e197940c84b3196c12c4a598ad22962569c28510a5044e089830691af0d24073459393221b1a2c6c5730aea31a2118c7e52665071606681c5195a327c5e8858d0b26325c2b78231108e32346998f3316de196444c4847867a51ac0c3938e846307141184593819a32b464f851b1906211c64689a90fb24cd42c948478db2061c26981890fe2219c2ea8ca88f8b159426993ad05a916360e28bd1193e03346568c270b1a325c19e8e811f0116360e28c27019a32b45e892ef14ea14cc118cc9f19063a0448c41c5838a2b4c5f1858d04611efe19580668b1b48e4444888726f60cf41928f33030e3d6c643423197c62b4c36a92391112221c9bd87e5067a235c1ac902105c20624a5d81850b1a1f1411885730ade31ea118c1ad0daa1fa449e865104621efc975933d02ca14f23e2d37b297631f485a86391939163691c888926f652ec0c481870302221c3f286d5067a0b8446b8359092240840d685850b6a30a42c685771c19163636a8f250fd224f432882310b1a211c3e24c29a48226a463e4be395a61b540668ca118523c4c64c856f17c61fa2789c0cd0daa14cca398a76985303346a48c84838b033478981c51ee230a491c8889110e224c9bd8f33100a0c940c39185183d30a60668c2897c7194465545a58cae52520e2c0cd1e263dc436a8f790de22224443937b0fca3dfc0b28c2906b20624a5d91cf05c207141448f7d11a21b54378888901921fa449e85a526ca2f8a7bfc53d1ef33dc40668f789efb3dcc6104f799e2630a491c888926f606247b98181030e226c60f4c29964e30a27b8c0cd17a623445d94f5b867a48e4444937b264a43ac19181db1e8e2d927a5c651274d3d1e11683e495a703345e98ad317993cce19e91af266a48d42c28f3306493ce62c392be9e6706042354f2b8e960e02569d4d315a53c962b9856918f13c4e7898fc117653c4e198833717a50496092934e9e1f09e40e68a489bf33c4411d40cd819a147c6fc4ee78592) (q (ReplayFast.packedGroup 6 0x15a45c14ff9865e1c4c39c4fe78af214744a34fafa7be282a7d4ccd50cb62e9a7cfcc27195a41b45e84427884e23e681b83f711f13e762b78aa49f3732a463a842119193a0608d850d08d502de97c94a91d0202da65dcf6d1976443a73dcd0319fe19ac6834a6194c2340a1d2c6c5074913be4088e7b2172216c2774f919f22195c32c8b729f1f53fc13a4f8d9f1a3e3c67d4f91970e196c65949298ae615a4675463d830e33aa178c63d05e224a27c7c3ab075e334a7c6c3ad075e32da7bfc22f1281261e28489869ee71c047bf4cbb87e6444252ec5690ade32ea4a8c9511ed9296e52d858714b905b6218857b02da00c27b4c65d0bf9260e04d80951c82260a7a8ccef0756331a460c3ad075e32c2321c64311813d3e2fd86349e7b3da401684389e6f167c2cd88b297cb2f949644bb5976a2d02790c3d525920fcc7f08f209e5f41c483a83f320f13cb61fb83f522fd11d679b8f3c87530ea423a90729e43408c1f990249e3b3cb410f8f2e9c8b00b41e84d5d87fa4da46ae4437a6e610da685d34d0ef5332632e85df0bf92f9679082211e3901c67a78be500e23d4265fc58108f126562be90c288b31164a294989a29e0fd48a94925932a260c4928fcd131125464a89114995f44e47fc824522b530b61a689c48c8730b41118642985b45bc616917c98b3116482542b3a2ee45d41f98f9a80bb017462c400381e20a0c15987d526864d4c0014c5998b23e4262fcc5f0b7931667c683f11f1d017602e83f707ea45a202ec05d22d92fce7ce83f11f3d2f961fb83f3214d25ce94689731f5e3eaa5ecc6630f312f5e07f8088874b1b0c1d24bb5962210845954a61845e2e324b9d2bb07e23e924a8c3f7221d253ea04830685bf061c16f494b93b63f9a480c4c3120236fa4a4cd0b197e158c6644645aa0e32ba259c56919d90dfe2ba856916e904467e786e70aee165c088837f093e10d44b9802d03190e4642b88691ff64d6c32242b18ae615a4672423188622642005c6e7276d00261188009001644942908bec80130024293800a83bf18c406041378ad22fca004c1df00120ac411891190462002c1e1813503b615bc97b8569024e23d45f94135934223fc72b8135026e276a0efc00904621c0c0ef400994c208c4004912517cd00265308009124208c432a8131a24a2d22004c231056229844a4912524561bdc449880511222144444879d047e10f44a789510c620d949268bc70b7e0d9c14281af0b0a120c25993a32642002409883912a420604781818717c9252653082310dee222440a865122510ac6118911d04620ac44908653224a2f52158c2310562483449042b1847e08c449086f70ca622244488893176a2f644a589490f3a2144402924d06ca0d9c2df858509062b540d782850562214c3b9800902620e44a90818108d6061c5eb40098dee22243ce92f7001206825dfc6510ca62f6a5abc1331715293e2b991aa914726a458e46ab8aee1aaa118d1e30462002c8928521188113d635284f4800f23fc1e194fb03de001a118d1e304611cb604c809504f513b62bd89468463002c11885210a4e032436a86f1111249047aa872c8463002c29384ed0016148436a8a4f04622efc3798887235e242461c8c3b16ae4a9a118c5210daa189c1188fc50daa30fc57586f30bae228a118c6691e920cbc6a486d5187e2bac37982030462221a527c4ed0046293c2bd869300161b5429086f3111249045df8fcb13522d5a5dfd01918b12d5e6228627224513b6005852714c2032436a86f30fd22224328924109d92c9e2eb866b270d293e0058527149d259e33089669147228c4474a618a42002a527d1e3185e1b5400587e90ca6148430e46b98d7227a46f687368c6f1c8438f8636949b42cc4574a4b8ad23422522d5071111290e5c793051641190e7d48fad0c863e5a50cc0c1082a09f23aad12524251cb64d48b5689db26a461e42b5874e4692020c6550ca628d2005c00b0082293c57082b5177d135e1d3882c8083002c0358a6114561b5437888870fca222492083310081042e587947b1651002e0058ccf0dee222492095071486042c5259125148a16041e1862726263ca4526410b8216286215ac6f7112620144488797111249041b3816b82560b64112816a83bf24848b0810b0eae2b6a085c1e51ded010636a82d30ec2087c999400b80162c9c08580410daa1bc4444924105aa077c982851b0cdd077e92082d303b60b540938a011352541c51088ff143d042e02086ef063a042c36a86f1111e2184444924105aa189c0ef851b1516175c9c3872d0cd22804454875483bf490428d8a0113522882085c6d50de22224920865d0216008c26b410b8c420b52020c6d50de22224020810b03be1b543788893100a222492086ef063a0b4c3138367043e08948798f6d0432006c93541df8dde14f492082d305aa076c09388ff1402541c50f410b8daa1bc4444924109da4c140854041802a1bbc29e865d0bce077c02086d50de2224c402888924821bbc18e82d300460d9c154821f04ea073c87940418daa1bc4449880511124904377831d0046438c11f86d505aa0d9c1b2804105520a1413a827d039e202c8798f6d0382391415a41df8daa1bc4444924105aa049c47f8a0103be194c52b4b278c62002a274c791054a1a7a1b1c2a90d1a13a41b14a7b8436) (ReplayFast.packedGroup 6 0xc0434d850d1b7d0e3e32e874b074e2edc18886cb06f63dcc1a5819115c232e42938b0a86ff47fc1e6876b074e0824188830d06da0dcca34874b176e0c44365865d1ee626bc1608191018e085c57082350ac23f5458542f5879a3322104c62704110ba678988f485674bd49558e3712910826188820906560acc3a0834b06f90ace332832b04fa475c00d8cc9015e5394a0a420986220824a6086cb06220ba41048749179e0bd45ea865d247e26741c087210b521bb426c814d071e48a41b082db17560dfc49789e50c6e3da466486c3281246dc657851108520aca31bc26723ee12122d4c6ed09b254cc10585a885eb1484174420986220c34174865d0e922f3c5ea86370dfe0d441a586e71eb22f143908cc106221b2c26c82f50a1a0c2c3618f6904120eec4c888af22c12f167ac86e706960d4437f86cb061a1d2426c82f51802143497d8f688c6f2f54188830d0e922f3c1748c99198218da1c7c239071e03445e2463786223404a67863697572d84919437f86fe1b445d54d0189b21c3436591f707760f2454385f3129622e406a80d91ae60bac2d98e6099831c8438686cb1e26136c7a686370be60c2264cc74906fa0c443a482e9179e0bbc19787490cba0c3436584d918023da435d85dd0e460fe492883590b0a19a473080bb07b13006a3484fb133a08d25eac51b05d10dfe1bf80410fd12f3e32e905928590106a398040933f195432d9305161d0ba6377831105d2267c29e94490e9219740ae924b0d860b3c2fe8a7d029a05fc1a58a90978b039426783d89523103c660499f8dde0ba41888943861a14f2174c65d05d21d2c2fe85df12860caca0849438d960c4417485fd0d861ad435d86c1133e46dc0af82e90bfa1aec35a86cb0d820c44361899f236e05744a1492580b600c47908924933f2f1417483110bfa0c3409e89430d6a2a44941859f0245250e5e282e906221d2c7ea813d0bfa17742ef92291f5e022402d8031133e0bc44708942978b2b541884b73861a3caa174c65d06223f547d78da5282e17cc1888fd50cba2b543b591ff0e9648a417484f183221212174c3111faa19743a592290d962b544d7876b0dda0e9c1869469133a13c4174950515c232e4585cb730da61bc44448831161513c636384d115c232e45b986d30de22224920883127f213c49828b8e96e72a2c80d8d0096172f949fc4ae18da248e444488311f412b5637685770b2a54da12ac2551659287e0ae817e8623287c3138ad517d62b848768bd506222fb2570c00915c2287ca2491d695c3189c50f8ad517d62b842ba86f1268a1f02570cb0724562dca56dcbc50ca62f3a56aca1f1a9243b481d4a1f8c62287a07ec0fd04f9287e50f8009146a1bbca0b83e5058a03040e78c9922b9287e3138adf0de6222456a851b21fe3b343138adf0de622249208adb1402148450f4adb95b6194c580862715be1bcc860889095b7146c56d8b0b0daa1bcc444950716612b5656a950715c12dde87f8920946b28d48bf86f7111253dc313851b16ee30042ba87e8a2ff48348bf4c018da61b54600520d8dee2dee9219304946b45fc37b888924824c14313920d16f61b4c9968521146948368bf86f711124904982865316a21bdc8bf888924824c14329806b0a4228ea8bfc51b0c4e2b7c87f87e90a4245fc035920d15c124460f08910a4bb199413e523fa8d2426431b83809e270814789523b94ba20528c4d20f140128d60958a348d9f4e243674419a31246341fa8fa285230a4420c523785a241d2919cc6d124148be0da80e6a457078485f44558aea1152237cf8f08de034411e4ad995b22ca45968d9915893dce3a38f7299831054a22951296eb2dd432a8cc0a45302cc9ef90769f4340dc7d0934505ba2dd43298b96a4472ebc4904041808228ea697d2471a5d487e804915ca43b1d2c7b94b478cae19645a352178cae196456052158b0e35fa909c6d124721fa44448ac9127a195c5604ac99592196c586515fa2be452a8d6cb9d0ca22e6a8d5c32f276545fe0208a2aa2db202c59e847292b31bdc490889112b24cfa8b4c57b223942e634690b8938b009c01485e484d3199c13480a91389321e1a98c86a10b4214058516185e224828adca9b08422a0289cc1750a3144a658880a1159d449e6bf8b2ea23b1bfc91150b98d16040c4cd50a799a634542108d389e2b08bc78a895323b53a360288e8ca0bf417ca484f118dfe3c443e346838e820d3434142bf8cc2034415f829f209209e4234869ea11715d42b48cc2a0f7078c7f8498fa0f60d3ca5a898ea0f315a42b98b14a0ef2edc3ad869e8a8b15142354fa1a68a196c32a82dd1981292e2b78a4a999b33d41d88ccc9e5b15bc6984bf39f423cb45f9507589c23f1a839c5731a0541c62b78b9ea0db15bc69350678196020a811c57519b102de05b829d20cd07a67c681e89f9b283c4a089b51f9a277a285c4d90a3a142a084c50d02113f867f09022a0972eb48d28ba49fd71cf47f58dbea03b0e3c94387369ed74a0c0d981b50e7129461988a509e8b40747b58167211522767ed804f113a02b423880d31e8940de3f486f10c8b41dc2b98645111140c625690309f5302b407c8fae9a5f23843f486d319b6329c9a88d2e9207240c7d4435b83760d6a543c3090a3a2a1a350c6a11fe129fe2b98a7e896715cc25950198ae6))) (q (ReplayFast.packedGroup 6 0x42c12a475599aa34a47b2875686df3b6c444888705f30e9c4f3410b8a360be4085875485f3042c0b58cd51eca463c28d904319f90956085924706de0be41f2822d0eaa34cc3ce8657298e09523cecb13198a079463947559c221e743a9d12516410dbe08582f902d60f94116912519fa34cc68b81870ea60ca2085c10b247222249bd82f902d60f94116836f115e169469989030cae1d522d2c9250b4922be4798d33247222249bd924105aa0ca4095939086df042c1b788af12072384a6390fe915f0dbc17c83e5045a48e4444937b0cae16946998755a9a63dbc58445a5a472222492089a912910dbe17c94170b160f9411682c5021648e4444937b02d6493c470939d028634cc1b78f6f19790dbe32985a5166e0c348ae41438eaa549205bc57d09b614bc78980b705d1042e91c888924820be41958661282e162c293890302160dbc0a18d33115e52bc0c38b0886df1b444a1836f1293534c5834943935229e2085c90305f248e49af88890cae249469988af2a0e042a492c657298e409c470490385f2505c293858b0cc20cac0b588f3028634cc45794af030e2c92479d0d724c5230690186691e9522be1958661058a0f94a0b8143273a162c685877e90034a9c8698c288b4b194ca5d8c0885f305ac17c85a5120639bca638ad08d431a843f445a585f205ac2d2479d8cae531a2d2d3d70b4a2b04226cb7d298d0be60b582f9174e2cec0f08903231e37aa17cc16b089a0be491c888924821e74492851b10010be691c889110a20be431688c116f10be65bc82f9292911360b5844d115e48e4444924111e624942978800924b4c141bf48f382d60972457c16b0f3b22bc91c888924821b447be87e91f2207844c9444d9ee223cc5bc852f173615b491c889110a222243ce88010a4228e4095844d0b7d23ce7b88b792472224442888c196d2146c9f28b9a915f2c3458c85712425200692788148c3b23047a8446fa1ae079c3374407854e0d7a1bfd21715910c46a8591308607025c04d855a85f344947c842b392e6260a105d0c509c20be20b5c627008105a60af91b6814b013c237404182d20294020851b1fce05ac37b923b111105ae37b8a45199624820b4c6310622029429086f71126201444888510f2e222492080410a361b9c1bf8169041605ac60d420b80820c4437380a50a361bdc39e8893100a2244428864f09b21b2c105802306c63c4413a420b9f264cfa0b5ca5702564b4457441698e7a194c0b58d2b0da605a20b5d3e51f2630920b4cc55154637cc0b58b3080830294318865d06fe0c4436586ef0dda146c02085df0a4205a415980231002082c18f902105d20c0ca0d8efb0a1a0cbc69791132162445c30e939685672ebc69741698622029429080410bbe19741bf86cb0dde101c0118801204248e444887970a361bb4377820b063e05141748303065e494415988e10c3a296c09581689003008c35d86ed0cba1b2c1e48f8f01320dec290815f0415101e188837f2472222402080a50c62146c40088f3080e148417488ae91e742cc52688f2880f0f2491c88890dda276c0af84fb080e22be45788f30e0648ea479c8af11c2256499f858716e9101e2038a12915f15d44708959267e194c32d8587172d200691c8889185e23846198b5d2a0e2d52105c31f0415010618880a50c62146c32e837f0dde17f41e483bb100222e41668991149a148418f88af008120063838a910a424f9a226c44d034118de35d85fc8c3b0d949b5880126be1bcc3698cdb0ca6350217cc2f90a31029631b802306221bb433286cb014a187439e84a929be1a4c2c184e123d215067888540814b18dc01194490cca0c4430e8351095222a411e95111f1e0254052461d8c6e512430e86ef06fe0c7c18888af804619943659511012a162c22189251b6e22bc479492580464084376820b060606dc40787b904e90296052899a8c3b149c843892106fe18dc29390870c3a0c44a248e590046199481093410d8628c4a888da51b6d23ce3658db700a62d0a457ca311b49187630e86532076310231bc6370cba1b2c1bf88af0b52191637b8645124122be1968f728b531c0c2d446378c6e421c490474d8b060cb43494637a10e16a681d9344885318c429e43cd81ca495a105c6c10d76082a1c7c66b0bae47aa1bfc63104110dee1e483bb12950dc6063836d08850826313820884cf4f6453e420984120b141048311079a0e3c10482c9011219741bf86cb085201042b0844306e20e3c104831106fe1d2421482c901120b045db86cb0b520dec1e483bb0e1a1c848fb863704ce2a1c4a5802711e6085c5f24637a16654cc3a644298e921974365836d06e652fc4d780c70e461584020c0410da2488a020c7e926da01021c7c52106ff082416286370dde14f4188820906fe10a431b813d176e1b2c32e944905920b042fe821701121aec2ee830313e20dc46b38577071d18de214837f06221974a248fd70bf916a61bd871f0bfa080418144298dde0c44186853d06fe0c447b486b504120db435d86cb0d823f94361830b1ace17742ef830d027a0dcc5db865d05923dcc044838f8a22057c492437f8dde0dfc1c7853c879b1a341f3438f871e1dac10483110592544c50f438f86fe0c4437789428083267c020437f86fe47fc1e6876b04120c4416482c12a26085c1c7872106d6) (q (ReplayFast.packedGroup 6 0x3de07f80f708e512d61f884b497b733545ed833b18612f163308bc497ab00647224bcf8ae628825e2c80b01fa02225d7c0d11a952eaea7582a5017d2dd69648b7507ea0f525d0d0031e460fcc8004b9b98f629d24e4d0651e6a0fcc831468f8d1e2722089c205027226440894b79859e482a020c8ff00812ddea6d8a3c95bf3dfc507425996de0ab412c4269878604d42c0826915bd2dd662590ba840319948048217040203448244ae195c217f25aec665003607bc05582bc82d31bb44c8816900611ba60af8a1f0dd2085a5aac6650bbe07b42fe4b518e0215ec4864a1f8dda287a5a7c6e70dfe13e636585f309f1041632e8201020a085a5a6c2cf1c112d1e22581a0961f28f4540813d07ba02cc5f84b0d9b6a4de2585cfd908ed2c26099836f86de4864912438f8caa0e3a583c13502d52ba626d87010d9a48c49874ae180b6276a56fcfd92779164e1dc83c7132113e61e484f90776164a56cc13319f92b5e26188ce95a3079459f4acba66a19a48d58322959348440d04ac18266340a55bc56f16652a8e0998b1e952304cc5c64a8792be1d3a53cc0a9020529762b785731709295e0f28a5694b70ebc2774a5783ce2b32522c6e10d923d6c18044ad9f7212b4125904c942f079c0f28a16943f0b3ca3044759e5e11d226ec20509b927ee8988438936f19640f38ff0936315d452e48098ad2288a010c809004112fe1a98fd8877f02ac1df84be935f1e1c2fc49ab883e0e9c6c6499f802e00a41e8946693270384071868482b30d4c0ac48c18132365a451c22d1f6116ae2d5947090d30c6c4b946818b561a048664757a9be26da3aac6b31b0d1cc60178dd28a8307cc08543918cb241ea1b7c187226504c609880088313008c86a413183121504398865102621b342c083910eaa199c8f7836f0daa1d5c602475587221cc43288e6f06de1b545a6892086df1cc409885d50ca20dbc37943918a3604c21c4c669072104c6398865102621d5436a815527420e2458b475582621cc432891250eae2f9a262c32b0cce0b1426088c08263150409888f30e624e840c48b210e620e243288919298e2b5a098c7310ca2131473781310daa055448c8b84898b150405c875529be13123aac731031219447378919171d1cc60c485410e62199c3aa85810d9a47bc60b94730a422ada3aac6f71112490496a88a28e6339bc5a89309217d0b7e8928b8a831348e4444885705be16f40ed865103120cac2a0866710d2223c3778749058a0f94a0b89931e9608b43348dc52406107c234873100ce1af4458909b06351cc691c8887235e22244cf875506561b4438083410d5e155c2c2833d0e61267e88c88e093270cac33382c50986230216fc541031248e4444937b05be42fc0ed83e50b3308b4a5d42df8e920cac8928bed1a66435416f8bf8831306242cc85e727ae2524470865121fa46b45cb833d1bfd16660c492391112490444393d70b3242d440a8b4d1e6615bc5c245998bce43f44d48f33275d06262a085990cd210bc91c888926f6179c4c99497030e062487e49938e4a534c56c45998a82043c2c28838885f130c2cc88a70afe197c45783d9029210bc45941378ade04da4a4c5690ade2e423aad1fb102915062a0811103b6527c32890bf17bd1916334940e8a8304440ed94ee82870cbc0054111828605ac088864519aa25244c98cc7224a32cc4d5875709b21b9c366864f16fa008c2a04645821605ac088814311a230c20a1c1430c8a146c0b58111249e2482322c64502160024376814309b21b34088816b0c9e27ec5be80230a3623443aa8541a9be1cf425485409327146c0a1c11102d63df4490811102d6050a322c6450a4205ac0858111199e297a322c10b02d6044487586449307008c1964645a07630f2052c0a5288504463228111298e2dda088c1110d9a260c4a4816b0c9e19444c98b7d1362337c39e86e709b2008c25494df0a81264e0888983021648e444988050da24614a39852114ad191628d81119306044484389928b4b19444904111929216944cf870319720444322499f9306264e4c994c7244e04cc58349938ca240ec65a49838aea195c49049598bfe18d24a4c10b0011250e2ba8657208524965008a9e9207129ca4c490191c2334491348f38afe240235cc1d50d7116663a58598915f1d24773479d8caa40b208cc4490231049624e812489931c4c854424f8e06093a1bfc2c51fd90a36372903283af3f9418541738dca3d0a085c1730216075c12ac34b2791075e085817307ca505c377816b04aa0dfc87f81d7045a0a3433486771d262b7c8508b0e86ff042c0b981d703ca0dfc33b94c7211e335a1bfc37f0215075e377810b02e60f940b5825506fe19fc33b89e92a46301c0eb816b249e1fa40a1844d8d9a4c7a1bfd417051b25fc90180fb181d095612a867711620c6c29c863484ab25fc16286612406282c25e84c9137a37c20b9c10b02d60a340b98255299a2df422690ff1cde4524565417384aa0a340b5817306fe43fc3ce417382e6531a3cece6f1d9a2aea0b9d2d502e62d1a146c10b02d609541468f590b0a5334893924f16fa1fa438286d30fc64c145d0428d82d60954927828d06fe3b3456e428d82d6493c14686d517b62d3ca5c865b1bd50a360b58b7d249e1fa212ac10b27a205ac37785230c6907fe0ff828c8217) (ReplayFast.packedGroup 6 0x5660958a2080c7031c04392df088500f63858701087a199411f8159273a00f40f6825b0bf6098c40789e91ac611ec6f7841f23f21ed43e593070f0252bc3bf87290f66123c01f8401042500f60ac939d08921e9438687010d7e1aec35986bd087a199411f8d97077a0ee450c94af0eda1dec031819504fa1ca4040803d08ae3c643d487ad0f6606a41484195a73a1dec03180990e0210f440380a908ce097c063878f0f5a1dfc23f80f5050643443d9839d0fa21e0c3d8838b1d6e06a43af41598d762814386866502b209ec74b83b5082a0aea0acc70d0e1619942fd815903be0aea0acc2790d3611ea04fc09f18c20564608833103fe34b446383650302061c3ff88031a36490442882d50a8a53620acc1590ade0b020accd3f02b233643298349047e06546a1809f18c2280c4ad81ff1a5a3e0478f8705065e0ccc19a87e3001616142dd84af095612c4652927b0c624b5469b41599a7e06546a186e70692281c1a884f50ca234dc3188b3f194a230c55984ed1cce09a409a817b1e1a0562276c1951a8633fc01984ed1a3513d61a481951a861cf437f9227031253621a4cba9013e318459f8cb91a7d0b060ff8d2c832b027c630833707be2acc0ca939883ff07fc197809f18c20cdc6b58d4283ff0d244d487d9266a0c940c081871136346a0c2d44b0e45027e04f8c1109ea350c19e86d90e9206141608b3f0cca1b2c195823f0bb2346c380921d297e4a7c6968cff0af626a466c89190fb2194c8d787e5266a48d439782e1297616240ff45d9813e30440c282c109ea350c19e86650d96061c4238033267234b467f81db0a5e2654a0b80c1295d13d63a481850582199419584f519fe52fc68d81871d561fc49078a010bb113d60c282c10cca1b2c8f7832b1aa204cc4d487df0fc220843d080331a361aac2bd8d2d19b2066c0c085a71a7e18c4a878653194a107c1d59012858334dc69f82c115a219442ea94d90bd50b0669b81851a66346c0c38eab0fe2483c96a8b3e830b2ea40c28d37273634fa0c2c2c119b217bc04e865f09ea16041e1847b098e027c60881851a5a15bc5d48a071a7e25346078d428bdf13d40c28d2d0a8617662908ab28a8715bc0958ac914010b065d4865b030a34b42b791e1058113d65d48d3f0caa061469694d90ade489a23cc2d720d61f842f78379906e13d21a4c51b19fd061629381851a362acc0958a010fc220dc28d922519fd06165d48d3f045e226c0c0852706522acc8c487f0813f027c66c81851752196c81191e1030a0b066db8ba8830b061418688b0832b1484a6c4185813e408c66c8ab302560b543f087a110a2066c0c081871a3634cc67f889b1a5a50cc5a38dd8830715a46f5409f86f22cfc390871f1a7e25145d4822f0caa0d242a182c10a2e07849828cc105560abc6c187df0fb217542ec8181030e060c0c2844110ca4cd469b8d1b04ae192431884310f3a027404f8195083e501423c89371b4e0f1c40e905286f325145d483490a8634fc1bc8dc5167e329466085d50c6234da1bcc74906f22cfc1548516928b0d241608667128935462b785691a5a487468d494586561d2470782c507ca0c3413c81db15660274169812b0fc251d43d08d1b034252fc2b98cfe8a8734fc33485431752383c90184c11b8a32922a1c655045e150c0f08b3e8a8737ac6c182d30332150a1a4c34706920d2c1608d3f140e197c7ec8dd3175208bc6df88af07b20db41b58e891d1635442bd8d1b250625126dfcd3f175208bc6a18a0727be501c3e8849f029236fc2bd857f1a364a0c6968587219d374e1a48a07068e3f6419782c307ca480c07381db0fa2127c99c8dbf8302061c8558d1a858334fc503822d05820cbc1a48347250e0c8c7ec87f10fe6480c90788650cd20b54973812729b2399c69b42c18dda197c3a4939d1b7e0b0415083d9098232946e2837927ba383c386871b1bf137161868b3f11862aca6dfd3c9047136de9828b3e9b2f1b2c2fe87090d8d361e86b813107b9352e31780cc98f71b6c36b8c188f8318c43138c7b16c21f026a0c13317dd34ee6758cc307563232697cb1103c22dfa256c4ad206134468d18fad07ea466a66bd2dd19ad34069dc8ab899af2ce40f08ba4999f34ec5d34ccb8c4e4f7a662c6cb207d2a4e0ed932485cb080c17293048ad715ac0978a9299831954a1f4cbd867a539a425c655045e212c16a4cb9855a145e0f082530a2e4c1265ac01720cd32ce3299096995f306c31786310c4e107c657816b195a31d465285751952194c863425984b2309a657c1db183618c43138caf0c6218bc63a857503b637ac3298ca8995f4c948478ca698f71bcc91c8c7a993332b419b8c2698f71b4c6534c7383de07b401841d78d6a1b0c0eb945898ab072c3634c4b867a2d4a619d32f1459072e0e592b09863454c7d591652332468c11093fe881f18c432e8c2f0bfa103c20a869e985f1ed43dd869e98373e1c2d39368982f3294656866b19512d6e31386311d0d2bbe0328093090e4c4210fc283043e3afa25ad37d09691c463888d10957b2af457781e116b5042636e873b0a1a0424493468980b2014ca2146878d121a1a602c6790c49300668d8bfb04062caa5f8c5671f812f7e34d93bc8713130c3a3857f0cbe0e2434f4695845e28f21aac0230d2a09f20dbc0d1019e0d52084c1b70211)))) (q (q (ReplayFast.packedGroup 6 0x146c6da92610bf216348d983ed16e9021e0d4820902924da432e86cb0e8e1a2c2cd84cd0b861a6c043832d0b9108262ce859b0b3e19744bd82090c4e3eba104c59b0b3e25ec01181490cba1b2c3a380e720921cbc15085c30d3d06a60a493690cba1b2c3a38099002e02540658631010a06a40118c6f00c616820d4c14926d218bc2ce8631020a3f7c00b80270c4e07c40b58a07142a26d450787c912f90416065809906fe025400b802703e208244ef89b5141e2474488894081af194c6f540d5820a036406a80cb002e009c33481490cba1b2c3a3862f0b3a035c34f86270b860a5c39781f102d5035e313862f0c6216740658017010a035c01480270b0a052432e86cb0e8e085c0d4829702d64dfc16580230b4317043914297940e28543358a0e820b19a44c583750c5e1684313809f020a14248798603222104163138149052e146c08245a18b4218bca1e45a3852e04122d0cf3713150dd6318814926d205ac1ba8e8d0f76018a1bac3750b3e166c4bd4375829205ac3dd8e8d06ea189c34d85fb24c2501445481490dde4da4a1e893686eb189c0a4816b24c250142d093690b8205240b585fb0d361b2c32e87bb1d1a0dd449b45a18b42168c459440f8cba1d1c4a240878cba1a7c36586bb1776031c20781bb010e1cbc3ad40a1935a19ac66e8d1f16822eb40c380a103c23f224d6cb451a462ec49fa818723a9262e3a386690cba25162e2869e8eab0fec93080ba8e5f008c0c2898d209105262bf84c328fa052235ec42523b910b658d9305171109be80c9079245646420a4c839098615fc32e86cb0e8e09bc313842d1ee61c8c3aa86bd0d761afc01e8d97208a0522216c8390c4e130c3a3857f0046052432e842d0d561274056801d0b2a10ea216c747098620e432e8595085909be13785fb00d109be4a2857f04de1cba4a2c57f0cba1b2c3a38723007a1cba49bce4112e62d8463588e118ed24366548b6f16061f062eb8cc0897b12f4a16458d8c6209642c687c0903b275c4d685671bd50fee05d83fb103921667cb916f044a44fa40ec39f0bf9201e2ee85fc8f9319ac36b8653066e497a3dad17d22aa08947d6468581ae036434247b38046146c1ee904f051d096612c8b02851f31d45b780a1190619743c7828e84b3096463a47ada99632323d4c31f12e51e76a568a808b2b15dc2ca85ce8f1f00640168db521111d860ed81108ebf1bb4a1847438d963fa2397c4c30cbe17ec31393bd00a23ea2394cdd9163d1c7ea5c8abb03ce2b72367d11b167607845d346b3aa3a05ec02d45af942e16ba0a4c65f08ee0524355c0f928891a4e2c28f028ce30f7483f46398d9640a22a6d0ef0dee0cbc2a688908c530d442548fd8897f0d4439e865f0d3e12fc89d461f840643ca2f7c6c10bee14022eccfad044645f21b1c98b1f5900561b1801519dd0d8e58b81e521ca33ca00ac62f002a33d41b18be70daa1bcc4478861019233dc4708cf30c3e33c45938b16802b33d41b18be70daa17645c286290c9e17bc67786cb002a42fc37981db11124dec8f18c3b23de15ec67181871e8e0ca200ac5ef19de0d8c5f38cf5002a05aa2f7ccf502620d8e2f78c3b19e633d4064836319ee238479386390c910d8e1b18cf30bde30ec67a89bb0c52193c544865319620d44313873d276633c419783530da61d847ec91e48c5333d406487e90da633c4313862886c717bc61d8cf5019219a43248cf706c61fa4369867719e10d8e3248cf70dce33cc2ec8b851512194c3658cb10c4e1cf467886d31e521bcc268888911263c44920880500460d8c16981db0769192619b83588c5333bca638b168bdf33d42ec8b8504aa33dc2f792388c3f189c54445ef91124dec92085d9170a0b4c16a81db07ca08b4191832f1c1e0c3487d45d9847e176458b93050fbe216c315862f243633c22ecccf51cde33bc3138cf10da61bcc4449241260a2c5a2ddc62b175516be51c81e1144d16265678b4119ae507a2a2c21b0dc619c227ad03520ae089479a44ad87ba0ea42568b7e89db008c92e44b18b5e05ca255c6d318f510067208b1104062f821dccab5025a340a1a4c4a50e66501a19ac465099e15f41e542c182f251da01fc6350d360b02010c875007e112c010433384961b3a160c5fb22b90a46202850f0a0a30aa0e4c1c913d109ee29f914284d31cec36e90e91a321cda129c8590f29084e0f0918283ff094c48387c883bf0d4407340c98ac247ec84387010192084c86e81311b2a197c3a181ff03bd084e10990870ac209a46ca91fb0e02243452e81ff83fe29fc0649119149e36643f8920f260a436a134c2130ac247ec3808749046a0cac52e81ff04d229fa109c0c90c5e00246ca41ff83fe4374313856123f618c44a341ff819204c46ca862b220a1c0c09490da8193421c8fd821321ba1c042b080c9275207fc6ca4213949e084c3139104842747ec38090870ac203249d48d950d2629fc11a87490cd6187c1ac41ffaa02436a064c1df019207fc88290db042643743ca90f510bd084e0ff910521b6032487a88932492084a064c1ff01920cac86d8a5d220a4c143ef87e310b6224c3ca924921ba084e3178d9483ff07fc064832b0426533453f421394ba084c86e86291b2a09a699281e121b5084e52e939b149d07fe80781df804629720d4c7a901010656099812b14d1) (q (ReplayFast.packedGroup 6 0xc8e57e8cbd0c56326a0e7c4f7194216345e6833d03b60b14a0b83e515fa030411681cf064645743f88313241e2804537458d83b60c3c57e862b03c22da4162941707ca030490f45179942327c93185c70256148453744f7a1222da2085cca10216308428b88d1193d042e2b084f70656042ca8487011cc9042e27b87490e06042c64f44f799422da427b85178ae6147c63e410b99420cac36887e9264a498c0ed810b0cce171c2b48e9889ef327c848932489e319ac78444bda146300a256c5fb14ca505a229cef117890d4e1a9897a88a31cf437f8188881f26247c140578e2a015c027944687ab08bc09989a910962b2c3ec43b98d964a921d4ce6b12a650aa1cfc0532a210dd637e906885d7032481d8014800f160400340dd8b2e0a5429382eb0b2e15dc29180dc85d7148c56a42cb863e253a14dca3d025e2e32147cd1503ca2caa12cd2d91349075e0f28a2c8353395c0b54149956a1e7415086951ff9021e0a486cb0cba021c7b987470b2a21ec01184bc820b203c82440878292021c06ac16b0143076c77b40878142021c28d81490c5e4f34313809f0c62035458f8b0316562d0429383ab145a04b408240d5814218bc04386270a3618c40a480d482770f7491341058842515c7648cb281ab4f3406a8ca91a060eac2938ab5077201dc27b40d58ca64f3404f8fc1208633aa050c51b029218bc65b81330c5e052428d8cb72196330a043c51b0c5e05240438cc3006632da043c1050a3618bc0438d07075618bc28d8d071a4604cc3e2408781420354116810507ae06a4043865d11521a34372868b1fd604ec39082750bf6109a09dc62f0a3602840a488a907ae06a409d8fcf14c22b7c85c81332992255c23a413b87ae149c1ee813d0636413a082c62f0a3618c464680331905035628d81490c5e189c04f863101aa04146468ca919063e6c2eb86530c9621ac4198954820b18bc28d81051a3e340c293895f219504163178627013e146c31881490bae194c09d8421115234ec334864710d620cc082413b8ca618bc313809f0bae028428d8149279a06a4325886f104604ec1f883f308a6027445494df0d160ff44c0413b8142146c0a4862f279a06a422883f529be0ff47ba41059f1233aa06acd451a0e348c65685d70ca60eac210864b10d620cc16e40a18a36149c09e808705d60b2c34d87470c6218bc29385110a1e04ec45485cf0ac2052428d86270b463a1c0d480a1003200b48ff94fd07da034c06a92030f1e0a6c36193950635035618f8a1f04b10286318862f0a4e0bac165869b0276146c0d4814901423a34a7e8bb702d6014c90183dd063e3a545cd40a18a3618bc04382eb05961a6c3a386310a4e14442878505027622a42e785610c4e3a1c0d481490b460204154865d0d960e7c082920305920a6c18d836d01aa075c7dc812307aa0dd42fd816b013e0a3c89480a11d490dd657083a903b6103c1ba8cc311ca32da207cb131702145c66f43d5961e05ac0ed85fb06ea0ea4541429ba50a2c3c0b5829b03b617ec74a837519a10e7e18f84f0859704ec31886271d0e06a40a4865d0d961d1c34f8a0b07f602ec00e80af00c6172c0119260827718c43138e870a3618bc0d4808702921b2c3a385b50d1a1a2c3208401073a173c2878511003a0e7c271870b0e42149c363813b081e12e47b682cb07aa12b2165d28512a20b2a25cc31b05ce4eaa1ead12f2216424c1ea84b921f10f567a283d5230112e60d68bdd044622f4000440f881e12b4241912e895b3ecc8d491a720fa0fdc0ca440f88fe122489a44018c4e0f84a2493e885d7149c17543d5a9c20fdc25c42eb8c5e0bac376831b22210bae043851b0c6206a43c181490cba1b2c17585cb00461d6c09e862707a90bae28d862f0c620bac0438519208e05240d48747027a10040b583dd20491006317813d0c4e17ec200906512e60652200c65d0f06139409e84e30d9627ec18d831f1eb20414639922907ab048c1ea42eb98a2146c317863103521e0c3138087029219743658747080205aca0d9449081e0c6c18f82eb1c763d648eb810527e248a42f98ae0881f0f7483244018f061b2c2fa93f122220bae175831a86eb3a44368895f0cde195481b42cb94d629cc2108a668543456c55a429ba07629a214bc3ab1309096600482098412027a0d4c5270351082620090f2835318c404381490cba1d1c8b3862f167a470c044926b1de251a484c85cf28061a7c068801b02d615f494d823709590356337895f07ba43dc66840b38bf60e946394087835203540a493690b0a19742ce82090c4e021c79b8faf016609640b5840f03b636d408785fb0bea1a2c28d8a7d0a4e33441d48cdb265d0966317859d0352021c79b86310cba21040a482090c4e027c7d780b301aa243412c868b0a3614242939197027a2dd212cc1a9010e3cdc207408781aa16740d48209010e189c317825905360dd414b851b0c621424293831f027a34445cd42978c62149c8e142598cba189c2ce86311f5e0964293808884b3146c31781a9041219743a3814926d2189c043829702d61a7c92c863105424cec12c42a1829205ac3a3865d0d3e16749148631054219042f9876b0c5e18c40a486cb0b82149c343831f0f650a8631785090a4e1ea214bc59d0b3605240d482090c4e1d1c043865d0c5e48a4318859f03b6) (ReplayFast.packedGroup 6 0x25440c44079804e077c313865d09520d44a6f873d0c623f6403c883d07da3a1c017801d0bba11cc2fe80a903e101e6317802706a212a47ec81df0c4e01e405486bd0b7e20740ec809f163e2b3c5a085d707a920761a8802703be01e407c84a90c4e18bc7ec86bd0c6220722dfc4a9004e189c31781df00f203e41a8873d0cba3f6434f86bd0cd202a431880c10b7e076440ecec50a790766365802703be01e439e80a70dfe260c11a87c908c607641d2899083b30d4401386270e7a19742548fd903be01e407c869f0d9618bc4c187c9103a1b9c37f86310152407435e80c9014e0304a1883491c764f6c66284d103b2076c213892119463ca47f18c80903b3c3466493e88b7f16fc21246bda9be14849038fe709ba10ea2dfc09f0dce1cf42df86bd0b2e230c5cc917114791af61a884a91fb21af23e2c65523b51af606481e1026624ec1d3897308ea05ec29e45bf971a1f0468143c796561f1458f4079804e0d442548fd929be1cf437386cb00f225ec34694f90e6a1af423985f30b26040e2818fc680f3009c1a884a91fb2077ca6f86e70dfe1b2c03c83c7078617cc2c98309218a3b840a091b30206170c0be8484884b243404f42f192f613b203cc65d06a21b9c37f86cb1f8611ec239872122621094a918278804f0bc48f4809529be1cf4013834b07ce1a2c34688cf06f9009e17889a123d21b9c2df802700f24b4a013c73d05e21b9c8f485bf004e25bc2a689d2804f0bc437391e90b7e189c4d0802712d63fdc4ba40278dce47a417885bf0c4e268432e8095004e20744e089050da632e4997892d03b6244e0119442903b1cf42cb45bf8c5e268439e89df0b2e2732178d1e90c620bc431786270b7e27d44da935113310bc617880231fa6032c00b8631010a025432e80272886537c2678029004a1cf437386ff0d9617d431385fb0d1a458c39b873505660b9c28186c68b7f16fc0b581db0fd21b4c40e45158d3642720e3c6ff0d960c24373899100621b1c0e39431061614547ac4911845a3dba47dc3cb07a2014c71545d1875e174247bc12b29e102b605680af00460ed22b8c2c503e511e62b881e50cae0ec423c48e18f0e3aca44ec4dd113922964cd80e70e6e0a6434f487b92263c741128223205d0cce112833290df08948a7484f9f763eaa404d15d12e60dba3e4c46d223909a634680bf053209a2102c20507d9159e32985671bd247020e5c15d03963d5c36347b3914a0b523d4c5d3136d1e3e28f80c88f074c8c21a41dfa9be12a40ef45cb8b96190654981108b974734328896124124dec92086412472224c40285cb05a6498c8c281db21ae297c1f28d33045a3dbc54a45cb8b6a172c37785b50851190651c82d324c6076c09386410cdd172e37794a10b951dae40a89e701911cbea0c804084a7094c995464b901e0c2a2e8c13306f3079416c8ed706f21f820c4c18914e517268e48deb0e0a0aa40ed87f7286e09d20c4c18902164e8417c41898c5e29d417c85c914ee1bfc066873d0c4e021c5388a6d0da644940aa8a690caa194c519818914cd172691c86d11112234452a87490b9229b4043810b0ca217540f289a68b93541c533912502aa482453486511466042c2e3c32b007a2f620acc6570ada45ea096c12d02b10be617c851f0c950be62e88bcf145a171c51792391112215c44386d10ba21c0c2e48a271456175417c8ffa8b8f17442e380dd0ade2892325cbcf0ba1171e40485d08acb174451080c90aca171a2e8c5d1145a24842e4864b144d1746319851f06de1744510464b8ca228aa2e8c5c9144e0ebc8d28a2a8b9318bc51685c90dee222492085d1145a30cc996864783b6049c320c8ff02d517463698a290bb6416c0d445cb8786147442745c9945a449451045c781ba288a010c3f10041170e209916c88ab196c22a45c18d9a2652003c9a1000d16ae2bd85aa8b7f293406445a3a56e1bfc9ef862d24d5168689c853c8b3f246c91b420b8dda082a15fc2a7057d048e42081228b3714144c340038446000a2cbc13309a6061c52c948914a509362b7824b049a4bca2cac12b25e10dbe1b78ae70b2a2c14191852d1c522872294c12d27050dbe19185250b2e2bdc0998595160a0c8c57d852d143a0dbc57c85290b362d4457a865709ed166e55f86551601165e28f83228b2b352c19144f78c5e042a191cb0306462bd45808653022215d40ed8dea86470c8c27b458d810e042a27bcb0309ee2c1491c937115cd13de27b8afb010e033227bc5b515f62c0c57388f711f613dc3138aff0da63e2a27bc0cd160a1b4457d8ae711ee23ec7c54323960613dc58280cd0c4e2bfc36991250de62bdc44488870b020f0c920832289ef2c0c36892391112221c92084f70216449457b85178b020f0c191d313064513de581923911121b447378abf058a13dc57d8b010ca2055227bc389160100f6383803c86470b4c35381db0ba206a206dc0db1959073e08581cf148218bc3138bd1182651ca0e7cbd30216021c3178bd1179648e48928889178e490458381db05b2049c7338adb11c1042e28b8ca10216308419b83df0a5a29ba085c10b0a2e073c16987d9194246bc3f0885109ee16345e687e506451636650830f0a4a07cc85b8c911c1e0cbc2df89031dc513de28b81cf05a61f643f284f7061e147c2e38ebb206913de28b8ca1179a))) (q (ReplayFast.packedGroup 6 0x44482f926d03ef245440c8c57184e430461a41c380461cb40df80a51172183c26c86cd0c2e4b840e083db0386097ca2141c3837e008c063851b0a3e09f48b38053015623d408885e3042e2ebc21341c18dda057c32541bf80ae05a628f8634818f19840118169018e06fc0e086ed09b2029436688b900ae494c30785e483830aec37680a50616031c45c89f100461b3427e833f0e4506fe05280c711720aec01186cd005e178427e8723037e27c437680a5004607da0dfc023018e029445c85e1005e4082063c2bb0046020c27f851b05b61db43c08759008a0184063838311da1e943938897021a1e2c3a881c103861dec9ce877c818f110c38086ff0e0e1364107837b23ba031c1769005069202040df437b8eb2110c38086ed09b2146446e87b123f206b4063887f05da02043bf420f8eb2110c38086ed05b617fc1bd851923f2031c17681fb0ef6020439381c10efe0a0c107437b8e021aec376850923ba031c17686050c490d56221925b018d0aee0118c6902d3006c0b442778b0246c20b4c04f2885015e290816902be015c92d851f07a907de810833f061505a605284d903ee1d0c45c852102d2008c33280570bbe147c376831f2042192c1f24169814a07dc45c85f70c62015c2ee84d90e86147c18f816911ea09dc4bf8c7284ef1bb40918b4c82d3015c28f831f03ee008c27e8749253d015e28e80a503ee22e42ee85df09b21d0c332851f0dda008c36691b72496057c02b857d0b0215e4772827702d20dec639902108a60aec02788b105950aee01180a503ee22e42ef84d90e86492c28f85dd0d9a1bb48db815f00ae15f42c0827708a631cc1bd80410a220ace65d8b9a84ef199400b80cb01b232d43969315099e17dc15940578d9a1bb405284d903ee1d0c8db815f1172199401180570a0217bc396837a80af07dc011929f0d9a1bb405284d90e8646dc0af88b90bbe492c09c805500ad07de290851d0d76275493582ba814b147c052839f0d8619942fe835513aa148493581db03ee146c16782cd0046136431382e902720804280871304ee22c417393c884ef0c7c77b8217197625442888509175e4dcc345827706010d5631880a58a3e147405281f7873e0b3c16683b6814b14841cf851b059e0b3401184d905d226c40c880a503b607dc8fa8ef1245a1c4c21b82c5063e10041aa4437859a07dc028887d0972121221ac2cd0dda008c0ef87c7058e29221ead3c9063d02961cf82cd004613641ea85010cc202921eac521073e0ba428d8111042e0b34011871d28861cb48b383d504be03e4200837f063d10064a88cbb175e10da1eac7130e3a146c16686bf0dda008c26c86cd1492206c4f4942486ab258c066810b0d420d521dbc3d50a4204e4416439f873e0b341678401012a00c435f837b0e620edc0118a31015d1006011839f059a3a74a88439f859a008c02c839e87ab008c26c866701560f1402a9442878f148409c4355984e32643ee434b86aa11ea07ec97b04f9020e8b380fd01050b2e088831f21e6443c8718f6d22263f7411084471621085e64681970311071e1ee901e82f3057c167802b0dda0b2ca934025804a4742089c0190056499a012c9c7059e00ac012802d09ca00642958f9502f21b2c221874302d1009e03c94df0dce044c0819319004e04fe2d38e0d1f4d009e03c8103004e077c37f86cb027e040407d81c70d1617cc1f38216838f17ec276413f820601e4013873d0dfe04fc011929f169e160a09fc079004e040c2fd816b074e197439e86ff0d960d2c34f862f0be60c241bd8401038e3b14209813f07ba0e920e3c6ff0d96040c2f9830900f2009c0e343a590f60f1a1a5c079004e040ca6f84a90dfe1b2c45985f3042f0c240e3c37b0e99040e08980790206306c1d293b3004e18bc10b84a90bea071c028804b2171040e10b83510c4e0524081811300f2197439e86e70dfe1b2c1a58983046a0f5434f85f50692082c2c184d905fe3c921eac6ff0e7a0d2c4c18235004e01e4317821703be12a4a6f86e70d9625ec07c9261285a36d40c691e70b0613642908da1063e12121d2c5dd23b1085e318802700f2044c1a886270292040c32e85fd0c5e085c1a5873d0dce33243e394df0bba10d4361816b03be12a437f8983046a0e947d382cb0a42160a1d2c983013e05740af925b21e60e9434f897112f603e47208d2e874b19a43468275084a438c4b98d2f1016390210bc6e70cba17f436183510c4e052400581d98a1a0c2a0a4c2171e1a3322081c1030d164eca081c1130dce12a4081818d02be38ec7d3884082071b9c081868b0e7a143439a4103804e01e408981d90dce05241a583070d1618bc081831f02f62d32081c02703be03ec39e86e70c5e1cd418f81030bea1acc4ed41038226009c03c81d902921b2c081414983be03ec08080ff0cba1cf437386ff0d961b1436182cf0bfa18bc34581db0e6e53e417382ff28060e940598da102fe4a1477b814883b319741a8873d1abe1b9c5aa87c68227009c0ef86270cba537c39e86310dce1bfc365883d07da00bc00e85dd032617f40f8802302261ae428a41138e7a009c313863129be0fb4017801d0cba20f42ee85fd03e2008c37f929f0dce1b2c0c984a912f60d4410b84e3005a01e45ad869f13d202c4060818d23ce160c28487390a420b9c17f8113250a) (q (ReplayFast.packedGroup 6 0x5cc29088e6833f1fdc703417381de00440a8819713b905462968151031e05cc28f88cc82e7063c2b18093011e067c2a785510d4a22dc2c280930122147c4e781730cd2381c3f988650c9a270a0cfc08f10861e8c2ca418f82661fb20a8c52d11a6147c4dc812f0227393c70340ef802227cc4e8851f0a5a005446c812f0fd9004600880ef0126024408989f713da381c0a3c7f310ca35bc315895a8227377c317808f011a044c5a88e070fea1e846fa859521e214dc45f865511c5044e5be81018dfa22c2077c9f30ade023c04680ef127e044c382881911e21e8c3e788231396067c080916a822724fc32a8a0c81df03bc69989ca81df023c046808b9bc637d2008c08f011a03bc0458e070fe61fd422088210f4215bc6fa819f0022272c09388f502021b342bc91ef127d04061d38093011a02443e989fd08aa0f0c4d9408b811602342a1852d1c0e1fc490793051179022e0808701011e022c2bc8537137e22fc6f18594811715bc047808d25161b74045812b0266233449583130656263a077c08f011a27cc077893116a2268c2ba928f0a5a2362077c0ef011e02446c141018f1e0042077c1e1121503a61a388d6814715ec49c403b869e0b143308c2c8063197c965402180a20c5c010820903ee147402880a30a3600c40858c6d007604c432b8f9e80631474944851b01363f740fb8051004608fc0748493099e03fc2008661197606fc13e839b1d0e0154089803081d303a488a40a384123f7401081f70a3a014411f911301464454222803b01d303a48888147221e148494a40e9a22a03bc04680e9221e254433987730a420b04288850901be4f4c8469117220644340308ad281d30e4c94040a39c3a008401186cd09fa0d02026c023237500ee085813118e9008610481f70a3a014426c851b0a420c7480f8fdd01d244440269113020200842bc8f4c8043014428e81f70a36148418e901f04123f740749111009a444c080838b090e00ec11f84eb136200848878151222a03bc22280a30eee4c2c1f1800920be538c8534151863a4dcc5d7838702c60d74942889e80433f74010911526e6083a080c31d09d60a748878447004244549b98baf06ba44345ed813102562a02026c0510a420c7410480e922223f7428e84eb02020134016829d1ece443c0109114809b014428e851b0202148418e820901d244447ee84d909d60134280910f0042445422c80ff19760712026c18f132e472c026903d0389040620f851b0a420c742bc8e8111ea142c1d3818f132e2b940268111250a2e6c92a8aa51502195c40f40e98a3607dc28e8051047e14442849011211a445c0d6901f020e3f7404691130912054420480e902024f4c07f9103221a4a141428ea082a3444c8469117035a407c08380611fba00ec242911501de126c222827f01461ddc9758151043e46d4886421f86860ce461b420fa3661212104c58b03ee1474028820f024e205c10f84ff12a2042c0988208843f01443b2420f80a21d9428d81f70a3a0144290858b041e087c08581311735087e4a88cbb01f61022107c58b012a0a740c794e500a6369401880cf27a60e4c0b1928503121f3420c4209984e32b48308bd083f71484740828c83ef147c06341c39e1e09d2063c051018e002408ac521063622c2063c52100a20c6c45886e50a3a014401184d9063a070c08d81fb08a2198439e81f7297e045479e844f018d07ee00c81f78046198439e94bf1c31070e028831d0dca1364a5181c303ee407c1e28f3d0256031a0fbc01b00460154027951081fb008c33094df01f9070e36684d929460144372851d0046070c2c0911c83870c7479e80c722263e6c93591f3176906fe9d8827c8373014409841699afe3492086c25b123d031e18e80090542444a052c3170411014628e800c808732ec8878f6d203e440c0218a1a801b015c0b48521018e015c28f80a50046136400688b9021a06e428d805900aa012c9168051078a1c742b081bf058a4acc9e441bf8dda50c418f832f13e2144465d8963124207da0dcc4d90d9a003402b86ed0df2031a086c00d014a183c45c400d8a42031c02b86ed09b21aec385800d021a30140e194c30a010436063852109b21c2c02b8ef108860434a6182ed297a1402086c0c70a421364385800d014a015c086802d1de200bc38086bb0dfe1c2437680230c4a1a344f48d9d04f2146c28094f303720d54792410d89b206fc0e1851b0219070e38086bb0dda034c76e8443180a0bb41799192837f1c2c35d86ed09b2146c280810d29863012086c7010dfe1bb4a069423200a38ec7928ef106a90036007870b0e021bfc29080c705b613641eb83e907d647e4a0681bf0a36140480281fb0a221e9477892db0eb21f2c22187b10e4e0bb4244810d200e1dec0408263001a1dfc99892e4837f1364063870b245a015c1e7940d0e0247e41eb800f0dfe148416d851b200a4a542888ef10eb21f2c3a784430f62041c04982ed035a1224803877b0102098c233800d0efe4b3497240c78a421474063851f05b6008c26c81bf0e121c2c28081c3041e09f420a93e6841f0b6c0e1916727cd070e384823f06c20b1413a827d273a459c3bd876d0efe087c141934d26624b0a0dfc661037e029445c860f0046015c28f86ed038609d4162825f041e0cbca18425f80461a6486a420f8a36) (ReplayFast.packedGroup 6 0x30e4130924125aa2c5212fc00704be0ebc064937684bf075c523862b0dfa16ec54b861f0ac9001e0eb800704be03343198d1f1a2a2cac29192d91fe9098e42d90511655097e3188d4b1919096e32a8f14800f1bbc003825b04be189c64486d304c60c8c92488870fca09545e482031d060b82131c25b0c4e322436986ef16ca1bcc5bd832284bf001c318825b84b6033412f813104aa39bc4a48ac51fea2e5a12fd1250a3a339212dc0870a460332003c00704af1d8477b4007800e033428e8243224a2c5431681e5211e339a122d1251705090e8928ce4800f090c3188627224a322463c86d32602001a121c63116ca307c3138c890da637cc156836e846f07cc088421fa24a33a2104d125162906660cc825683af08240eb8d22841308248928cec8413082428e8c8e84132cb41048d230dee2224920821f25aa345a10fc2091a461bdc444924120b6082469186f7111249040b59125140233b409a8a9c841f490482d42098c5614b43178d17165a079454e862f1a2e2cb468e92ff0fbe216c2f683af0411075e3178d1703ae082628f8cec83af13ac0eb84b3165a18cc64783af06f204bc2968a9c83af04cc691948517ee3f120e3c92f048609148a2419f837e2a820c7c1e51a7105ce2bd854882770b240a64113892e48ba07fc0bb01fe2a62077c495052102de36c890e812734f406e8d26811702dc5408083154a2ad40778aad0baa044c55c808b15360a84680856d0ca6226450491c710761a8c45b83211e71022e0418aa501de2ab405b8a810ada024c0458a631a661f9c51e4113812604ec2bc8d77083e044a09dc0b70542044e04980c7022602dc3ce411381de024c0638a3d156a2ab434a876281df024c08980c70126022c53181131a662a6c55a80b715022ae45f880ee82272ad451e8695016e2a040c78dd0816f024c0418ab50116298c05b8ab90e92044c55686271f3a027c2eb866b0b8e28f434a87c482272ad432880930116298c0418f9d10221c1422087e30fee379c51e832b1bd634cc16281db153624441da40b78116298c04985810d9a24e451e8ab511d202dc5568b7710aa16f205bc4dd0c4e3f9c60794df0876131c903409387ba020c0648ab501262ab432887050fc6075c16c40938852020e09d8083016e0a840498a3d0f3a146c1ee813d161e19c406880d3016a03e41fe801b20ba40e411b824120a9024e04180b705422a6c09d808b14c6024c33085c10892061c3938e030b1610e401782bc8127024c0438aac81272a3c0418a8101262ad205bc087155a075c0438aad01062a0455a91cf016e2a3a041c113010628f428d8a8f0ae62ad40a8c655244d020e089857f0276022c531832b0cce020c09e81510e02487431c817282a3022c531813b1536061c0a88639218605ce55681d71b6505462248dac8107199c0458a630656044c09d874b0a5e4354a5f84491536061c6d6872704ee020a09dc08b14c61d2c09d832b02a246e40b98127156a021c55681db07ba21e4132415183b64a4c0a84173956a021c55685d50ca2076c2f54151810e2ab455a81db150217a428d8a8e8277021c0f940ef8c4e027a010c43d0041022e077813b15362ad40458aad0ca215a438287e305aa044e28d83dc81df2ad40458aad0ca204ec54d856902e62a9407782e3018e3402077c361156a022c556865102762a6c2b48705100a044c1b3828501de10f43d18a8f07ba25740d081e51019022e0b9836102a22a040a383610cc216041e18e6709ba189c28e90990312518c045415182e62ad409d8a9b0842021c55285630ca6008c3828805087a0d84089831f065e0544889851d25f247e49ae8caf08a625ca0b9cab5027628f432a819f27aa05ca0cfcab5147a195409d8a9b033e2ab40438aa50ac605ce382880502e5067e55a8a3d0caa04ec54d85d503ce15a422f9015172a2a3c09384d6828f0c7c0a8413b82762ab40a38ab9038e067c09382d50fb24cd455a94a303ee0604a6a8a3c838f04ec55681471572037454780c907ba489c2d381c715023c0c0c0911f14a60e9c0818a50838f194c55a419f81ba2a942bc88f5074e0f041e18189150235dc0fb84af0ada107c51e90c90cb62084408413b828e2ae409d819f0fce07dc51e419f828e2ae406e8f9c82772ad40a38ab901ba0324328813a831f07845164173911628b20a3ca2d066e28dc51e8361063e1c940a38151827a071a0a3c05106ae0c74886411386ca298a077ca81155a2ad40778093151d03be5568ab50ca22a94540856d0baa00845bb8b95075a147453a409383ae473a048c087004d004672d86f70021023e0ed8b06811b189c355408b863e32ea008c0ef0a3e051c077808d0e761b740458011011e02444dc8197119902460c789d112da15ac469408f8a5a03ba046c08b011e024c046809113c6044c0a889ce8227147c077408b812203bc6e5808b022614c44fb411382260374095853711b1022e6e5808f011a05cc06e808b002905ce048808f011a022c4e741478a4a03ba048c011011e02440a38977064e1fc43fa920f0f4237344f6808713f24b5448b41479c0e03bc0498091028d03be0778dcb13e500460088525002203be0778a0d1ce6067c43841519b82210c3d18df481df021c4fe40118126023c00880ef02a227740b989cb1b82210c3d1808d1be905ce077801102a2))))) (q (q (q (ReplayFast.packedGroup 6 0x21c93686310146030425e86bb013e1994365869f04d61c8c2c180c709560fe43d383572936457c9fe40a38cca2d54489408d83ae09846834085810e1994365897f06561d2404680b1010a036c05180e9047a0612051c665058a04341ec80a3199508f6028858281b71994162810d07b2023406d82c301523c64a0b85fb08e5036e058897f010a03a49e440858cca0b1408683d90cd202c431880a30c5e02343a4832b010e1b2c06984a3047a00f42e38b5d0e4602142568b5513d20f940ed80db061a0a8206dce0f12e60cbc3d6835901b508f682489e9015f006c05781be821b18c4162832b010e199417a8b55021a2ebc1bd80d3047a4122086c2f516aa0b143a4832b0cca1b2c01e8f53282e043413c437b8c620b1419580870cca133c9e4812181f64aca058d3c902420a7c95780b124060bd45aa8121010e18c419586650d96505c2fe86bb1ea62ebc11e42f58bf65394a0b41cb8182505a090c0a3058a0cac33283e504f20484840926f2791048633282c50d960cac13c803d1ea60f64058c0a30c4e264c20393c8811b18c43a486650d960cac380872302e6028c162812101620dfc1bd808c82431d2433286cb06561c0439193c9057e34cc0b982f481471d241c38dd5070e1b2c0518d3312fe024437f834d0c621b9417a862f07ca22c418d81ef03da17d40e584e70b3e3e9c090859a870f25fc60781f7010e1b2ca4582c5065619942c182c3015206fc40793c886f70b1484283e485eb203c95782f486bb0b143a4832b0cca1b2c1f28111282e00f4391846d08d22d544f483d8867f2bac19f8c3d0c5e0d1e1a3800918850d1e1a3835515d60cfc0138c3c868f0d746218c4515260d5400a8c4506f6161c61c858506ba310c1a38387001230f4376816b0c6215ec7818d6714250e1e1a38c4106ba310c1aa80c9187e4924805888886f70d746218c45068e448c087435d95d618bc61e833f83ca3bdc19f914086ab2bac0438c3d03ca149462186f71112215c0438c3d0b7a31021a3c627187a18ac3cd8c428097537c364802322d2012a19fc165068e310c19f862d187e1b4c310932c867f0cfc575434795d618cc19fc8c318390ace2d88dfb1eed07e66ec8ac2836334c40ff8b9e814b0adca898f68808f1cf432e8217008e260ca5f4047842e021c0138009036218bc98b92e9008e25046d4891c808f1b9437f84d90d96021c0138627291e18c40fc862f0362537ca16821700120294317852109fe011ca6482ca814b021c0138217062e00240d886e50dfe13643658627291e18c40fc94df285a1cf42908047055a0acc00c811d089a02d42f982ca808f011c59e946901490ace28690ad02c507e63138217010e009c00484d929be1b9437f86cb039a36d41aa94b724c207e41f685210a3e0c7415941fb801202920d8c6270786160432e8087004e537c416851d03f606c42388cbf098e49e210bc4d90a42189c7f3821707860ce431785f30782189c7a781a901161bfc3658fcd169e151418d90f3032e300210bc6271fce021c19c82170cfa1b940d880270172303c0678631067e0d1c26c8087004e19f433486270cba1b2c317868b06aa17f40b585dd0a4210941f6909910d10d5602a8342868f1364280851f0a42021c01380b9181e0b2418d84c8867f3f649034217867e0f9c05c862f010e0ce431381490cba1cf436586e529be2ff460784d9116622bc318841b07b241dc3aa83430bfa05ac10b43438dfe4c3a10bc5f50a420c6c10b915d22522e8219fc3e7017218bc04383390c4e052432e873d00320cfc35a8737069e537c6078521116622bc18d841b20ee43cc2fa8ae102d6049ca3a8c00867f0f9c00d801905a2113219cc34d0cfe1e1219ac66328750c9e918894a8643340c1908c43064e005490487ff220d0c9e0438cfb2736340a190cd0306421fc49079305163d0c863a0942b29aa0cbc6ea863c84cf1b2c133431396ea2f941b7401180221a5a170c01115510016008800485af004442941bd802206f2000c01100010b0600888c8817b004405e42bd80224c4215dccdd045e2dfa156d28502fe022a0cac19503ca0dba0cac51b02ca0ab491c8889032a23f2156c5e7019a321409792f68543014429e429d87423982146c8390fa200c213bc0e5079a0faca8c426583c2507a130c13311b60b5a12fc51f0ce9040637e8101252e179c0f990e283673bac14a4101820206cc364825f00461f2212fc1f7020223cc12f8725000e0ebc37e910e84bf032414e41b38e4a0404479826104be06cc0718661000e179c132827701920a347f083af053b33a47fa8b14851b198413b8bc31fb63f0c390868f135e09f213bccbf087614dc26e42658e4a0404479826104be06cc07180cf0c56001c1f7873b0dfe179c41e80232a12019c19a8bd502e2544c5ba41b3836606d449342618bce025404d89d312ce2764390856f056a358a12fc1010bce537c02540bf8dfa25ca025c73b009625ec330873b0dba1bfc36480d10cfe229405f829f00463d4c13c404b92f619847ec80e714f21a7c0548e8f119e012c89e410182021bf43928661000e0fbc39d86dd0d92097c34590e90b8a125c26780230a063c4428a425f8e4a001c1f785e70a3e0f2ca6f852d0a4a097c33083ef0e761bfc364852d0046114c4b38973086a0a4212fc1d70dba032439d825f002a) (q (ReplayFast.packedGroup 6 0x248206bc217007502de90286f68077035c040872500760fbc00380b70dee0954444924101d2158c40a9125020643c205bc0db016e04c460381030dde361c99641038a3a00ea074cac705a5036e295803a81af148c01d40b78c5a00ea059d15711f500ee12e80b3016e1fac0b786770d061b8c0888541255e0cac33082c52406427401d40b7816609740b786770dc61d04710808c8167533412e40b18dfe0c4421d408d8e821cdc45789bc8103169c04680b31eb204c404080dd0162060423580c90222076c85f8c0917d22efc82140b18dca02340598f590262020406e87410e720cbc088924f0162076c85f8bbf181102ce3a0857b12720c0c35786a90b56156439c89bd126a0b0a058c7050fee0c92046c081046e15ec0468600814743f46a490f0811b0a542bd8d670dca138428c84051425020604086cb0e82246c29594f91baa0d3c050808d0af6251c2ed953c81431b948f3813f2a36237c83a408d8dca1b2c37f831111a90206046808101ba1bbc29e891b0b4e138437286cb0dfe17d462a953e811b05ac04080dd0dde02341de853c811b05ac2bd866301021bbc2fe86c10d6a037429e85a72a6654fa040c5790772085a01ec33700461722013c079010a009c2fd8087007a040c004403d80f2021c04286270c5e009c01e808d24da027c0ed8779062e43cc0588be101ae305203cc62f010a009c0ed862700f21de418b800921e6027c0588c1928ba2f0203cc087010a18bc01e802703b6189c0518081083e028404f926d05a61f7c3f1924110ca1c143ff807919c2194c6a24079816632cc03c8c348167461463140a39dee027c50a8a0f00f225f2040c0850c5e00f401381db0c62189c0288081059e02cc1eb8ef70146338465695351a0d028e04f82d30fbe21840518c170cd639ec14b8cdc81471b5c30385d728ba318a040c627007a009c2fd81ed004608042fa81ef0c6218bc04286650d962d0c3af870724b2028c617808081474fdc082403d807a0284013408d8bf6040a01ec6270c5e027c0518085004e17ec0ed863105a61f7c3ec8861235e00f46138c6315e6175c4618a63011a1b5c335912d0d4e181c2c28318811b021c0818c6680f31b5c278403d8c5e009c0ed82d324821ffc051803d0bea07b40f780870d9601e4028830902da461404640a3807a18bc042802703b6189c3658779062e43cc004809f01622f0401187dd0f4e1cf48b490d501463002058c20328a22bca051c0a30c3e09845f740a384c22c7a029c2c72559009e013803d0c62189c33286cb00a6028c05b80db0056177c66480b101d21a6420a802318de3d740b981d5032220a453e831281d309f413987150e4208cc34f900d08ed02c605180b081b7028c0119510816f009c01e86650d9616041e1834a8147014c013803d0c62021436580950156028c05b8b551ed217744ed80e900a2036a074c6b50d861b04446815f04ed036e01380b71ed21ad436186c116aa021431880a300a618bc31380870cca036c389872108d2408415093db06b6502a06dc027015602547b489db0d862d54054803d0c4e199406d8023015a40840e040db8cca1b2c45040b78046009c1e1846108da17cc05180950b260e9c0428631018202a43178053007a189c33282350d3245e411690090ebe0cbc1e68775101e38bc0dd802b0ab629f477e80b715460e9205bcf1b0ded028e013803d0d96028c0118f52814718bc029808500121e9c1ab86310182009c01e86270cca1b2c05187910d3209ac0a7872308c60c5c8c5918d22be461c1068fa28147189c33280a3201245e427440a38c5e014c0428009004e189c04f8087062e45745a28ae315e62ccc5a088270cd6211c05b85851f0a2caa029c73d004e00f431886650d96008c37294df0e5a014c3e480a91ed21b0446f82b31ea62292029c66500461cb4a6f873d09da0bc43468bfc808716b4005403f8e7a44ec1a9869e804f014c01f816b0c5e189c04280870cca1b2c011802700a2051ca24815d2042010c7b486c10d761b0c39193410b060afc1e68f6328aa0a4414e855e808700fc0289449010e009c01180530c4e1994a8894e50085014e04286270c5e00fc34c9179201201440b581472892014c7b486c3101e4d02029c03f0cca1a6438a827d00a2512480b87070d9617cc0298da514622d0a036c051218a160a021c6ab1b4900fe3178085062e199404386270c6201b4021803f2a2a0304276406da012438410d879122f2509201fc631010e05ac3178627008643cc25e803f074e028c03640b18d3613b2051c1f70e5100fe879809f040600fc5e88be1095e213a036c16b010e18bc9368627097a18c40428ae315e64ff45a2833b00d9010e313862f02d6027c31880850bce08fc5aa8f690432177418b90f30146030402180db01623a1c4b8897306c607ac61840b18c62189c5aa82191ed217743178085062e028c060823f02d6010c06d90f30d82027c33280b101d21a7c1359041297e04341018bd11a823a52086c36f15463a52074c7130e7a1a642ab915d0b0a2b8c5798827168902c6318862716aa08647b485dd0c5e021418b80a3018208fc0b5804301b643cc04f8c0101621cf434c917922ba08b45a08b11168a19ac2b34043818243cc34d80bb102e010a06dc68d073a2022058c62f0c4e05ac0428f6916aa086418b90f31802) (ReplayFast.packedGroup 6 0x4ca7686c91e163b2c2888ef5091a07e4085841106363bb417782f314223b7c73c930b058107e638c870f0d921b341f781ef8b9e14f2079c0130e1e1c5c34f814503da14ac288817501e5071628881c483db1aa43578de12a7e173408583ff07ee375a0eac825050a0b5a0e2cee91dda0fd46b641a580263ac46b0820d1d5905160a280130e1e1c5c34f86cb0d521b24357953f0b9a184c31a40f5802653b407a8d60832b04cc5f44189a17e081c37b924329d1059e0b381891aae088c71c4189844a06920b3c0131ac238fc1108e6281e7066c08540eb81d63ae200fcd6d1ae2355c00f8d5a81d7004c7538ea91c7e007c73140df802603c40758d92808b037c6b680451aad016602c80130d961c6c366871703e61cc46c883d308ce06fa06fc039006e392a009c1950d5a037c00985110d1a3cfa009c0df002607140ca86a90d620c1c1b686ea81bf07140ca85ff0c2a186c0ea81650312386c1b680df1c4a38d46e18e1f02ce0a4c0d58daf03da0fbc20884171c4638b407982e083db1b2c366810b20561a6c47c40df82ca037c6a941898026071436582f3031215c47214189802607140ca861507ce076c162818883ab004c0fe81c505521b2c36481ed02ba07540fc41ed8026071436581ef0402085c0f68d64842f1c6436586c9082a107416280c119ae2f7c2a04201802607f40e282a90d9207e4186852b1c861eec6b241ef838a004c0fe82a90d9201bc0f781f9061a05fc9c08e4283f3022c17c82270ded07be00981c50d96386c0f6c30d03ab0b142d740138d961b2400981f31c360c6c2938e0b0d961b2466b86cb0d9a028c0c241cf8f4e04c441f41c7844243ca0e2c0130d9607cc15486c90d9a382c66b8abd02da4714367419d99ae36ca0cac19508fa004c36586c9059207cc0ce803b181e335c04c8adf1c79067636486cb002607cc0ce8cd71c15067600986cb03e6382c00986cb0d9e44840ca80130d9623142d7419b9d960fd476141958d961b24295863483131b2c17982fd0a1a390c7698ebd1d9e1cac36741838d961b2431a410b821614940c1410b832a066c08581d50311042e0ce810b19124d5463f410b838e060c317819d0216066c6538c7f1af6308a085c10b030618ac1b78183033a324c63f845f02b22dac5a88c70833b07b40c184f7039e07e40c1819d065e1bf4707419d83f207140e781ef06de07942f3917b12c636c4455818316a2322c16287451dc606743348031192907b60c1862f03da042a0fcc1ef0dae07140fc818306de18bc08581e51fea3c2461241f9830618bc085836f03de17fca2d81e528b907be0c184f7038e32ac0f6c1c50ca2204442d905106dd073e0c1836f0a3e060c3178183038a042c0f981e50f522d8c8e986fd206a04bc0e741d58a5a060a0e7c52d0311071e6a58182838b060c317810b06de1c0c094419b8c56060a0cac51f0307060c0cd81c50b1a1bdc44488150ca206540c4885d0a6632020e2c18303aa021c0cdc183039e042c0e280c903d6066c0288bca8337073c08581c50192060c37b8889248231b40e38e67024e066c16c41eba17e191c49941c5830607ac0e7810b038a1bdc0488889110e490440a8b6103da1b440f78655224a145c5b141ef82162db4892836f190207843d78e66838b060c085800906c2071436a87e90de62d84444924103de4c1419141ef93520b4c16a8b6303b6049c39741ed995619545b841eb839e009c08541cf830604c437b888926be073c3ae86090ca221740288c80839f073c0c141d58216073ea808322838f15bc5b341c5839e00ec5d9419b83c20c8a0c1c18303362dba0c1c1c5191a060c0438c970ac6061c7a08ca883070714646810b0cb2079c0c141c5838a021c64b856f03362dbc1b781e11bd6195465441c583362dbc380810b038a117c64187e70ade15d464b8c750e8e0cb403341c583362dbc08581e70fce241c2b7857510d6325c63a842f0cd239ac654419b804e0714654810b0ca2014448c8c82819b071c2f3819b115a03320cdc16d0c662b041f781c701922d042f38725031e11e416c8cdd0fc21e8441b819b244a060424c8006838f05b468181c702da14b468141c182da0704681852d038205b468181c78bce257c5468b1d03ca0b643f0879725a218cc06641c182da1b940e08d3118c6217439e87ff109a3e4a0e0c1c10a5a257a0e0c73b0bce03243728633019a0ebc1bc8b3115e215ac2968a2a8377024406b41a9935200520b6c16d00761b940d48015067e1cf42a641a982da032481d4185819224820b9d4df007d05b612b814f898615fca3e40d78076002205cc5d30bae34e2040c92f038e2ee47ff403b8102021401d40818076024406b86e50172020406dd4df0d160232058ce670a422c340814081807618c404086e500761b2ca6f80b101ae198c0a7847108e636ac05c92070dde1d0437f8627181e023434680a709920df418d873301b61bc4444924102da05cc82d8f6882e71b2c36085dd13b62234a96416d8d961b1436183431ed1053e01d80d70172020437286cb29be02c4903826f074e189c04680db0cd21bc4444888f248220c4430814f021a24820a7d30505be091416e8b49074610b2086c1f90caa3e2458e4105893e02c2081c663283206a409a858100820f0c44e40dba24a2faa06bc03b010e020406b89b10b52))) (q (ReplayFast.packedGroup 6 0x1620e80018002004c3878717028a019400280010c5a0d22002c00501ea1ac4364801f0ebe03ca00fc013000a3a8c07a8e69050635a4078820100020fbc36586cd06c20ae43ea93431a9e1f0c03f80351c8e05944708dba800b1c6c009870f06fa00e403285a71e921a2c01b8001003e03d402c83ef00261ac4364875f2a520c5ca768ecb1d3e37dc8798ec31d8e11fc14281a7000900e635480f500ca1ac40ec871b00261c3c1be810e806f107c03280130e1e1c5c34f84a50cd203d4365871b0d921b340b6843b0e623c640b3827516722d0466b8c5e803f00dc032801f0aaa523400f80650aaa12740da809700021aa438787170a4609b47de88a4806f019400f8555093a000400987190d961c6c38b803704fa06fc398878708662b949df403780ca007c2aa841f00020fbc2c286c90d9a148c295826d0e4a05b40038037171a0a6c2a540378d9a0004291801f083e01942c2855507de09b439280070d9214ac0b6808b064204bc2a5401f803e00dc00080bd01ea00e40b3804507de004ca76807d0ee220ac05b870f0e2e1a7c334823f00ca16140618e0a806f000405e8039008a03d40b3801f00ca025c02c83ef0026132c26081130d1609fc01b875b047e47c4075403781ea059c02c800107de004c06f8037018a3aa4726805f1b3500e60008039082e004c387871703921a7a05ec411000100de07a816700020fbc0098ead1cea39446cf8283006e017e12591f0803f00e407a822d000218b403280130e321b2c38786cd0e2e007c1d3840d0d3e19a4252834502da017c0b38731274a11dc250405f8d961b245a08fb11671007e00086c900b203d43168d7507de019438c86cd0e2e35b402f8167003e3604252868b068a11c46bc816d087e2c4202fc00100b235c40098d610d964e940f98d47047e03b46c58447096a105c6bc403980ca06d438c86cb0d5e052c334803900be01942c280130e361c5c6ab8275018500e601c80bd0816000205ec71b000218b4032871702960d2433481b50b0a004c05e827502a6030c71f415380ca06d40ba815702a505d601a80371ca636ca0abc28300261c6c38b827501ea059c00094ed03020fbc03285850d961b2403e87692572030c0c4858882a703d40b3800107de39a472f82851c7200dc12091f0817b1c6436586af00bf1e1c7a691b28073017c000805901ea18b4032814b069219a40da818107de004c01c815329da05d40ab8e711cda39e47348e7509020a1421f80bd035614346e4415781ea00041f780650b0a1b2c35486b10d92088c1418a1b1a9e08fc3b781f30fae0ae41b0858901860024a05815682eb000402c80f50c5a01940a5834907de004c7588ea91d4e3a8c7428ead1cc61204144843f017a06ac2868dce82a71a2c0a54039806a00e47298dbc82970004009870f0e2e051620b869e821f1b2c36481ce81eb000420b805900020fbc032858500261b2c38d870f0d9a1c5c34f862d07c219a49f484e9201209d400d802f0186355c72a8e3f1c9a3bcc71e8e4300be120414082f305da371c72381ab085602f4985843d07a621d472540c38d961b243668cd702da030a079c3171d79030e08786ce816f00041f78013016e3a9c50d8e6c816f004ca76800107de069450d8e7502a639e2000c0011aa50166284806480030194284810b00ca161436586c90d9a000402c83f707e63e3477a85c5019202dc30e40598d961b341e58e228003042c0008e2307e63892000ce2502160fd400084c31c59000636686cb02160fd421e806500261b2429e850d02ca01647588de100023c041ca814b22ae368c1998e548003042c1fa80131d621c3c38b869f02ca1b2c3668bd5083e121c0c18615018639e40d180008187019425287190d5e19dc7a685b280b3131c03286c90d9a1b2c38b8719133e1ab4354868b00b23d2472e82a301850166345846701be115c03284970d921b3429e81650a1a042c1fa86cb17aa161407a85b3200a384c07081a3028a03cc36680c900261b2c38d86c90e2e016413e82390516335c56391df0d9d03ce1c584870d961b240798aee828b004c7568f071bba3804143848f116903d622b86cd0d962f5438c86af1e99019607a86cd0d9605d470d86af0d521b2403283cb098616843c68d530a7a059428881451c6105d603280f51aa6388c0ba84c30216004c70b83f31c4a1b2c36486cd0c6a164430d927c82eb03d46a980651c3638c435486c90d9a1abc2d0853d0a2205940bd814580be004c70b8dc31b5e03c434581ad1e2e38d4975828709220af207ac41700c903ce985895907c501960798d6501e605146a685111ae201946bc8d7d090603d43648175033635b443a930b06360bbc17981fd1ad1066e07981451a9a05d438c870f0d921b3420881ee81e70514009870f0e2e1a7c36586c90d9a017ca7681ed01e607e40d783ef07ea0fdc0e283cb17aa0ffc21e819b1df23aa429e925b090616d476c81d5096d06be08584050216004c20881af1d863b0474f838500721eac11282231c860f8487941af80261b2418d82ef05e606f47748ea71dde3b547368481050a06bc002c223000906f60098039040e3be47548ed91ce2120c0d78285044606f2103c03900be004c2408875070a4c2c3d5820103fa3ad41118e7c8403004c73482231d4507f600981af05820af41428e6283f3) (q (ReplayFast.packedGroup 6 0xbac892807f163a3d5456140838af6001a035c0390c4e00e402c865d010617f40ed816d00d501fe892807e810700e40438059074e0bac013816d18261bc44448831010e0324490810d00fe04cc993407f91124904216807f17da48245a4407f911e2184444924102da080c5218933260a4bf45ab4059807201640238627182601fc9808e6680ff00e402c8a3480d7304c9974059804e00e60988005807201640028bbc80b301ac03f805903ee1c7c77b407f807200144688c0c80d700e4002808280b3001401cc039012e146c098803900b2001c01d807f11124904492803b026201fc44888511cee01aa02cc131007601fc444924100b20b5203fd2390f1101660988039007601ac02c8887247101668df8f3300d500e629080b700fe00e402c80a3007604c436a86f11112490416a8ad91f9619a42178184816f04c4041cbe9032a527203fc1310a42149c041807f17d20654a42407f82621484158803901463b3202cc541007300e408881db007604c432090bf181900e601d813100720164035923900fe2224920892480d730340358aae80ff01fc04bc03b0262435c9318844810704c45ff8d49002901fe03f8d33000d01fe91c8887235e30a448192a680b300e429082eb000200ec09888450cce0cac90a80070e0215ec7134039826200ec01c8c0d0daa4cb40958ad90a662aba01cc001065600e4333921d000e15fc8618187295e4c940ed81ca807304c408881db217e30248958bbf1bd5007e4b9810a800f0164043801f000e01fc68a400780b2001c00f80390a762caa032c62d021500e601c81e500ca001c00f80590a6614e44948ceb14b6042a032c01f007202dc032407f8a76001e003801f00b21494041401f80fe05b405e86f71112490403f801f13520cfa03fc51b00b1001e04b810b0a3a001c02c807f0185001e0618097000e042c892812b2a1a147458a40c3812e042c3198097000e007c7148c4e812f016428d8096816f021c02c409782ca19d401c809719d614a43c9860c812f01642da8bf728e501fe892808719c9016605b81d700b2025c03f825f273102de02c80970c5e1c940808007152a230c59240978a5a016203fc07f0a3e016203fc01f067e007c02c862f18924f14319810b0ba22bb202cc01f00b2311c627801f224a0cfc0048c4d0dee2224904805116b1016603f8d0f0dee02dc0dd86f7110e22246868bf71a12194476d85d500b101fe03f81db05a61f8492088510ffe3bdc96c91850fba075c197833117f616e4005407f812e3bdc04b92d900fe37ac032c0651a29025e04b828f00ff4b64313809f00fe075c39e8d1f0bae1b9412d8027173101fe19b939907be04cc03f808a812f044404b805f02da02f637b80b7a6e2075a04bc0970dee224c402889110a24dc4926836503ae16140a14097803e00140988bf480bf533c47f4059874e1daa00fc0b7012e017c02c86f7003e2e444449241260a2c8a04bc01f00be016401d81d7010e025c37b888924824f5c7bc40979726534c562401f803e017c02c803b03ae1b44028932f03b60d7404b81e5041102de2da805f00b200ec0eb801f016e24840648051129202f49eb8a4a816f017c02c803b03ae007c37b88890e0602dc02880bd01862e5c49e8d1281871c0c8379290817b017c02c803b03ae1b4499781db0206044205bc70300be016401d81d7043e41bc32a8097010a091204bc05f0486016202fc52d0a3e04f400f830f0dc218bc319862b0216048c02f812b00fa3cd403b8b25115a2c5203ec0c10909017e54a88ad150901665958059010a34540f2801f00be0cac1628b73011604ac16a87df10b616f468f405f80be345403e808b00ca096203ec05f1a2a01f403fc52119d501f648c80658ca2347a02fc08500b3016404f8b99003e017c68a8091010e075c96c838f1a3d017e02c809f173219640f382d304c61f7a02ccb9900b2021c68a865903ce0b4c3ef87d908824cd468f822f29aa06646f54059a5b2189c3f38d14803f007c01c805900be2fec68a892919d601945cc88ad0216250c42e8cc310c6130431692031656191404f4065826619640f3901480bf016400f81310485016600f805902622fd40328d090076075c85f923900be076c44483e526f61662032c059003e04c45fa8933025614cc54a405f972600ec0eb86d1217e48e40aa8889048e4deca5d4059803e00e468a8b2b2742347a022c52f0215007e01c801f17f602140438b9925b2011402381d7129a347a022c0450072021c96c808517322fec675805903ae18c436c810b02662cac16a8dd903c21f7c3f086f510c220dc31384f3013e3004352822907e6182a02ccceb026602145cc89df0dca189c68f809f0bae537c04686691095011601c808725b202145cc8eff1b522caa00fc03b03ae1b440428087008a42fc0f59239048a078400f8888808b04dc5a5889517f100e6292852d0a3e032402c8633021600e4022863302162c541d7937680b3147c319810b150a37641d7862f152901163178b24807319d44404037a4060b142d1877e806b078ca14401f958a2ca404392091645004e7b28cd50b7a337a002c2db0011000600280011c3605f401a8e1b0002004c365871b0d921b3438b8ef122ce09f41ee801f033900d670d8001000a05f400087190e2e3bc44428110803f000436681770279) (ReplayFast.packedGroup 6 0x1601d8009000a01a4422400580d2014428e8004801301a40048013224a33e40348d252472224c402918518b634cc003858702d1004e0348009002633e4484923880270024022806907de00e4892805119f1002600480690026148c00240138046002401882c516e6148c3308137011e114c009811107ca505c08084c3273a02ac685803680631984004813724722224920803100a204442618747035e26a41aa40318a46004e0ed87472472223c37a803b011e1bbc39880130202003c31a822b055200c4334867917c60d62009d2391112215c0349083002637aa004c06901ae48e44498805111249040479507198e002406f82eb05a60b542c0918503b604ac6299417153e0cac162819501820c3496740dfa48214740d4400980d200140048bff098252647e540d78076035c00482c506561d243309239110e46bc40080070e02025c2bd811127920cac3a4926f057e4abc1bf40d7a472221c8d780d7065e49142c2803b242a001c380866100461bb427080df02ae0a7c08640df858a1ee43ed81611e06166a06bd215000e1c0427093c90ade1bbc12b843101ae037c3af81d302ee179206bc6610e02008c12b857b012e259c27086ed059a0b3c06b8231031a1a2405580e10e22043434e8a4881af008c38092391122214412b857b1e0608c404b85850d1202ac2db84a70e21013603493051745004e9928012807706ec06b86e702da00ec37f816b0afa3f3c0cd8111009a07ca0cdd46f01ba1cf432f812f0986229c56b832d015222920b5c1bb02d61bdc444924102da07dc074416b82da07dc0b54043990e010c073416b81ae1bdc9af86e702da05ac0038d55008e05b401d8b7d0b0206720b5c16d007615e4574819d0221023e034808f18ca023c03486f71112490416a812b0a42289a047c08f00bf1bdc444924105a6076c02f408f82d64c940ed808f2472224c4449125228e0cfc58e920906ba2b0a0b5c16d0ea5023e0b586f7111249040cd82d502560b4c04782f8833705ac37b88892482021c0d4416b80d22cbc37b8889248201a44d4851b1631017e02f816a80b318c402c41318b06025a034c6f71112083c08881310dee22240cd81ab10ae3fec1d38069021622eca8081b50e02490416a812711ea05b4064817d067e4dc4590419b8b4a04c60da857b0e0204c437b8889112606ac028816d10ba34148a3819b067d06d60dc86f71112490416981e5106201a40858007273e05b459086f7111249040df82d303ca41bc0da41bf8dee222492082d303ca41e40dcc1b9035506f6333827d0e2a18ea0dac85d163901a6295851d0dee222442b888f03561bbc0da83bf037e0c7c0de8ffb07120e9c8fe8069088604020ded241037906fe1df84c10a3a04f4333817d058a0f6426285a3150d06d628e86f71112490444781ab036a13140dec95f05a906d628e86ef02da032418f8901027a19444af901e835f1bdc44988050ffa47b4324406980d209ac1c441ab8dee22249208ef71352079416a91010256148417c41a78aae001a0d2c46b000d0676196812e83271b94a5a8189a85a189c372873d01221c0409f94f902aa18c48ac40938e024da41b8405380a633ec09985730126489a029c51b00a5024e02985270125014e0c98c5d1a4e014c045819d20da04ac0cb922705aa001c0c487e11a66334c3d0883710a233ec0d0929d08963eda0cec053011641b4095922703120e62029c0530a56042c0c98c5d0e02148467d89191bb23e342bd818b03370cac0ca405382ca349c0298d3d000e2c2492a8cfa8327064c029c19b011604ac0298c5d28ea0f7c003832f0e7a37520cdc19b033a059c6698d271a72541c426853503474f94085419d82ce417c67d81330336349c0b38cd30ada489a0cdc51b0e7e03740cd800682cf0674029898302cd030e061825125e5067600380330a4233ea0cdccfb03331b942cb40539a720664003856913fe303c0c3819b0b3a3d045d2832b03ee04643308cfb0b0609840ed80528337066400386e50e7a3d6439a82951f0e302c334809f065e1b6c2eb832512f21fc45d2886703ee134c67d419993fe303c06794df0dca1bfc27085a712360a5408191e702ea3c120c9cd3d03264e620cac65f0e92025a0c9c13319f604ac92a40c38e06093c0d0879f0f42483c40182d9049a0d9a049c51b0b6a2ab4095864f19f6064c38080930aee0b543ec87e124824cd43d087ff113646140c08c5d065237d406182491749064e556800726aa33ea0c4c12b05aa1f8442887a10e06349c0cb8595000e06042dc8f02830b294c16a81810fb21d9c2ac41838266294a0bec6670afe030a0bdcc15067a35120bbc60f0c3201fa096c1f3027a103c237904e820b04b4a95400180020412036c00100d9028600080a082eb00041884167800245a2077c00101dd055e00081c282ab000493b415380021a1a0a5c00116f10516000862282870004105413780023dca097c0012239048e00093f0823f00046fc41198002522a089c00128f1043e00082fe821b000440d410380020462080c0011d3503d6000821081e7000410a40f18002047a076c001291d03ae00089e081bf000486240c580023f1a061c001218502f60008192816f00041a040a38002073204bc0010e4501fe00086c680d7006c00e85e480b300e40438059004e01ac2ed86f70192)))) (q (q (ReplayFast.packedGroup 6 0x67a02ec2c50e92198434f8669010a01740294071858a1d2433080130d3e19a40428033001a06e4029832b209201761168fb10041004e001832b058a19842669049015e203a001c03300260034042805306560b143a48661000606e41e58781012e160c02e869f0cd218d430884e10042228c0ab405d800600cc00687490656198404283cb002606e43c080970b061a2ca7c93c90d1600cc0428635000600343a4832b0cc20f2c00981b90f02025c2c182c500ba41249f6840908b201c407a880e80e3204ca87405d86560b1433081208007000c006803306560b1404287490cc202cc017801d14923274a728de50d3d000e0198013021602140298003075e003402280c9010a014c7fa802080270cac04286610026072a001c033011e0594085808500a60cac4bf82c50e920d84330823f0f02025c2bd8007016211a4054869f181e19a431a85ff0cf6184c30a867901ce00845f9805d1fde056c6c6800305060df437d926500e2108c45a8f5e8163505c0428c9d00aa0b1419586610e921e0404b857b06fa48047f0408f801a00cc29e400d8066003408a405982160c6c27d8972806700840428053006613143ef851d0a56067c16a40338066480c265805912fe12c202cc2c5065619840199203099641241168969031a18b404280531d26027c33593a101bd00ce162832b010a014c33486611e961f7c4d4808500a600cc0f29293010a014c01981e50b7a0082020c08f108e05aa019c51d0089008602c80270042058402c81110a3600cc028810c80430164088804100410166020813b016204440fe81010382030c0958521011500ce020813b006601644138181033507f628d81118222010409d80331af601620c0c03300b2010409d88270b0a3c0c0c088c683f3021c0294005800a5372029c00500a5059e00281668173001405c41b1800a06c20a3c005028d07be002832083db001415d41eb800a0ab20f4c0051545022e002808a83b3001425e41d7800a312a04fc005013d07560028cd683a700149fe41cf800a2ada0e6c00515210726002905e838b001466641c3800a422a0e0c0051e5906fe002904a8377001483841b9800a07a20dac00524fd06be0028928831700140c541ab800a3e320d4c00509a906860028398833f00141ee419d800a1e9a0cdc0051c09066600293f4832f001498b4195800a4ba20c7c00525b10636002926c830b00144da417b800a25920bbc00513e905b60028cb682d700145f04169800a2dfa0b0c00519b905760028c34827700146314111800a340a086c005182904060028d3081d300145e040e1800a2cca06fc0051689035e002891c81ab00145c640c7800a2e7a060c00516bd02c60028bac815700145d840a5800a250204ec0051805023e0028ce080ff001469a4079800a341a034c00516a501960028b1080bf00145674059800a351202bc00515e501360028ae2808b001458f4041808a001ca3a8005008a001c0268d31006601046a288471582014460a404d800a01140039475158204ac299808a808b001402290731a061c04020832b0e92021433080970af6417c82140459a6601060028bad0076014c0c581e70082146c0028bad0076062c02981e705a61f7c42d8d0320e613bc4f583af00ca027a020c0051e5a37aa01dc00500764c5c02089191a0500ee043800500822b040198d451a6200ec60a817b0db2211c00384e10af6061201dc0050082340c5608d310066198c839803b1a8a0c34376815d16123f4400386310e021384218857b021606146ec832f074e04eca2c8627014a099ca3189c88083148401dc005011600ec09582d50fc221443d080871a623cb40cb92270342001c98b809d0af2385419a403b800a04ac16a87e110a21e840198d451a0641cc0438d3116121654913924d000e060434993168067001401d8c15007200cc6318741010a189c023809f1a062b0436d8b412196080c0038e7f0f6500ee0488039800a01140028b41031e014c0198c630e821bfc50785b5019a00e416987df0fb2216c99a9051013e533437182950fd619dc19783250302061c003857909b61a042ae808d02ea4d3a01cc00503161efc82f4033800a011400280391a061b944d480330fde490400381810ffe18042d38ff906c900e6002803b007200142b7823f0186011c560403b800a014c01d8bad00823cb43f3403b800a00ec022cd310083146c00280dd000e1cfc0cc8d028077001402983610b6a031c0e04039818e2eb201bc0050122062a009c0c10f76067a004c2d100fd00160028627006e002400280570012004c37b88892482001401c923d008100e600490b30e0200dc0028db524c20c9a009c013000a0214004800501620352004c009006f016400240318056006401686e880131bdc4449241011e4c140028013010a1bdc4449241001200ec31882df0c4e26a437b8887235e223c43086ef171e2e2436885d7225a19ac79486070b0a13441eb93da802700ec002808f00f21bdc444924100be4c14444924113520cfc9b88b8e8013021c002c0090062001401d801280130014004923911124904368808f006e0134a3985210b9500c6004803b00d215bc0188037a47222249208009000a146c07440318a3634a2009c6f726be01a4667875c801300ec0478005224a01a467e923900d222249209305170d) (q (ReplayFast.packedGroup 6 0x63c7f981db011e1a2c34681bd0152010a047c06d004e012c00b8635004e1984260801302e501b604286610e7a1bfc0288023026101960948064809718cc0138661010a1cf437f8051004612a4a848967086a012c2c1806d29f2437c050408d804e02140108633021601a40fb80cc80fb1bf4888406980422cdc461852d155500e601c8cf926aa2aaa01cc0c90072295c0348acd16622bc432c8dfc80d3032403e82d30fbe216c0348b8b26aa28ea034c6590f2a01a4558407d9a5623bc5ce403981923fd401c40699bfa239419f403985f200e49aa8ac2808f00e40b440438046259c0ef403b8af2136c0928f4c80531b9ca5a83510085004e010801300a500260ea8ff28003000401486dd002e1cf437f863329be01f4084808d0012140c39a8f87036e011c085862f0dfa1a2c8cb803b12e5011e01486dd00021cf403e86ff002e18cca6f808d0012140c39a84e3021601a43178023062a114c023868b016625ca046c15507d9002601486dd00fa023400b8633021618bc37f86fd011e25cc935801b00320022047cb3d19750236014863300d21b7431780170dfe03cc5ea83d100360b4403580c480fb14b401440698a3e00a2023c00104d200a2004c06b00110006014851f000100ee0f9810b252a104c94285af081d0006a6f80290dba05bc02380db0dfa18cc32f803b067218bc37f808d00021a340a684c9069e26f45858471014e03cc1e8404780761cf401486dd1ed6011c03486fd0a5a04f403e406980d200a431780470796005c5d5803b010a160c08c81f30dfa45742c8852d027a0414831406982de376a01dc0290c6600a4034808f0dba005c39e86ff29f200ec09f408f8dba1bfc0ba878280d3232c023c633005100ee0aa91588073079c16987df0fb2219499a83a88053005c39e8029054a53ac6ac40298052009c042803b0192005c04f802900060c5c8798053008e00e402bc6510041011e10193a1021900ee0fb8029802e027c01085d70052011c02981d503164f0a014c017013e175c042873d01921b94014825b00bd00a63728017013e1cf4014806904061b6c0e6803b263a1eca01dc0d50dca165c2d380068053005c04f85d70052197c0f0803b02f632e43e081ff01d219a41548f43011a125c1ec403b802e027c39e86db260a1f7c3ec88610fca488419790bd270d00a600b809f0e7a00a4032816b00ae187c18b800302d24c143ef87d910b61f943ca94e700a60cbc01d86e5217a1f0202bc01714f500a601480270c62042c0428017008e02541d580570192027c01085d7011e038404e80c703621b6c9bb884904ca0abc15582e50cda22d2047c029004e011c31880950216008441a808f000d02560f780d4811f00a4013819280af00a40138631021602140238021011e0784063805701a9023e01480270c62042c0238021010a03840228057906a537c0c48006809b078430f80688053014c32b802903aa02540f280398006013459a80568053014c32b8017013e442416940178c4e005c315805303aa439401c4017802e18ac0014017811e1cf433b80170c4e00a4330862b012a1a7c14a80850c5a4fb407d80cb00a606cc01c8ff303b603f204ac085031900a6014862b03e601760ea90e2805307cc31581d5063e18ac316808f0a42042c1e581ab21cd005e31686770e7a53e4a6f80170c4e18ac029808f010a06543f5810b05520cbc0d9897b116606840ea85f1075a017200bc10b011e021400b80290136032c06c84cf23d2001c315862702ee00840c28053079e12bc768408f8fd6025414c808f0cbe06cc14a80850e7a1bfc315809700060b1c01187990192051c313816712ce3f64073849d08e60ad401040978fd6025414c808f0cee1cf404b836b284e4254a7c88ce812f1fac33b8097115e1d5a04bc62b010a1bfc39e865f0f3203240a3862702ce07547f98020812b023c32f87eb036619dc042873d0dfe1a7c25d84c70c56189c4c68053004219442ea80950f3209e406481d51fe1025632f873d0cee18ac313805303661a7c01085d50c5a021439080951fb205dc4cf91f501ae42cc4608007014a158c1c840958cbe1cf433b862b03661a7c25d87eb098e2634010862700a6023c316834d06a20c5c04a82b7010209cc9d0805e812b197c39e86770c560d443f5834d062e0a8c0d9869f0976131c4c68627011e008c0f9808122ba017a047c65f0fd606cc33b873d0dfe0254313862b00a6163c04784bf0d3e3f64234845b016e0d34151829f062e0084321939b0046017a047c0950fd60a5414c80f91cb902160a7851b0a4a021c0298085011e05a40f3852502da0084328895c811f037429288f3038602140438053004219440038d6b065e061c9138183025605b4299808a810b149406e8007004210842928021010e014c29188a9010a19a462f40858042076c08585e701ba22a428d80070cd202140a781ab0766079c0b44085821622a4334851b0042179c3308023022606ac7d8822d214901c6257810a80bb47240ae40158bce03243ae892310660ebc00a8053273e3e0419f4033922a0572009d3a101ad003626f814a80071d24162897f000600340be93c9256a02a4146400da7920214019800d079606e4330832b02160b143a480130d3e0a9c03880cf071a01741f282790c6a162c3c386770c2617e41af8475061a) (ReplayFast.packedGroup 6 0x6400b801b00b202248e1944480372cf40f54017800e147c28e80131cce189c29084d90a020064385831b0a1e2d6c076801b002e07aa00dc31b03d6459c8e184c903f5006600984d90a021c2c29086271cce146c28e851f000e144c28880f10032033c9b9919700b1006618d802702c6006401680b524d636d402c869b18b2132416540138a42004c02a80272965004e28f8013004e065c00680848027147c313809f0cba003427e81270a3a001c1e181351992022c18d80270042221410c805f007601347c14007802618bc290802500260144045800707820f0c1dd94690a36255c014801b00661124393803910da018c049899c8053000404c80cb01b2189c0bb818501ae1a14267809f00e200ec03f401b80261bb427c40078026197426c80510dda004c00d8029011617f440385df009213f428e926b000d012600984d900a21bb400d80290bfa176c04f85df0d86012400680210116009428e850124d6049c09c80010e9208d40af8031023e017c1b9836900760c2c0a493e901a202b44f280ab0cd63dea024c7090c6d00a66da81f10272028c38585008037004c318851b00260f2400e801b0116009402884d9009200a4950804f000e1402024c0510036007404584d9245a3bc443b80078b02001c0068021047600e4095805f0076008479880751e7500a600683c90036022c010823b009200a45eb869b00b6049c02f803b13ca28fc063405f82a2017a014c3c90c4e19740068029032e01dc02d8085824e489a03fc0211f6a3e64335819880ef000403b40498116129c014812b009101de8e19415011101260cb800d244d009600980250a361484045807f009201540278077010a129c014831f03a600ec7b6408587921974313831f221e44547b683fb00c2444203fc52100fd0096290808b02561484012863e80ff022c095863e804b004c376805109b20f1c08b802500fe176c6da8d9680ff0f1c290817880ef18c4009c51f0026160402881a100a6147402885810afa158440c885100ee031c0d1816880ef15843ae920f0a4201fc04540138a3e004c028800d024e062c91340138a3e004c03b407f825642ba009c00d002501de28f805109b214041d3800d037d01d621081ec80db01b48ce402b803600ac0a040738a4e146c292819e80db46842a390d880d3003480a4067806a069a032c3f1021501861f9810a80970fd4085404787ee042a021c073021500fe03a810a807701dc08540398a7e10e201bc53f0321001e2bc8006806b138400340338e02001a014c5810669005e20180fe802301840084015804e0722009c7e700a50036009851b0019004e009800d03f2008400a81e3002e15cc06a4017835206bc0068667004604da00ac015035206bc00685d50ae6005ca2e8346802f1c041b0817d085e005c3348cc0802f03540be833e802b00340d780dd0ae601e2009c57300890036009818f031a032401084db11d6049c00687030c4e348404f841f1c92425a009c053039e4e84010400d800215bc03f400b806a24f43db40098a5a2cf2000c001002e02440058009060a18d2004c0090dfe00340a9801306590036005810b0012004c04886e7002e021439e86ff07ce1cd4196812f16fa0054006802900d2295c6f540298dfe021400b86e700260244005873d0e6a44ec00483e7065a04bc0858015001a2df42c2832f005224541718c5280531bfc04280170dce004c048800b0e7a1cd489d800907ce0cb4097810b002a00345be832f00523fca006c0c91362003429b803a80532b1c7c08abc802b027c0108053031a011a005c0130122005c042873d0c66027c010805303aa002c89d83e71fe60cbc0dd81b504a6073a005c01300121bfc0a9832d0c66004c048805303aa1a3400b809f006e27ac42f87e31d8a0052004c01301221584005863300420024029401585b204ac045400b807e005c37384a90026024400a94df07da138c08191e70dfe02f40fa801d06a236246b98721010a1cf428485110e6a3d64005868b0d1a0cbc17382f70066019c07b8bc30051005601f810b0e42024400b873d0dfe010c003804b00ca019c28680150e6618d41a880170dfe1bf4522401580261b9c39e901d0122005c04283e7002a14b437e81f30b8600e46c785af22a1005639e913b065e0f9c0098091002e021400a40658e7a00fc02180850b06004c00b80910dce042c2b0851f013e0084029804793de011a025c03f0086001c08587210dce021437f800b009601942c184d9021e3c92032c00b065e3d640098091002e021439e86ff00ce019400ac09f00a602e401b801480cb1cf437387350d16004c048852d0b861bf4096404b80160cbc39e86e70e6a1a2c7ac803f0086042c39080130122005c04286ff0d821b0c4e2806b1cc2077c177803300ce4f6c07580f7017d00ce2b08b7d0b0602d43fd851f1c8200ca021c6e7027d00fe00b873d1d0e00fc6ea85a729f2154c6c28142807f005c743809b29be02443738d5d087618a422e801d021618d4296926b017d004e3728013000100a68ae817f1b1e0be2009c027002e0214046804b013e014c3288043296a004c0c6863500da00a429a82e880530194a7181c5076205640224013804e014c009857b06a219843148029007e033c0548669277a26ac585406d874e538a021c02700da02140258053011a))) (q (ReplayFast.packedGroup 5 0x7cc051802300922922002c03f007601bc00c82db0f6a457471984f52012041c42c8039091e01ec002802b226e5022017c0190d361a2c0098015001a001c16d85091d0e02ec0178f610e62012427a87b522ba38cc42c9409020e001403d84910916467a024c019006a4e741838ded060100267d2822522e9000e00c80e50012000a022c01911063c3435b40419516407a00cc007002a003401380210002006454588f70082080c879804529d61e443bc8004808b459c10e8aa70ff20204139866e8083334447b833b006d00f687985d906c6180c8de403990de45da004c0090799000e5228002806f002431040358dc2000a019c6fd000500b601190208057000c37e807d1d5e018488740298046114a004c0030dfa002400a8007003304f480f4009800618bc0038015001204ac082807301920064138917a802718bc0014009800618cc012813300060054003813d002600241ba40138006001c00a813d004e007479a8db90dbe011c00990630a0a35cc41780e5206a05140e3401da8d22cf4044926b20c641a4069801d00ca0fb483240278c56000a00dc5250005006600180070a5a435a004c0030002001c3a2862f0c5622c400d800903e61a6c1c0814d0e1a00948ae940910e6074400c8d8f01de05fc2d78016804b000c003852d004304f4082901e80130024001401b8006001c31783cb08ca115c5ea817129ca12141cb803700cd0066003802a802f453c8a680611f050056296800280273cd40259064801b18cc00140059f46452c11291728007001c0018013019200549134003800a07a400181cd002607840064013800a01cc043800303aa0054034400d819200546f54005800a0cfc00a800d20850016006801b0042001400b80c30002006400940178002005a010c0210036021c0ea800d0266005480a4005801a005400292268043006c00680d5002a20543ff888b0089006e00a800d244e0004330800d002a00f400940158036065c00a801b8036015c029401b804e021c31880250036020c010865501aa217445580290c4e027a014c66b0bfe00d48968ee30b0a075c7df81a680370094043801b01aa2c240634025800202ac00dc6550041006610981e8802f03040e693990155004e0998078800f147c00380030a3e148400b4007802607cc290851f000e0c6c28f80190006004c02e40198a3e005e003831d000206741ab910c80271484003851f0a3a004c28d8e670c4e005c00c811b28d20c6c22185f30002048c289850d023a03c40d2816321e6038c9b981d904f601b40388040803351a418d81ea802f189c32e851d0a3e0004009800709b21484280831b0e26) (q (ReplayFast.packedGroup 3 0x3db400a800d005200540069099003a004c00180070192005401090d70cde002c01b4003802a0034003806f001e009401d8043000a445402580470026000c00f83cb0f7a44dc32f914f044216bc01690f28007005400685110a12000c1bb820507da427c8ca906307061cc40d68107229a0774008400580320094018800f00de0054003803500261a44345869b000a144428380091d6607cc05180231492402401e804080131444007806f001a001c00c803522ba00e417d80610246002403580ea800b1a6c34586910026003401f803b001e01bc00a8007005e00ac01c800500c24a54004c009002d00ae00c8035008a) (ReplayFast.packedGroup 0 0x66000400d80270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41304 : (runProg 6 (evenMask 217) (s41304,get4 s41304 0) p41304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41304 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z6993 u28 28),(R u1 Z5 1)⟩,⟨Z922,(R Z4696 u117 117),Z922,Z922⟩,⟨(R u116 Z1850 116),Z5489,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2629,Z6270,Z2629,Z2629⟩⟩,⟨⟨(R Z188 u84 84),Z3835,(R (R Z7173 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R u7 Z1132 7),Z4857,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z5668 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,Z6446,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z370 71),(R Z4150 u84 84),(R (R Z7428 u16 16) u80 80),(R u71 Z370 71)⟩,⟨Z1388,(R (R Z5134 u84 84) u117 117),Z1388,Z1388⟩,⟨Z2187,Z5782,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6654,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z599,Z4470,Z7706,Z599⟩,⟨(R Z1658 u80 80),Z5267,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2391 126),Z6026,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,Z6795,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R (R Z7073 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z973,(R Z4758 u84 84),Z973,Z973⟩,⟨Z1879,Z5592,Z1879,Z1879⟩,⟨Z2658,(R (R Z6316 u16 16) u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u14 Z267 14),Z3877,(R Z7251 u28 28),(R u14 Z267 14)⟩,⟨(R u71 Z1171 71),Z4884,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z5697,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z6496 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4196,(R (R Z7462 u16 16) u80 80),(R u65 Z430 65)⟩,⟨(R u29 Z1461 29),(R Z5156 u84 84),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5834 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3209 126),Z6720,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4524,(R Z7760 u28 28),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1703 65),Z5298,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2435,Z6080,Z2435,Z2435⟩,⟨Z3456,Z6834,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7097 u28 28),(R u1 Z43 1)⟩,⟨Z1077,Z4801,Z1077,Z1077⟩,⟨Z1926,(R Z5613 u117 117),Z1926,Z1926⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z310 7),Z3992,Z7309,(R u7 Z310 7)⟩,⟨(R u120 Z1217 120),(R Z5062 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2068 120),(R Z5728 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2961 121),(R Z6538 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4248,Z7503,(R (R Z491 u78 78) u90 90)⟩,⟨(R u29 Z1569 29),(R (R Z5188 u84 84) u117 117),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2302,(R Z5865 u117 117),Z2302,Z2302⟩,⟨(R u126 Z3294 126),Z6748,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4572,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z5441,Z1752,Z1752⟩,⟨(R u108 Z2481 108),Z6172,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R Z7128 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R Z4834 u117 117),Z1107,Z1107⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6404,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4034 u117 117),(R (R Z7400 u16 16) u80 80),(R u71 Z330 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z5098 u84 84) u117 117),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5752,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3048 121),Z6584,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4355 u117 117),(R Z7589 u28 28),(R u107 Z538 107)⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨Z2348,Z5986,Z2348,Z2348⟩,⟨Z3333,Z6773,Z3333,Z3333⟩⟩,⟨⟨(R u26 Z875 26),Z4646,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1790 u43 43),Z5462,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2547 121),Z6214,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R (R Z6938 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7022,(R u1 Z13 1)⟩,⟨Z940,Z4707,Z940,Z940⟩,⟨(R u116 Z1854 116),(R Z5495 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2635 u52 52),Z6292,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z192 u84 84),Z3859,(R (R Z7189 u16 16) u80 80),(R Z192 u84 84)⟩,⟨(R u7 Z1141 7),Z4862,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5682,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6454 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4162 u84 84),(R (R Z7438 u16 16) u80 80),(R u1 Z392 1)⟩,⟨Z1392,(R Z5140 u84 84),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5817,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3197 126),Z6672,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u29 Z615 29),Z4484,(R Z7734 u28 28),(R u29 Z615 29)⟩,⟨(R u1 Z1668 1),Z5272,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2409,(R (R Z6042 u16 16) u80 80),Z2409,Z2409⟩,⟨Z3422,(R Z6808 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R (R Z7077 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4763 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1895,Z5597,Z1895,Z1895⟩,⟨(R u116 Z2694 116),(R (R Z6326 u16 16) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z289,Z3881,Z7282,Z289⟩,⟨Z1182,Z4889,Z1182,Z1182⟩,⟨Z2031,(R Z5703 u117 117),Z2031,Z2031⟩,⟨(R u121 Z2949 121),Z6506,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4212,(R (R Z7468 u16 16) u80 80),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R Z5168 u84 84) u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5842,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3229,Z6731,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z720 7),Z4531,Z7834,(R u7 Z720 7)⟩,⟨Z1718,Z5305,Z1718,Z1718⟩,⟨(R u107 Z2440 107),Z6098,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3491,(R Z6842 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7102,(R u65 Z63 65)⟩,⟨Z1086,Z4806,Z1086,Z1086⟩,⟨Z1934,Z5626,Z1934,Z1934⟩,⟨(R Z2743 u61 61),Z6368,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4006,Z7326,(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),(R Z5067 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2073 120),Z5733,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,Z4325,Z7517,Z499⟩,⟨Z1585,Z5212,Z1585,Z1585⟩,⟨Z2313,Z5956,Z2313,Z2313⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6753,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4582,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5446,Z1758,Z1758⟩,⟨Z2488,Z6182,Z2488,Z2488⟩,⟨Z3530,Z6918,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R Z7132 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z4839,Z1114,Z1114⟩,⟨Z1965,Z5653,Z1965,Z1965⟩,⟨Z2825,Z6414,Z2825,Z2825⟩⟩,⟨⟨Z334,Z4044,(R (R Z7404 u16 16) u80 80),Z334⟩,⟨Z1369,(R Z5116 u84 84),Z1369,Z1369⟩,⟨(R u121 Z2128 121),(R Z5764 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6602,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4422,Z7605,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1633,Z5252,Z1633,Z1633⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5994,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3351,(R (R Z6781 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u26 Z884 26),Z4654,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u107 Z1805 107),Z5467,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6232,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3575,Z6946,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7043 u28 28),(R u1 Z17 1)⟩,⟨Z958,(R Z4718 u117 117),Z958,Z958⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5501,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2644 116),(R (R Z6300 u16 16) u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R (R Z7195 u16 16) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z4867,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5687,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6464,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4168 u84 84),(R (R (R Z7446 u16 16) u28 28) u80 80),(R u1 Z405 1)⟩,⟨Z1430,(R Z5146 u84 84),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5822,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3201 126),Z6688,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4498 u117 117),(R Z7742 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨(R u1 Z1678 1),Z5285,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2426 u43 43),Z6052,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,Z6813,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7083,(R u65 Z34 65)⟩,⟨Z1046,Z4771,Z1046,Z1046⟩,⟨Z1902,Z5602,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6338 u16 16) u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z296,Z3895,(R (R (R Z7297 u16 16) u28 28) u80 80),Z296⟩,⟨Z1199,(R Z4894 u117 117),Z1199,Z1199⟩,⟨Z2045,Z5710,Z2045,Z2045⟩,⟨(R u121 Z2953 121),Z6514,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4227,(R (R Z7476 u16 16) u80 80),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u29 Z1554 29),(R (R Z5174 u84 84) u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2280 108),(R Z5848 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6736,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4540 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5312,Z1729,Z1729⟩,⟨(R u107 Z2446 107),(R (R Z6112 u16 16) u80 80),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3501,Z6869,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z7110,(R u65 Z67 65)⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨Z1945,Z5631,Z1945,Z1945⟩,⟨(R u62 Z2777 62),Z6378,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4018,Z7347,(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5072 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2083,(R Z5739 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z6560 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4331,(R Z7525 u28 28),(R Z519 u43 43)⟩,⟨Z1597,(R Z5218 u117 117),Z1597,Z1597⟩,⟨(R Z2320 u61 61),Z5968,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3319,Z6757,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4623,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z5452,Z1762,Z1762⟩,⟨Z2507,(R Z6194 u28 28),Z2507,Z2507⟩,⟨Z3545,(R Z6922 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z156,Z3809,Z7145,Z156⟩,⟨Z1121,Z4844,Z1121,Z1121⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨(R Z2848 u56 56),Z6422,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4123 u84 84),(R (R Z7412 u16 16) u80 80),(R u7 Z340 7)⟩,⟨Z1374,(R (R Z5123 u84 84) u117 117),Z1374,Z1374⟩,⟨(R (R Z2157 u44 44) u58 58),Z5769,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6626,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4446,(R Z7646 u28 28),Z580⟩,⟨Z1641,Z5257,Z1641,Z1641⟩,⟨(R u62 Z2365 62),Z6002,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3359,(R (R Z6785 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4666,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨(R (R Z2586 u52 52) u58 58),Z6244,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3593,Z6952,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R (R Z7069 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z4753 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1862 108),Z5508,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2648 116),(R (R Z6308 u16 16) u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,Z7203,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4879 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5692,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6484,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4176 u84 84) u117 117),(R (R (R Z7452 u16 16) u28 28) u80 80),(R u65 Z422 65)⟩,⟨(R Z1443 u90 90),(R Z5151 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2241 107),(R Z5828 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3205 126),Z6715,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z661 14),Z4508,(R Z7749 u28 28),(R u14 Z661 14)⟩,⟨(R u65 Z1695 65),Z5290,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2431,Z6070,Z2431,Z2431⟩,⟨Z3439,Z6824,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7089,(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4778,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1922 u117 117),Z5609,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2723,Z6350,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z304 7),Z3955,(R (R Z7301 u16 16) u80 80),(R u7 Z304 7)⟩,⟨(R Z1207 u56 56),Z4903,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2055 u56 56),Z5716,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2957 121),Z6530,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4238 u117 117),(R Z7491 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1558,(R Z5181 u84 84),Z1558,Z1558⟩,⟨(R u108 Z2286 108),(R Z5858 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3260,Z6741,Z3260,Z3260⟩⟩,⟨⟨(R u71 Z749 71),Z4559,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5435,Z1744,Z1744⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6132 u28 28),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3512,(R (R Z6886 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7120,(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),Z4828,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1952,Z5637,Z1952,Z1952⟩,⟨(R u62 Z2790 62),Z6390,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4023,(R Z7357 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5094 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5745,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3031 57),Z6574,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z525,Z4350,Z7556,Z525⟩,⟨(R Z1602 u93 93),Z5239,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2344,Z5976,Z2344,Z2344⟩,⟨Z3325,Z6766,Z3325,Z3325⟩⟩,⟨⟨Z859,(R Z4636 u117 117),Z859,Z859⟩,⟨Z1768,Z5457,Z1768,Z1768⟩,⟨(R u57 Z2525 57),Z6206,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3563,(R (R Z6934 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z162,Z3824,Z7153,Z162⟩,⟨Z1126,Z4849,Z1126,Z1126⟩,⟨Z1975,Z5664,Z1975,Z1975⟩,⟨(R u120 Z2857 120),Z6430,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4142 u84 84),(R (R Z7417 u16 16) u80 80),(R u71 Z363 71)⟩,⟨Z1379,(R Z5130 u84 84),Z1379,Z1379⟩,⟨(R u108 Z2164 108),(R Z5775 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u116 Z3106 116),Z6642,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4456 u117 117),(R Z7691 u28 28),(R u108 Z587 108)⟩,⟨Z1654,Z5262,Z1654,Z1654⟩,⟨(R u126 Z2380 126),Z6010,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,(R (R Z6790 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z915 u90 90),(R Z4679 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5484 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2598 116),(R Z6256 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3610,(R Z6961 u28 28),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z6994 u28 28),(R u1 Z6 1)⟩,⟨Z926,Z4701,Z926,Z926⟩,⟨Z1851,Z5492,Z1851,Z1851⟩,⟨Z2632,Z6272,Z2632,Z2632⟩⟩,⟨⟨Z189,Z3837,Z7174,Z189⟩,⟨(R u7 Z1135 7),Z4858,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5670,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,Z6448,Z2869,Z2869⟩⟩,⟨⟨(R Z386 u80 80),(R Z4151 u84 84),(R (R (R Z7434 u16 16) u28 28) u80 80),(R Z386 u80 80)⟩,⟨Z1389,(R Z5136 u84 84),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3191 62),Z6656,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u29 (R u14 Z602 14) 29),Z4472,Z7707,(R u29 (R u14 Z602 14) 29)⟩,⟨Z1659,Z5269,Z1659,Z1659⟩,⟨(R Z2396 u78 78),Z6028,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3386,(R Z6796 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R (R Z7074 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z976,(R Z4760 u84 84),Z976,Z976⟩,⟨Z1885,Z5593,Z1885,Z1885⟩,⟨Z2659,(R (R Z6318 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z270,Z3878,Z7265,Z270⟩,⟨(R u71 Z1172 71),(R Z4885 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z5698 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z6498,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4204,(R (R Z7463 u16 16) u80 80),(R u65 Z431 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5165 u84 84),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5837,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3210 126),(R Z6721 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z705,Z4527,(R Z7762 u28 28),Z705⟩,⟨(R u65 Z1704 65),(R Z5299 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2437,Z6082,Z2437,Z2437⟩,⟨Z3458,(R Z6839 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7099,(R u1 Z44 1)⟩,⟨Z1079,Z4802,Z1079,Z1079⟩,⟨Z1927,Z5615,Z1927,Z1927⟩,⟨Z2735,(R Z6362 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4000,Z7314,(R u7 Z314 7)⟩,⟨Z1222,(R Z5063 u84 84),Z1222,Z1222⟩,⟨(R u120 Z2070 120),Z5730,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2962 121),(R Z6542 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4252,Z7504,(R (R Z492 u78 78) u90 90)⟩,⟨Z1571,(R (R Z5189 u84 84) u117 117),Z1571,Z1571⟩,⟨Z2304,Z5868,Z2304,Z2304⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6749 u16 16) u80 80),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4575 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5442,Z1755,Z1755⟩,⟨Z2482,(R (R Z6174 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3524,Z6896,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R Z7129 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z4836,Z1108,Z1108⟩,⟨Z1959,(R Z5648 u117 117),Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z6406,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4035 u117 117),(R (R (R Z7401 u16 16) u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5100 u84 84),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5761,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3055 121),Z6592,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z540,(R Z4356 u117 117),(R Z7591 u28 28),Z540⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5248,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z5988,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z6776,Z3337,Z3337⟩⟩,⟨⟨Z877,Z4647,Z877,Z877⟩,⟨(R Z1791 u43 43),Z5463,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2548 121),Z6216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R (R Z6939 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7026,(R u1 Z14 1)⟩,⟨Z941,(R Z4714 u117 117),Z941,Z941⟩,⟨(R u108 Z1855 108),Z5497,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2637 u52 52),(R (R Z6294 u16 16) u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z194,Z3860,(R (R Z7191 u16 16) u80 80),Z194⟩,⟨(R u7 Z1143 7),Z4863,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5683 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4163 u84 84),(R (R Z7439 u16 16) u80 80),(R u1 Z396 1)⟩,⟨Z1393,(R Z5141 u84 84),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5818,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3198 126),Z6678,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z638,Z4486,(R Z7735 u28 28),Z638⟩,⟨(R u1 Z1672 1),(R Z5273 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2417,(R (R Z6044 u16 16) u80 80),Z2417,Z2417⟩,⟨Z3424,Z6809,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R (R Z7079 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4764 u84 84) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1897,Z5598,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6328 u16 16) u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z292,Z3882,(R (R Z7293 u16 16) u80 80),Z292⟩,⟨Z1183,(R Z4890 u117 117),Z1183,Z1183⟩,⟨Z2032,(R Z5704 u117 117),Z2032,Z2032⟩,⟨(R u121 Z2950 121),Z6508,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4215,(R (R Z7469 u16 16) u80 80),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u126 Z1541 126),(R Z5170 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5843 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3231,(R (R Z6733 u16 16) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z4532,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5306,Z1723,Z1723⟩,⟨Z2441,Z6100,Z2441,Z2441⟩,⟨Z3495,(R Z6843 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,Z7106,(R u65 Z64 65)⟩,⟨Z1088,Z4807,Z1088,Z1088⟩,⟨Z1937,Z5627,Z1937,Z1937⟩,⟨(R Z2744 u61 61),Z6370,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4010,Z7332,(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5068 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2075 120),(R Z5734 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,Z4327,(R Z7522 u28 28),Z514⟩,⟨Z1586,Z5214,Z1586,Z1586⟩,⟨(R Z2316 u61 61),Z5960,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3306 126),(R Z6754 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4583,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,Z5447,Z1759,Z1759⟩,⟨(R u108 Z2491 108),Z6184,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3531,Z6919,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R Z7134 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,Z4841,Z1116,Z1116⟩,⟨Z1966,Z5655,Z1966,Z1966⟩,⟨Z2836,Z6416,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),Z4046,(R (R Z7405 u16 16) u80 80),(R u7 Z335 7)⟩,⟨Z1370,(R Z5117 u84 84),Z1370,Z1370⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6606,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4432,Z7607,(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1634,Z5253,Z1634,Z1634⟩,⟨(R u62 Z2360 62),Z5996,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,(R (R Z6782 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z887,Z4655,Z887,Z887⟩,⟨(R u107 Z1808 107),Z5468,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6234 u16 16) u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3579,Z6947,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7045,(R u1 Z18 1)⟩,⟨Z961,(R Z4720 u117 117),Z961,Z961⟩,⟨(R u108 Z1859 108),Z5502,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2645 116),(R (R Z6302 u16 16) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R (R Z7196 u16 16) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z4876,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5688,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6468,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u84 84),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u65 Z415 65)⟩,⟨Z1439,(R Z5147 u84 84),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5824 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3202 126),Z6706,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4499 u117 117),(R Z7743 u28 28),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),Z5286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u43 43),Z6058,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3433,Z6815,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z7084,(R u1 Z36 1)⟩,⟨Z1050,Z4772,Z1050,Z1050⟩,⟨Z1919,(R Z5604 u117 117),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6340 u16 16) u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3903 u84 84),(R (R Z7298 u16 16) u80 80),(R Z297 u78 78)⟩,⟨Z1203,Z4896,Z1203,Z1203⟩,⟨Z2048,Z5711,Z2048,Z2048⟩,⟨(R u121 Z2954 121),Z6516,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4228,(R (R Z7478 u16 16) u80 80),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u29 Z1555 29),(R Z5176 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2281 108),(R Z5849 u117 117),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3257,Z6737,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z745 71),Z4547,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5431,Z1734,Z1734⟩,⟨Z2451,Z6114,Z2451,Z2451⟩,⟨Z3503,Z6871,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7111,(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),Z4812,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1948,Z5632,Z1948,Z1948⟩,⟨(R u62 Z2780 62),Z6380,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4019,(R Z7353 u28 28),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5090 u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z6566 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z520,Z4332,(R Z7526 u28 28),Z520⟩,⟨Z1598,Z5220,Z1598,Z1598⟩,⟨Z2330,(R (R Z5970 u16 16) u80 80),Z2330,Z2330⟩,⟨Z3321,Z6759,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4624,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5453,Z1763,Z1763⟩,⟨(R u57 Z2509 57),(R Z6196 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6923,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z157,Z3818,Z7146,Z157⟩,⟨Z1123,(R Z4845 u117 117),Z1123,Z1123⟩,⟨Z1972,(R Z5659 u117 117),Z1972,Z1972⟩,⟨(R Z2849 u56 56),Z6424,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4124 u84 84),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u7 Z341 7)⟩,⟨Z1375,(R Z5125 u84 84),Z1375,Z1375⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z5770 u117 117),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6632,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4450,(R Z7688 u28 28),(R u108 Z581 108)⟩,⟨Z1643,Z5258,Z1643,Z1643⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6004,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3372,(R (R Z6786 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4667,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,Z5481,Z1822,Z1822⟩,⟨(R u116 Z2589 116),Z6248,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3594,Z6953,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R (R Z7070 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z4755 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1863 116),Z5587,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2649 116),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R Z7205 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z4881,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z5693,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6490,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4182 u84 84),(R (R Z7453 u16 16) u80 80),(R u65 Z424 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5152 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5830,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3206 126),(R (R Z6716 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4510,(R Z7753 u28 28),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z5292,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2432 107),Z6074,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3451,(R Z6829 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7090,(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4780 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),Z5610,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2725,Z6352,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z305 7),(R Z3978 u84 84),(R (R Z7302 u16 16) u80 80),(R u7 Z305 7)⟩,⟨(R Z1208 u56 56),(R Z5058 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2059 120),Z5725,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4239 u117 117),Z7492,(R Z488 u78 78)⟩,⟨Z1560,(R Z5182 u84 84),Z1560,Z1560⟩,⟨(R u108 Z2287 108),(R Z5859 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3291 126),Z6742,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4564,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5436,Z1746,Z1746⟩,⟨(R (R Z2478 u16 16) u64 64),Z6134,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3517,Z6888,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3780,Z7121,Z87⟩,⟨Z1103,Z4830,Z1103,Z1103⟩,⟨Z1954,(R Z5639 u117 117),Z1954,Z1954⟩,⟨(R u62 Z2792 62),Z6392,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4024,(R Z7361 u28 28),(R u71 Z327 71)⟩,⟨Z1341,(R Z5095 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5746,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z6576,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4351,(R Z7568 u28 28),(R u107 Z526 107)⟩,⟨(R Z1603 u93 93),Z5241,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2345,Z5978,Z2345,Z2345⟩,⟨Z3326,Z6768,Z3326,Z3326⟩⟩,⟨⟨Z864,Z4642,Z864,Z864⟩,⟨Z1771,Z5458,Z1771,Z1771⟩,⟨(R u121 Z2535 121),Z6208,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R (R Z6935 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z163,Z3825,Z7158,Z163⟩,⟨Z1127,Z4853,Z1127,Z1127⟩,⟨Z1976,Z5665,Z1976,Z1976⟩,⟨(R u120 Z2858 120),Z6432,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4143 u84 84),(R (R Z7418 u16 16) u80 80),(R u71 Z364 71)⟩,⟨Z1381,(R Z5131 u84 84),Z1381,Z1381⟩,⟨(R u108 Z2173 108),Z5777,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3116 108),Z6644,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z588 108),Z4462,(R Z7692 u28 28),(R u108 Z588 108)⟩,⟨(R Z1655 u80 80),Z5263,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 Z2382 126),Z6012,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,(R (R Z6792 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4680 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,Z5486,Z1845,Z1845⟩,⟨(R u116 Z2602 116),Z6260,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3613,(R Z6972 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z6995 u28 28),(R u1 Z7 1)⟩,⟨Z932,Z4703,Z932,Z932⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5493,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2633,Z6276,Z2633,Z2633⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z7178 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),Z4860,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5671,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u117 117),Z6450,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z387,(R Z4152 u84 84),(R (R Z7436 u16 16) u80 80),Z387⟩,⟨Z1390,(R Z5137 u84 84),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6664,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),Z4474,Z7713,(R u29 (R u14 Z605 14) 29)⟩,⟨(R u1 Z1663 1),Z5270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6036,Z2401,Z2401⟩,⟨Z3388,Z6797,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R (R Z7075 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z982,(R Z4761 u84 84),Z982,Z982⟩,⟨Z1893,(R Z5594 u117 117),Z1893,Z1893⟩,⟨Z2665,(R (R Z6322 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨Z285,Z3879,Z7267,Z285⟩,⟨(R u71 Z1174 71),Z4887,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,Z4208,(R (R Z7465 u16 16) u80 80),Z436⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5166 u84 84),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3211,Z6725,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),Z4528,Z7803,(R u7 Z716 7)⟩,⟨Z1706,Z5301,Z1706,Z1706⟩,⟨(R u107 Z2438 107),Z6084,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3488,(R Z6840 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,Z7100,(R u1 Z45 1)⟩,⟨Z1082,Z4803,Z1082,Z1082⟩,⟨Z1928,Z5616,Z1928,Z1928⟩,⟨(R Z2740 u61 61),(R Z6364 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4002,Z7321,(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),(R Z5065 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2071,Z5731,Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R Z6544 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4320,(R Z7512 u28 28),Z493⟩,⟨Z1578,(R Z5192 u84 84),Z1578,Z1578⟩,⟨Z2306,(R Z5871 u117 117),Z2306,Z2306⟩,⟨(R u126 Z3303 126),Z6750,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4576 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z5443,Z1756,Z1756⟩,⟨(R u108 Z2485 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3525,Z6901,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R Z7130 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,Z4837,Z1110,Z1110⟩,⟨Z1961,(R Z5649 u117 117),Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z6408,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4042,(R (R Z7402 u16 16) u80 80),(R u71 Z332 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5101 u84 84),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5762,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6598,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z546,Z4364,(R Z7592 u28 28),Z546⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5250,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),(R Z5990 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,(R (R Z6779 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u26 Z879 26),Z4648,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1792,Z5465,Z1792,Z1792⟩,⟨(R Z2556 u117 117),Z6224,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,(R (R Z6940 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R (R Z7038 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z942,(R Z4715 u117 117),Z942,Z942⟩,⟨(R u116 Z1856 116),Z5498,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2642 116),(R (R Z6296 u16 16) u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R (R (R Z7192 u16 16) u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4864 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5685,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6460,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u84 84),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1426,(R Z5142 u84 84),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5819 u117 117),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3199 126),Z6680,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4490,(R Z7736 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1674 1),Z5275,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2423 u43 43),Z6048,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,Z6810,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R (R Z7081 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1023,(R Z4766 u84 84),Z1023,Z1023⟩,⟨Z1898,Z5600,Z1898,Z1898⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6330 u16 16) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R (R Z7294 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1193,Z4892,Z1193,Z1193⟩,⟨Z2035,Z5707,Z2035,Z2035⟩,⟨(R u121 Z2951 121),Z6510,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4216,(R (R Z7471 u16 16) u80 80),(R u14 Z453 14)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5171 u84 84),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5845,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6734,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4536,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5308 u117 117),Z1724,Z1724⟩,⟨Z2443,Z6108,Z2443,Z2443⟩,⟨Z3498,(R Z6847 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7107,(R u65 Z65 65)⟩,⟨Z1089,Z4808,Z1089,Z1089⟩,⟨Z1940,(R Z5628 u117 117),Z1940,Z1940⟩,⟨(R Z2745 u61 61),Z6374,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4011,(R Z7333 u28 28),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5069 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2076 120),Z5736,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6552 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4328,(R Z7523 u28 28),(R Z515 u43 43)⟩,⟨Z1588,Z5215,Z1588,Z1588⟩,⟨(R Z2318 u61 61),Z5962,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z847 65),Z4584,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5448,Z1760,Z1760⟩,⟨(R u108 Z2497 108),Z6188,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3533,Z6920,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R Z7136 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z4842,Z1118,Z1118⟩,⟨Z1968,Z5656,Z1968,Z1968⟩,⟨Z2837,Z6418,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),(R Z4121 u84 84),(R (R Z7406 u16 16) u80 80),(R u7 Z337 7)⟩,⟨Z1372,(R Z5119 u84 84),Z1372,Z1372⟩,⟨Z2141,Z5767,Z2141,Z2141⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6610,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z574,Z4439,Z7613,Z574⟩,⟨Z1637,(R Z5254 u117 117),Z1637,Z1637⟩,⟨(R u62 Z2362 62),Z5998,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z897,(R Z4659 u117 117),Z897,Z897⟩,⟨Z1814,(R Z5469 u117 117),Z1814,Z1814⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6236 u16 16) u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3589,Z6948,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z7053 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4732,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5504 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2646 116),(R (R Z6304 u16 16) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R (R Z7197 u16 16) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z4877,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z5689 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2920 120),Z6472,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4171 u84 84),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u65 Z418 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5149 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2228 107),Z5826,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3203 126),Z6708,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4500 u117 117),(R Z7745 u28 28),(R u14 Z657 14)⟩,⟨(R u65 Z1692 65),Z5287,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2428 107),(R Z6062 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3434,Z6818,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7085 u28 28),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),Z4773,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1920 u117 117),Z5606,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6346 u16 16) u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3935,(R (R Z7299 u16 16) u80 80),(R Z298 u78 78)⟩,⟨(R Z1205 u56 56),(R Z4899 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),(R Z5713 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2955 121),Z6522,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4231,(R (R Z7480 u16 16) u80 80),Z470⟩,⟨(R u29 Z1556 29),(R Z5177 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2283 108),Z5852,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3258,(R Z6738 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z746 71),Z4548,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z5432,Z1739,Z1739⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3505,Z6877,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,Z7112,(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),Z4826,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1949,(R Z5634 u117 117),Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z6382,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4021,(R Z7354 u28 28),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5091 u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5742,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z6570,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z522,Z4340,(R Z7530 u28 28),Z522⟩,⟨(R Z1600 u93 93),Z5236,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2336,(R (R Z5972 u16 16) u80 80),Z2336,Z2336⟩,⟨Z3322,Z6761,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z854 65),Z4630,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,Z5454,Z1764,Z1764⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R (R Z6932 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3822,Z7147,Z160⟩,⟨Z1124,Z4847,Z1124,Z1124⟩,⟨Z1973,Z5661,Z1973,Z1973⟩,⟨(R Z2850 u56 56),Z6426,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4138 u84 84),(R (R Z7415 u16 16) u80 80),(R u7 Z344 7)⟩,⟨Z1376,(R Z5127 u84 84),Z1376,Z1376⟩,⟨(R Z2161 u58 58),Z5772,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6634,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4452,(R Z7689 u28 28),(R u108 Z582 108)⟩,⟨Z1650,Z5260,Z1650,Z1650⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6006,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3373,(R (R Z6787 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z913 u84 84),Z4668,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z5482,Z1825,Z1825⟩,⟨(R u116 Z2590 116),Z6252,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3595,Z6954,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R (R Z7071 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z969,(R Z4756 u84 84),Z969,Z969⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5588,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2651,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3875,(R Z7238 u28 28),Z247⟩,⟨(R u71 Z1167 71),Z4882,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5694 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2924 120),Z6492,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4184 u84 84),(R (R Z7455 u16 16) u80 80),(R u65 Z427 65)⟩,⟨(R Z1445 u84 84),(R (R Z5153 u84 84) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5831,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3207 126),Z6717,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4514,(R Z7754 u28 28),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1700 65),(R Z5294 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2433 107),Z6076,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3452,Z6831,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7095,(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4782,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨Z2726,Z6354,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z308 7),(R Z3979 u84 84),Z7307,(R u7 Z308 7)⟩,⟨Z1210,(R Z5060 u84 84),Z1210,Z1210⟩,⟨(R u120 Z2064 120),Z5726,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2959 121),(R Z6534 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4240 u117 117),Z7501,(R (R Z489 u78 78) u90 90)⟩,⟨(R u29 Z1566 29),(R (R Z5183 u84 84) u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2294 108),Z5862,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6743,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z754 u80 80),Z4566,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1750,Z5437,Z1750,Z1750⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6138,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3519,(R Z6891 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3782,Z7122,Z88⟩,⟨Z1104,Z4831,Z1104,Z1104⟩,⟨Z1955,Z5641,Z1955,Z1955⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6400,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4026,(R (R Z7398 u16 16) u80 80),(R u71 Z328 71)⟩,⟨Z1358,(R Z5096 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z5748 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),Z6580,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4353 u117 117),(R Z7578 u28 28),(R u107 Z529 107)⟩,⟨Z1604,(R Z5243 u117 117),Z1604,Z1604⟩,⟨Z2346,Z5980,Z2346,Z2346⟩,⟨Z3327,Z6770,Z3327,Z3327⟩⟩,⟨⟨(R u26 Z866 26),Z4643,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1787 u43 43),Z5459,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2541 121),Z6210,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z7160,Z164⟩,⟨Z1128,Z4854,Z1128,Z1128⟩,⟨Z1977,Z5666,Z1977,Z1977⟩,⟨(R u120 Z2859 120),Z6438,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4146 u84 84),(R (R (R Z7424 u16 16) u28 28) u80 80),(R u71 Z366 71)⟩,⟨Z1384,(R Z5132 u84 84),Z1384,Z1384⟩,⟨(R u108 Z2175 108),Z5778,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6650,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u108 Z592 108),Z4464,(R Z7696 u28 28),(R u108 Z592 108)⟩,⟨(R Z1656 u80 80),(R Z5264 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 Z2386 126),Z6018,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨Z917,Z4687,Z917,Z917⟩,⟨(R u108 Z1846 108),Z5487,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2611,Z6264,Z2611,Z2611⟩,⟨Z3614,Z6976,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z6996 u28 28),(R u1 Z12 1)⟩,⟨Z938,Z4704,Z938,Z938⟩,⟨(R u108 Z1853 108),Z5494,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2634 u52 52),Z6284,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z191 u84 84),Z3858,(R (R Z7188 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u7 Z1139 7),Z4861,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5681,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6452,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4160 u84 84),(R (R Z7437 u16 16) u80 80),(R u1 Z389 1)⟩,⟨Z1391,(R Z5138 u84 84),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5788,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3195 126),Z6670,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),Z4482,(R Z7733 u28 28),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u1 Z1666 1),Z5271,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z6040,Z2404,Z2404⟩,⟨Z3390,Z6806,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R (R Z7076 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4762 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1894,Z5596,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6324 u16 16) u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z286,Z3880,Z7273,Z286⟩,⟨(R u71 Z1175 71),Z4888,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5701,Z2030,Z2030⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6502,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,Z4211,(R (R Z7467 u16 16) u80 80),Z440⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5167 u84 84),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5841,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3228,Z6726,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z719 7),Z4530,Z7805,(R u7 Z719 7)⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨(R u107 Z2439 107),Z6092,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3489,(R Z6841 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,Z7101,(R u65 Z62 65)⟩,⟨Z1083,Z4805,Z1083,Z1083⟩,⟨Z1931,Z5625,Z1931,Z1931⟩,⟨(R Z2741 u61 61),Z6366,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4004,(R Z7322 u28 28),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R Z5066 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2072 120),Z5732,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2964 121),(R Z6546 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z496,Z4322,Z7513,Z496⟩,⟨Z1584,Z5211,Z1584,Z1584⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6751,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4581,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5444,Z1757,Z1757⟩,⟨(R u108 Z2486 108),Z6178,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3527,(R (R Z6902 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R Z7131 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,Z4838,Z1113,Z1113⟩,⟨Z1963,Z5652,Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R Z6412 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4043,(R (R Z7403 u16 16) u80 80),(R u71 Z333 71)⟩,⟨Z1368,(R Z5115 u84 84),Z1368,Z1368⟩,⟨(R u121 Z2126 121),Z5763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z6600,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z548,Z4368,(R Z7596 u28 28),Z548⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5251,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2356 62),(R Z5992 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R (R Z6780 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u26 Z882 26),Z4650,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u107 Z1796 107),Z5466,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2560,Z6230,Z2560,Z2560⟩,⟨Z3574,(R (R Z6941 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7040,(R u1 Z16 1)⟩,⟨Z943,(R Z4716 u117 117),Z943,Z943⟩,⟨Z1857,(R Z5499 u117 117),Z1857,Z1857⟩,⟨(R u116 Z2643 116),(R (R Z6298 u16 16) u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R (R Z7194 u16 16) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z4866,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5686,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2914 120),Z6462,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4167 u84 84),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u1 Z402 1)⟩,⟨Z1427,(R (R Z5144 u84 84) u117 117),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5821,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3200 126),Z6686,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4494,(R Z7741 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1677 1),Z5276,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2425,Z6050,Z2425,Z2425⟩,⟨Z3427,Z6811,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,Z7082,(R u65 Z33 65)⟩,⟨(R u29 Z1032 29),(R Z4767 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6332 u16 16) u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3886,(R (R Z7295 u16 16) u80 80),(R Z295 u78 78)⟩,⟨Z1194,Z4893,Z1194,Z1194⟩,⟨Z2041,Z5709,Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z6512,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4224,(R (R Z7474 u16 16) u80 80),(R u26 Z456 26)⟩,⟨Z1553,(R Z5172 u84 84),Z1553,Z1553⟩,⟨(R u108 Z2279 108),Z5846,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6735,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4539 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5309 u117 117),Z1726,Z1726⟩,⟨(R u107 Z2444 107),(R (R Z6110 u16 16) u80 80),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7108 u28 28),(R u65 Z66 65)⟩,⟨Z1092,(R Z4809 u117 117),Z1092,Z1092⟩,⟨Z1943,Z5630,Z1943,Z1943⟩,⟨Z2772,Z6376,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),Z4017,Z7340,(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5071 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z5737,Z2078,Z2078⟩,⟨Z3018,(R Z6558 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z518 u43 43),Z4329,(R Z7524 u28 28),(R Z518 u43 43)⟩,⟨Z1589,Z5216,Z1589,Z1589⟩,⟨(R Z2319 u61 61),Z5964,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z849 65),Z4587,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5450 u117 117),Z1761,Z1761⟩,⟨(R Z2504 u80 80),Z6190,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3534,Z6921,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7138,Z141⟩,⟨Z1119,Z4843,Z1119,Z1119⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨Z2839,Z6420,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z338 7),(R Z4122 u84 84),(R (R Z7411 u16 16) u80 80),(R u7 Z338 7)⟩,⟨Z1373,(R Z5121 u84 84),Z1373,Z1373⟩,⟨Z2145,Z5768,Z2145,Z2145⟩,⟨Z3071,Z6618,Z3071,Z3071⟩⟩,⟨⟨Z575,Z4440,(R Z7633 u28 28),Z575⟩,⟨Z1639,Z5256,Z1639,Z1639⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6000,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3357,(R (R Z6784 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z909,(R Z4660 u117 117),Z909,Z909⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨(R Z2585 u58 58),Z6240,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3591,(R Z6949 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R (R Z7068 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4751 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5505 u117 117),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2647 116),(R (R Z6306 u16 16) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R (R Z7199 u16 16) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z4878,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5691,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6476,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4175 u84 84) u117 117),(R (R (R Z7450 u16 16) u28 28) u80 80),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5150 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),Z5827,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3204 126),Z6713,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u14 Z659 14),Z4506,(R Z7747 u28 28),(R u14 Z659 14)⟩,⟨(R u65 Z1694 65),(R Z5288 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,Z6068,Z2430,Z2430⟩,⟨Z3437,(R Z6819 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,Z7088,(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),Z4774,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),Z5607,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2722,(R (R Z6348 u16 16) u80 80),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z302 7),Z3943,(R (R Z7300 u16 16) u80 80),(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),(R Z4900 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2054 u56 56),Z5715,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,Z4236,Z7489,Z481⟩,⟨(R u29 Z1557 29),(R (R Z5179 u84 84) u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2284 108),Z5855,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3259,Z6740,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z748 71),Z4552,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5433,Z1743,Z1743⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6130 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3509,Z6882,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R Z7118 u28 28),(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),Z4827,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z6384,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4022,(R Z7356 u28 28),(R u71 Z325 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5092 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2105 u43 43),(R Z5743 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3029 57),Z6572,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4344,Z7552,(R u107 Z523 107)⟩,⟨(R Z1601 u93 93),Z5237,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2342,Z5974,Z2342,Z2342⟩,⟨Z3323,(R (R Z6764 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z856 65),Z4632,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨(R u57 Z2518 57),Z6202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z6933 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z161,Z3823,Z7151,Z161⟩,⟨Z1125,Z4848,Z1125,Z1125⟩,⟨Z1974,Z5662,Z1974,Z1974⟩,⟨(R u120 Z2856 120),Z6428,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4141 u84 84),(R (R Z7416 u16 16) u80 80),(R u71 Z361 71)⟩,⟨Z1378,(R Z5128 u84 84),Z1378,Z1378⟩,⟨(R (R Z2162 u44 44) u58 58),Z5773,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6636,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z586,(R Z4455 u117 117),(R Z7690 u28 28),Z586⟩,⟨(R Z1653 u80 80),Z5261,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2377 126),Z6008,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R (R Z6788 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4671,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,Z5483,Z1831,Z1831⟩,⟨Z2596,(R Z6254 u28 28),Z2596,Z2596⟩,⟨Z3596,Z6958,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R (R (R Z7072 u16 16) u28 28) u80 80),(R u65 Z25 65)⟩,⟨Z971,(R Z4757 u84 84),Z971,Z971⟩,⟨Z1871,Z5590,Z1871,Z1871⟩,⟨Z2655,(R (R Z6314 u16 16) u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u14 Z264 14),Z3876,(R Z7249 u28 28),(R u14 Z264 14)⟩,⟨(R u71 Z1169 71),Z4883,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2928 120),(R Z6494 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4186 u84 84),(R (R Z7461 u16 16) u80 80),(R u65 Z428 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5155 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5833 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3208 126),Z6719,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4516,(R Z7756 u28 28),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1701 65),Z5296,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2434 107),Z6078,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3454,Z6832,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7096,(R u1 Z42 1)⟩,⟨Z1076,Z4800,Z1076,Z1076⟩,⟨Z1925,Z5612,Z1925,Z1925⟩,⟨Z2729,Z6358,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z309 7),Z3983,Z7308,(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R Z5061 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2067,Z5727,Z2067,Z2067⟩,⟨(R u121 Z2960 121),(R Z6536 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4247,(R Z7502 u28 28),(R Z490 u90 90)⟩,⟨(R u29 Z1568 29),(R Z5185 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3293 126),Z6747,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z811,Z4571,Z811,Z811⟩,⟨Z1751,(R Z5439 u117 117),Z1751,Z1751⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6152,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,Z7123,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z4832,Z1105,Z1105⟩,⟨Z1956,Z5642,Z1956,Z1956⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6402,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4030,(R (R Z7399 u16 16) u80 80),(R u71 Z329 71)⟩,⟨Z1360,(R Z5097 u84 84),Z1360,Z1360⟩,⟨(R u121 Z2119 121),(R Z5749 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6582,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4354 u117 117),(R Z7588 u28 28),(R u107 Z535 107)⟩,⟨(R Z1605 u93 93),Z5245,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2347,Z5984,Z2347,Z2347⟩,⟨Z3328,Z6771,Z3328,Z3328⟩⟩,⟨⟨(R u26 Z873 26),Z4644,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1788,(R Z5460 u117 117),Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z6212,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R (R Z6937 u16 16) u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z166,Z3833,Z7166,Z166⟩,⟨Z1129,(R Z4855 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5667,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2860 120),Z6440,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4148 u84 84),(R (R Z7426 u16 16) u80 80),(R u71 Z367 71)⟩,⟨Z1386,(R Z5133 u84 84),Z1386,Z1386⟩,⟨(R u108 Z2177 108),Z5781,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6652,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z593 u80 80),Z4468,Z7705,(R Z593 u80 80)⟩,⟨(R Z1657 u80 80),Z5266,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2388 126),Z6020,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z6794,Z3384,Z3384⟩⟩,⟨⟨Z919,Z4688,Z919,Z919⟩,⟨(R u116 Z1847 116),Z5488,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2613,Z6268,Z2613,Z2613⟩,⟨Z3615,(R Z6982 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41304 ok41304)
