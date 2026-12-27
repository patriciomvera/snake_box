import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29767 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223064075) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 128658296356966) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 15570763846) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 1026930675263766600) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8486367065097252634678) (lf 11879702699) (lf 11879702699)) (node (lf 65427317907479) (lf 6493974564656153624584) (lf 65427317907479) (lf 65427317907479)) (lf 14020074998952721350716)) (node (node (lf 14295408787) (lf 85767947091996) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 8855464081656258527296) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 86322065875085) (lf 117658213859356) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 882790194058133530) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539285))) (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 9150485875051465343020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 778319) (lf 101164466003980) (lf 778319) (lf 778319)) (lf 958547)) (node (node (lf 1302673) (lf 1008922873824018516) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 8855392018564662329398) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761481) (lf 7231889363602151653384) (lf 1761481) (lf 1761481)) (lf 3252619)) (node (node (lf 10256777031044682629126) (lf 9150359765465805717532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893667069982) (lf 8634031099575349706824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 1044946173620207628) (lf 15369789635) (lf 15369789635)) (lf 3195179)) (node (node (lf 6375596059) (lf 864785690750451752) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 9150611997831264501844) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062978719843958954) (lf 127555698163744) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 900814492534374444) (lf 10000375941) (lf 10000375941)) (node (lf 15771984035) (lf 116559775957036) (lf 15771984035) (lf 15771984035)) (node (lf 7584096333) (lf 7231754255613330292744) (lf 7584096333) (lf 7584096333)) (lf 958565)) (node (node (lf 3288473609) (lf 125351037190155) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 136351656640566) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810525) (lf 855758700689211400) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 1319061) (lf 8265006121918684200988) (lf 1319061) (lf 1319061)) (node (lf 106115691389089) (lf 9150666034429723279432) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906709733) (lf 1071938082557181972) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 53330676293661) (lf 13690830888) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 8855491115348650704982) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 999900283486847014) (lf 15906726093) (lf 15906726093)) (lf 3162479))) (node (node (node (lf 9740205138888510980100) (lf 1008906381149601846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234445) (lf 8634103141776224976940) (lf 11611234445) (lf 11611234445)) (node (lf 14430134467) (lf 1044916486537379848) (lf 14430134467) (lf 14430134467)) (lf 2039929)) (node (node (lf 1812127763) (lf 1080990363466727526) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 8855392024062220468288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832738461) (lf 5534689831825006821388) (lf 14832738461) (lf 14832738461)) (lf 3326229)) (node (node (lf 86871888846994) (lf 8265060165114212745244) (lf 86871888846994) (lf 86871888846994)) (node (lf 14161584323) (lf 1080976068271882316) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 101165136658454) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3195211)) (node (node (lf 1335331) (lf 1080992560946429992) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 16643981402) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143666798638) (lf 909828291610361904) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 123154362793995) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 8265006130714777223212) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 131957099724906) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192107241) (lf 1071978769453793374) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835717) (lf 13422878792) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 9150485880549023481910) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419007622332438) (lf 7453205256490795139080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17181802716)) (node (node (lf 1286293) (lf 6715389547731715719196) (lf 1286293) (lf 1286293)) (node (lf 2039993) (lf 9150639008433912496192) (lf 2039993) (lf 2039993)) (node (lf 17248821471) (lf 1044926382410612748) (lf 17248821471) (lf 17248821471)) (lf 3326241)) (node (node (lf 720662262378037388) (lf 10469720092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571876035) (lf 8855401042256591503444) (lf 125907571876035) (lf 125907571876035)) (node (lf 1925227) (lf 6494001599448057430048) (lf 1925227) (lf 1925227)) (lf 3359067))) (node (node (node (lf 1597603) (lf 112159246352424) (lf 1597603) (lf 1597603)) (node (lf 162730472685576) (lf 8265060173910305767468) (lf 162730472685576) (lf 162730472685576)) (node (lf 6375989319) (lf 101166210834470) (lf 6375989319) (lf 6375989319)) (lf 974899)) (node (node (lf 1433735) (lf 1080980467862077524) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 1008906378532306998) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745097) (lf 7231916385199915925512) (lf 1745097) (lf 1745097)) (lf 3326211)) (node (node (lf 12282224791) (lf 7822239228152575868956) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 117661166649416) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 720657308937617428) (lf 15504007331) (lf 15504007331)) (lf 3391789)) (node (node (lf 10805829787) (lf 11543085096) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 8855491114249139077204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742821) (lf 909815090625691680) (lf 7315742821) (lf 7315742821)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 94564040146951) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8855401020266358947884) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644405983100600336) (lf 8781280757807751200776) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 8121147479)) (node (node (lf 401425) (lf 1026943869403299936) (lf 401425) (lf 401425)) (node (lf 8855301943827497320592) (lf 9150485886046581620800) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6241869853) (lf 7453367386077380771848) (lf 6241869853) (lf 6241869853)) (lf 3293453)) (node (node (lf 1319049) (lf 8855301932278463594524) (lf 1319049) (lf 1319049)) (node (lf 141300197695665) (lf 8265096220299510841420) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 6493974572352735019030) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 10625756967207516225552) (lf 1008923970718318632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4899512329) (lf 136353804124246) (lf 4899512329) (lf 4899512329)) (node (lf 16175177901) (lf 882796791127900198) (lf 16175177901) (lf 16175177901)) (lf 3342703))) (node (node (node (lf 900799099506311300) (lf 12214919222) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 126455380754476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308438262509879364) (lf 828744803935240200) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 25233924212)) (node (node (lf 10403111059) (lf 1117021359509012586) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 8634040102376557953088) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034719) (lf 6272559594774731063308) (lf 53332690034719) (lf 53332690034719)) (lf 3277079)) (node (node (lf 15944730714125) (lf 8855355975473992138780) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 8634085144969901506636) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 132506789404901) (lf 882787995034877974) (lf 132506789404901) (lf 132506789404901)) (lf 3457357)) (node (node (lf 1368227) (lf 16107044904) (lf 1368227) (lf 1368227)) (node (lf 129206509461699) (lf 126458870415456) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 882802288686039088) (lf 132507192090831) (lf 132507192090831)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 8855301941074556616748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 74775045652488) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419314353) (lf 999906875724578884) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 918828891648401540) (lf 1026932874287022156) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452263) (lf 918834385582129206) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068439) (lf 6494001586253917896712) (lf 135804653068439) (lf 135804653068439)) (lf 17248952545)) (node (node (lf 1745045) (lf 7822194192156302082076) (lf 1745045) (lf 1745045)) (node (lf 12752076954) (lf 136352327729216) (lf 12752076954) (lf 12752076954)) (node (lf 1153045214564941984) (lf 1044931879968833548) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227943)) (node (node (lf 990879889489035404) (lf 8634103132980131954716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 1053958868151517268) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288167125515646877738) (lf 1044926383752790048) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 125353386082344) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8855355984270085161004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 127555160989744) (lf 16040714443) (lf 16040714443)) (lf 811059)) (node (node (lf 1695919) (lf 1008923973335646294) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 8486511180285328752694) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 2040009) (lf 855785093397463048) (lf 2040009) (lf 2040009)) (lf 3514795)) (node (node (lf 10805764245) (lf 8412535038512355262492) (lf 10805764245) (lf 10805764245)) (node (lf 35738356162593) (lf 123158724870216) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426180) (lf 1044926382947483668) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178801)) (node (node (lf 10671579287) (lf 1026926274868150312) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 136353669906516) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194637) (lf 828755801064947750) (lf 7584194637) (lf 7584194637)) (lf 3457383))) (node (node (node (lf 188423) (lf 1080958477629521964) (lf 188423) (lf 188423)) (node (lf 11068316686594672508940) (lf 1053936877918961708) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1728595) (lf 6124985639985762959368) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 10805715081) (lf 1117015861950873696) (lf 10805715081) (lf 10805715081)) (node (lf 3691405331) (lf 8633995066380284166208) (lf 3691405331) (lf 3691405331)) (node (lf 6241820749) (lf 909801896486158344) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 1153027620231053472) (lf 9150539935839179931724) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407277777123) (lf 6494001593950499291158) (lf 131407277777123) (lf 131407277777123)) (lf 3227973)) (node (node (lf 10805813393) (lf 136347495645224) (lf 10805813393) (lf 10805813393)) (node (lf 15638012041) (lf 15033172058) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 828759099868315690) (lf 1957999) (lf 1957999)) (lf 3359091))) (node (node (node (lf 614411) (lf 1008911878707740736) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 9150666019036560490540) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509764628) (lf 1044917586049024008) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1007723)) (node (node (lf 1220629) (lf 1117024658043895920) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 1026926274868363328) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393488019486) (lf 7231790286609372577804) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195163)) (node (node (lf 33537319477261) (lf 8265096193911231774748) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042021443) (lf 8855464088253328293964) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404873) (lf 720660607472500762) (lf 132506789404873) (lf 132506789404873)) (lf 3244369)) (node (node (lf 15235080355) (lf 7822239236948668891180) (lf 15235080355) (lf 15235080355)) (node (lf 128656552321218) (lf 126459138850916) (lf 128656552321218) (lf 128656552321218)) (node (lf 131407411994831) (lf 1044946176036126768) (lf 131407411994831) (lf 131407411994831)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 1026906486007955484) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 7822320301741961707564) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097415308) (lf 666609718919331852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837104) (lf 1071967769371164742) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385055) (lf 13690830855) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 954863182601158710) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761493) (lf 747672309632122888) (lf 1761493) (lf 1761493)) (lf 3162371)) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9150503904843137646664) (lf 4094009373) (lf 4094009373)) (node (lf 7181492323) (lf 999900281742016524) (lf 7181492323) (lf 7181492323)) (lf 3424553)) (node (node (lf 4228128799) (lf 128653330300956) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 8412724220483030745172) (lf 117111478853765) (lf 117111478853765)) (node (lf 129207851638955) (lf 1044931881311010848) (lf 129207851638955) (lf 129207851638955)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 1105960) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 8486457131592242069548) (lf 11611234467) (lf 11611234467)) (node (lf 6510207049) (lf 5903588682303826657288) (lf 6510207049) (lf 6510207049)) (lf 2023635)) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 126456051843126) (lf 132504104607919) (lf 132504104607919)) (node (lf 104576584825608357357961242) (lf 999900281473581064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913)) (node (node (lf 1319063) (lf 7527136358968959959068) (lf 1319063) (lf 1319063)) (node (lf 11806208975238779502624) (lf 126457259802696) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 128108474425541) (lf 882786895523250196) (lf 128108474425541) (lf 128108474425541)) (lf 3522871)) (node (node (lf 14966579351) (lf 1117002666804314152) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 8634085150467459645526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 855785095410728998) (lf 7315497005) (lf 7315497005)) (lf 3457387))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (node (lf 11068532865973856059404) (lf 8486511174787770613804) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839151123) (lf 7231790284410349322248) (lf 5839151123) (lf 5839151123)) (lf 16577781975)) (node (node (lf 1204243) (lf 1080989263955099748) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 8265096213702441074752) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 8191264170624869285896) (lf 15101305037) (lf 15101305037)) (lf 3178773)) (node (node (lf 87421711769747) (lf 109961632350236) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 117661435084876) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 7231916392896497319958) (lf 131407143526567) (lf 131407143526567)) (lf 3260743)) (node (node (lf 123708011454621) (lf 1053967664244621352) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979639883) (lf 1080992560946430042) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897071) (lf 1071950177185087530) (lf 62129856897071) (lf 62129856897071)) (lf 3375481))) (node (node (node (lf 81000833945388945089052676) (lf 918844284206678088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 7822284278442500816950) (lf 7449468971) (lf 7449468971)) (node (lf 990909030104334484) (lf 7231817306008113594376) (lf 990909030104334484) (lf 990909030104334484)) (lf 1007677)) (node (node (lf 10182981046450943836164) (lf 16644104312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974287310998) (lf 8486511185782886891584) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 123160269340830) (lf 1044916486805815308) (lf 123160269340830) (lf 123160269340830)) (lf 3375389)) (node (node (lf 85837127663780156267462668) (lf 8855392004271011168284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734143692805) (lf 8855491109851092566092) (lf 46734143692805) (lf 46734143692805)) (node (lf 136904835899593) (lf 792718201510559770) (lf 136904835899593) (lf 136904835899593)) (lf 3391829)) (node (node (lf 1417349) (lf 8412535047308448284716) (lf 1417349) (lf 1417349)) (node (lf 5167996941) (lf 9150666049822886068324) (lf 5167996941) (lf 5167996941)) (node (lf 8855513644349823500462) (lf 127556503666756) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 112159246352395) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 7822284272944942678060) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793849541) (lf 131956831289446) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210993) (lf 130854232637510) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 828750301493461000) (lf 65426780905495) (lf 65426780905495)) (lf 2105581)) (node (node (lf 10537312403) (lf 1008892084880736284) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 125357211287616) (lf 12953526455) (lf 12953526455)) (node (lf 6510338081) (lf 828750301761896460) (lf 6510338081) (lf 6510338081)) (lf 3211553)) (node (node (lf 121506572230805) (lf 1008892084881145884) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 136353133035596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425608) (lf 909811792090808346) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359063))) (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 909391) (lf 127552745070604) (lf 909391) (lf 909391)) (lf 1007735)) (node (node (lf 1433745) (lf 1026937272333533268) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 116560447045686) (lf 62126769446957) (lf 62126769446957)) (node (lf 2040023) (lf 765686708141637640) (lf 2040023) (lf 2040023)) (lf 3260675)) (node (node (lf 10256777044239291965446) (lf 94568469331996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575607) (lf 9150539933640156676168) (lf 12953575607) (lf 12953575607)) (node (lf 15369789603) (lf 6493929535256949604372) (lf 15369789603) (lf 15369789603)) (lf 3244331)) (node (node (lf 4228112407) (lf 1008900880973791272) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 125358553464916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071985919098699946) (lf 855771894828744736) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3375461))) (node (node (node (lf 1155205) (lf 918828887084204039) (lf 1155205) (lf 1155205)) (node (lf 1053937981860438178) (lf 8265105209906579554348) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7584096329) (lf 630578719320277000) (lf 7584096329) (lf 7584096329)) (lf 958549)) (node (node (lf 139273) (lf 737287) (lf 139273) (lf 139273)) (node (lf 864788446912544912) (lf 7822320312737077985344) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 8191210127429340741640) (lf 6510321755) (lf 6510321755)) (lf 3195149)) (node (node (lf 1220745) (lf 8412580074508629049372) (lf 1220745) (lf 1220745)) (node (lf 141300197744825) (lf 131954818023496) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 828747003898052630) (lf 15638241477) (lf 15638241477)) (lf 3408193)) (node (node (lf 53330676293649) (lf 1026937269984591912) (lf 53330676293649) (lf 53330676293649)) (node (lf 4899528773) (lf 9150639020528540401750) (lf 4899528773) (lf 4899528773)) (node (lf 15906726061) (lf 127555698212902) (lf 15906726061) (lf 15906726061)) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 1035927978913873974) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218155) (lf 8855464070661142249516) (lf 15906218155) (lf 15906218155)) (node (lf 14430134419) (lf 8781316786604770230280) (lf 14430134419) (lf 14430134419)) (lf 206716307161204)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 116561118134336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008927826794610844) (lf 5682263784414951669772) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162391)) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1117004865827717196) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 999900282413105174) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3244363)) (node (node (lf 2886000675) (lf 1117021358502264872) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 8634103170363527299168) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503521126143398363182) (lf 999900284157935664) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 131950455947275) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 8412580083304722071596) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 136355146301546) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363561) (lf 130857454469230) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112711552966797) (lf 954875280248963148) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 109963377180726) (lf 12819226795) (lf 12819226795)) (node (lf 14967038163) (lf 8191075019440519381000) (lf 14967038163) (lf 14967038163)) (lf 17249018097)) (node (node (lf 14295474325) (lf 7084324429206577840156) (lf 14295474325) (lf 14295474325)) (node (lf 12819194011) (lf 128655746220096) (lf 12819194011) (lf 12819194011)) (node (lf 15101321377) (lf 765688907164893196) (lf 15101321377) (lf 15101321377)) (lf 3391779)) (node (node (lf 990879889489084564) (lf 8412724189696705167388) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 9150548947436481200212) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 828753601639006240) (lf 61030076604459) (lf 61030076604459)) (lf 3391835))) (node (node (node (lf 873787397950718084) (lf 116557292929064) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 162730942472200) (lf 8412634126500250615852) (lf 162730942472200) (lf 162730942472200)) (node (lf 7449731143) (lf 127554489901094) (lf 7449731143) (lf 7449731143)) (lf 1007715)) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 62125695639569) (lf 1026920777310224438) (lf 62125695639569) (lf 62125695639569)) (node (lf 2040021) (lf 792708305905909768) (lf 2040021) (lf 2040021)) (lf 3350935)) (node (node (lf 14429905047) (lf 7896026204447548293148) (lf 14429905047) (lf 14429905047)) (node (lf 12819292319) (lf 1117002666804461640) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 6494001592850987663380) (lf 15772442819) (lf 15772442819)) (lf 3440941)) (node (node (lf 10805829783) (lf 12214255656) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 9150639019429028773972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742797) (lf 999887084515278880) (lf 7315742797) (lf 7315742797)) (lf 3506533))) (node (node (node (lf 1613957) (lf 94564040146955) (lf 1613957) (lf 1613957)) (node (lf 59926672416811) (lf 9150548925446248644652) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716463577138528272) (lf 5534689829625983565832) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 8121147447)) (node (node (lf 9731940489) (lf 1026943867054456843) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880016) (lf 109964048269376) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6510321749) (lf 8191237149027105013768) (lf 6510321749) (lf 6510321749)) (lf 3326221)) (node (node (lf 1515681) (lf 9150449837458353291292) (lf 1515681) (lf 1515681)) (node (lf 869299194036617376) (lf 8412670172889455689804) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808136231) (lf 828750302432985110) (lf 61029808136231) (lf 61029808136231)) (lf 3547567)) (node (node (lf 10805829789) (lf 123151745499176) (lf 10805829789) (lf 10805829789)) (node (lf 15638012101) (lf 1026943867054456922) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 909818389160575014) (lf 15906676941) (lf 15906676941)) (lf 3408241))) (node (node (node (lf 106507) (lf 900825487650652224) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8855491092258906521644) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 7231799291609604079624) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712130793)) (node (node (lf 14161207443) (lf 15704342535) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9150548936441364922432) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690001999) (lf 6493920523659648335884) (lf 53332690001999) (lf 53332690001999)) (lf 3293463)) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 1044942875756363798) (lf 136904835916005) (lf 136904835916005)) (lf 3490125)) (node (node (lf 1400995) (lf 16643981352) (lf 1400995) (lf 1400995)) (node (lf 113263389532354) (lf 128657893703776) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507192090799) (lf 1044942877501194288) (lf 132507192090799) (lf 132507192090799)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 963856091224653852) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 9150449846254446313516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 909801899371872264) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153054011731837160) (lf 127556502732868) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828892453707908) (lf 1035940073541779532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040583343) (lf 8265060179407863906358) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 828753600028393480) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248952513)) (node (node (lf 10537312389) (lf 7895981168451274506268) (lf 10537312389) (lf 10537312389)) (node (lf 1392794) (lf 918844281186779208) (lf 1392794) (lf 1392794)) (node (lf 1859683) (lf 882806691430170636) (lf 1859683) (lf 1859683)) (lf 3260711)) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1080980466318393428) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176132714901618730) (lf 765699902281170976) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 131950455947304) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 9150503889449974857772) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040845519) (lf 1071953476190060592) (lf 16040845519) (lf 16040845519)) (lf 679987)) (node (node (lf 927837191354318982) (lf 1026938371845161046) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91882494649641645491159056) (lf 8634085132875273601078) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1117015867253227720) (lf 882806691161735176) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3547567)) (node (node (lf 10134659209) (lf 8486322014807327686684) (lf 10134659209) (lf 10134659209)) (node (lf 35738221944865) (lf 8634103157169387765832) (lf 35738221944865) (lf 35738221944865)) (node (lf 1603345246266892386) (lf 792714902975676436) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3309873)) (node (node (lf 12819095707) (lf 1116998268757737512) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1026938369496268886) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194605) (lf 828759099599880230) (lf 7584194605) (lf 7584194605)) (lf 3359083))) (node (node (node (lf 319495) (lf 1080958476085461003) (lf 319495) (lf 319495)) (node (lf 11068532865974057410602) (lf 1080958476085837868) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5839167571) (lf 6493920521460625080328) (lf 5839167571) (lf 5839167571)) (lf 16712130791)) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 1515669) (lf 8855355995265201438784) (lf 1515669) (lf 1515669)) (node (lf 6241820701) (lf 999873890375745544) (lf 6241820701) (lf 6241820701)) (lf 3260687)) (node (node (lf 10404098780955983101962) (lf 900805693421453340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1153027619828400288) (lf 116561923440716) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608643239) (lf 828753600967917590) (lf 128108608643239) (lf 128108608643239)) (lf 3162439)) (node (node (lf 12953329821) (lf 737320) (lf 12953329821) (lf 12953329821)) (node (lf 127556839309448) (lf 1053967664244621402) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129856929895) (lf 1044931881982099498) (lf 62129856929895) (lf 62129856929895)) (lf 3391859))) (node (node (node (lf 1155085) (lf 1116998269764829248) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 14295916741) (lf 5903651732698609958920) (lf 14295916741) (lf 14295916741)) (lf 1007707)) (node (node (lf 46731190509587) (lf 16107233392) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322647) (lf 1053947873035239488) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913148743045081579550) (lf 666609715362562060) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244315)) (node (node (lf 51129505521677) (lf 8412670146501176623132) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 8191075029336124031002) (lf 136904835915977) (lf 136904835915977)) (lf 3293521)) (node (node (lf 15235113123) (lf 7896026213243641315372) (lf 15235113123) (lf 15235113123)) (node (lf 128656686538946) (lf 8855491123045232099428) (lf 128656686538946) (lf 128656686538946)) (node (lf 131407411994799) (lf 104465953243198) (lf 131407411994799) (lf 131407411994799)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 1026906483658555403) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 8265042159511796252716) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 720652914447876108) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804336) (lf 127558247759942) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 647215) (lf 13691314252) (lf 647215) (lf 647215)) (node (lf 62125695688745) (lf 8265096208204882935862) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101255881) (lf 7453232278088559411208) (lf 15101255881) (lf 15101255881)) (lf 3187075)) (node (node (lf 47832446984211) (lf 8486276978811053899804) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 127555697999884) (lf 6913024035) (lf 6913024035)) (lf 3457321)) (node (node (lf 6375612447) (lf 131951865233436) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 8634085149367948017748) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071986469458690250) (lf 882806692772347936) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 327691) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 8634031084182186917932) (lf 129204227498147) (lf 129204227498147)) (node (lf 7584096335) (lf 6124949611188743929864) (lf 7584096335) (lf 7584096335)) (lf 1859795)) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 8855491097756464660534) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357895706) (lf 127555697967112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260681)) (node (node (lf 1237129) (lf 7822284264148849655836) (lf 1237129) (lf 1237129)) (node (lf 1441187619047604256) (lf 8855491107652069310536) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15638241507) (lf 909808493555925012) (lf 15638241507) (lf 15638241507)) (lf 3162431)) (node (node (lf 14966841503) (lf 13422362664) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 123159664394326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016382146554406048989228) (lf 882806693175001126) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506539))) (node (node (node (lf 1368199) (lf 11543085067) (lf 1368199) (lf 1368199)) (node (lf 11068532865974057410572) (lf 8634085127377715462188) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14430150867) (lf 666607516339306504) (lf 14430150867) (lf 14430150867)) (lf 16577781943)) (node (node (lf 1543675923) (lf 15301640199) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8412670166292385923136) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 1044946173351772168) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 10671595675) (lf 7822338307344378200092) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 1008918473160212556) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 792716002487304214) (lf 135805726941351) (lf 135805726941351)) (lf 3293511)) (node (node (lf 12953329809) (lf 1080989262411497512) (lf 12953329809) (lf 12953329809)) (node (lf 58829979607107) (lf 1117021358502264922) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833839) (lf 1044946175633473578) (lf 61030076833839) (lf 61030076833839)) (lf 3408249))) (node (node (node (lf 81000834017446539126980612) (lf 954873081225707592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 7896071254737473241142) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 693629114103578632) (lf 1761367) (lf 1761367)) (lf 893021)) (node (node (lf 1243039678052057092) (lf 16643981323) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107986675685179542) (lf 8634085138372831739968) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123160269275294) (lf 8781316788803793485836) (lf 123160269275294) (lf 123160269275294)) (lf 3391773)) (node (node (lf 88521223397525) (lf 9150539909450900865052) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 9150639015030982262860) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803273) (lf 101165405093914) (lf 136905372803273) (lf 136905372803273)) (lf 3424597)) (node (node (lf 1876141) (lf 8855256905078282829868) (lf 1876141) (lf 1876141)) (node (lf 5167947789) (lf 131956697071716) (lf 5167947789) (lf 5167947789)) (node (lf 1080995317913600174) (lf 1071964475802632260) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9060024331))))) (node (node (node (node (node (lf 286725) (lf 116557292929035) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 7896071249239915102252) (lf 56627600613411) (lf 56627600613411)) (node (lf 130305886871749) (lf 136354877866086) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194609) (lf 127556906319946) (lf 7584194609) (lf 7584194609))) (node (node (lf 95118293049477) (lf 1080973870792310856) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 7822320307239519846454) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 7231844327605877866504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2105565)) (node (node (lf 117108525670547) (lf 1053928081825529884) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581241) (lf 8634112159970596012096) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348640) (lf 720652910891106316) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3244321)) (node (node (lf 121506572230797) (lf 1026906483659063324) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342723) (lf 8412679184486756958292) (lf 112713432342723) (lf 112713432342723)) (node (lf 1117024664621465800) (lf 999883785980395546) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408215))) (node (node (node (lf 1335443) (lf 94567060045864) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 7822338316140471222316) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 792724802137096230) (lf 5302214727) (lf 5302214727)) (lf 974947)) (node (node (lf 1695889) (lf 1026937269984591883) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 8634040096878999814198) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101239497) (lf 8191120055436793167880) (lf 15101239497) (lf 15101239497)) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 7084369465202851627036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575599) (lf 116561655005256) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 675621312663830548) (lf 15772475619) (lf 15772475619)) (lf 3309867)) (node (node (lf 6375596055) (lf 1026915279751708712) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 8634112170965712289876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 882793492593016864) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 963864884028997639) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8412679162496524402732) (lf 1417261) (lf 1417261)) (node (lf 6510157841) (lf 7453115184498247565320) (lf 6510157841) (lf 6510157841)) (lf 2023543)) (node (node (lf 3288604689) (lf 1106010) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880044) (lf 900825484630753344) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6241869909) (lf 1044939576281907208) (lf 6241869909) (lf 6241869909)) (lf 3244301)) (node (node (lf 1515669) (lf 8486367050803601473564) (lf 1515669) (lf 1515669)) (node (lf 106115691323553) (lf 136352864600136) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676933) (lf 693636810684973078) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 10625612834976808796176) (lf 1053958868151468072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 128657222615126) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 1071957877524906022) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 1080963975187660854) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879686285) (lf 9150611975841031946284) (lf 11879686285) (lf 11879686285)) (node (lf 963886882651390098) (lf 5903633718300100444168) (lf 963886882651390098) (lf 963886882651390098)) (lf 206716307161204)) (node (node (lf 10403094675) (lf 15435874315) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 8265105220901695832128) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 18143888236565) (lf 8486421093999130017820) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 13690945612) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 127555698081814) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342667)) (node (node (lf 6644097059) (lf 15704342568) (lf 6644097059) (lf 6644097059)) (node (lf 129206509478091) (lf 125359358771296) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503516619794991923246) (lf 127555698294832) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 136348502523915) (lf 548875) (lf 548875)) (node (lf 30239724199971) (lf 8486367059599694495788) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886822541) (lf 136355548954736) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074417) (lf 882809985267433534) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 774704907479523460) (lf 963882479503720524) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452267) (lf 7822338321638029361206) (lf 16040452267) (lf 16040452267)) (node (lf 16577716439) (lf 1044923083607244808) (lf 16577716439) (lf 16577716439)) (lf 17249018081)) (node (node (lf 1220741) (lf 7379472334386467536924) (lf 1220741) (lf 1220741)) (node (lf 1556650) (lf 9150666030031676768320) (lf 1556650) (lf 1556650)) (node (lf 15101304993) (lf 7453250294686092181516) (lf 15101304993) (lf 15101304993)) (lf 3162407)) (node (node (lf 990879889489084556) (lf 8634085118581622439964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 1008922871206723668) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133265261609002) (lf 747685503771656224) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3440987))) (node (node (node (lf 1089541) (lf 117656804573224) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8486421102795223040044) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 101166881873968) (lf 7449862223) (lf 7449862223)) (lf 1007699)) (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 12214550582) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843401) (lf 7453277314084833198088) (lf 1843401) (lf 1843401)) (lf 3449251)) (node (node (lf 118209782145171) (lf 819740900128636956) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 13422510152) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442787) (lf 828753600833699860) (lf 15772442787) (lf 15772442787)) (lf 3457325)) (node (node (lf 12819112095) (lf 954868679756480552) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 128657088397396) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315742765) (lf 127554086813728) (lf 7315742765) (lf 7315742765)) (lf 3539301))) (node (node (node (lf 1105927) (lf 1035922481355735084) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 117659287601196) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396716473472877428752) (lf 5682263782215928414216) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 7986798679)) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564863632) (lf 918839883140268096) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510321741) (lf 1044942874816839688) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 1515657) (lf 105563585773596) (lf 1515657) (lf 1515657)) (node (lf 1153027620231119024) (lf 8634031101774372962380) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13208400242012121219110) (lf 720658408449245206) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178821)) (node (node (lf 123705863954589) (lf 125351037190184) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495625) (lf 1053965465221333082) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 999890383050162214) (lf 15906676909) (lf 15906676909)) (lf 3457393))) (node (node (node (lf 221195) (lf 900825483422728203) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 9150638997438796218412) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 675614715594063880) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712016057)) (node (node (lf 14161240211) (lf 15704580202) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690001951) (lf 828743704692031500) (lf 53332690001951) (lf 53332690001951)) (lf 3326231)) (node (node (lf 33537319477269) (lf 112160655638556) (lf 33537319477269) (lf 33537319477269)) (node (lf 42336097181763) (lf 123158993305676) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608659657) (lf 999881586957139990) (lf 128108608659657) (lf 128108608659657)) (lf 3178833)) (node (node (lf 1859747) (lf 7084369473998944649260) (lf 1859747) (lf 1859747)) (node (lf 1053955576194228418) (lf 131956428636256) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 132507192058063) (lf 999895880608301104) (lf 132507192058063) (lf 132507192058063)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967400476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 105564659515436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 909801899774525448) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9445818464107210014896) (lf 1071964470836248644) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 253969) (lf 1080976069815566412) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 8412634131997808754742) (lf 1450033) (lf 1450033)) (node (lf 15101255893) (lf 7010510420318724866056) (lf 15101255893) (lf 15101255893)) (lf 17248821441)) (node (node (lf 117108525670533) (lf 774704903854850076) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 8412634141893413404744) (lf 4362575917) (lf 4362575917)) (node (lf 6913040483) (lf 101164465569804) (lf 6913040483) (lf 6913040483)) (lf 3309863)) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 1117009263874228308) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407411962027) (lf 792721500045443104) (lf 131407411962027) (lf 131407411962027)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 136348502523944) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 130856783569098) (lf 5460866824533992112136) (lf 130856783569098) (lf 130856783569098)) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 1035945571099918422) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 123157516910646) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 101164197134344) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 1237141) (lf 100066027552796) (lf 1237141) (lf 1237141)) (node (lf 1441187619047702576) (lf 9150611991234194735176) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1603345245797105732) (lf 101165002440724) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3359031)) (node (node (lf 14966579355) (lf 12885426216) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 1117010363385856086) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693645) (lf 792724798580326438) (lf 7315693645) (lf 7315693645)) (lf 3391851))) (node (node (node (lf 581639) (lf 1116987274648551468) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 1116987273641672748) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 828743704423596040) (lf 6107603027) (lf 6107603027)) (lf 16712130775)) (node (node (lf 11879587985) (lf 15033171979) (lf 11879587985) (lf 11879587985)) (node (lf 1507476) (lf 112163071557696) (lf 1507476) (lf 1507476)) (node (lf 6241755165) (lf 127552476200968) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 8633977032190565351452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 8412679180088710447180) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 747680006213517334) (lf 135805726957799) (lf 135805726957799)) (lf 3211591)) (node (node (lf 15100813469) (lf 1053965465221333032) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 15301640282) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 101166478835754) (lf 62129856929871) (lf 62129856929871)) (lf 3473779))) (node (node (node (lf 42334217805837) (lf 12886007872) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 14832804037) (lf 6125012661583527231496) (lf 14832804037) (lf 14832804037)) (lf 1007725)) (node (node (lf 46731190509573) (lf 16107044875) (lf 46731190509573) (lf 46731190509573)) (node (lf 855785096552431766) (lf 1116998268757950528) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123160269340878) (lf 7453151215494289850380) (lf 123160269340878) (lf 123160269340878)) (lf 3277083)) (node (node (lf 85837127663781805736280084) (lf 8486457122796149047324) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55530505183301) (lf 125358016593996) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803301) (lf 828753601236353050) (lf 136905372803301) (lf 136905372803301)) (lf 3342673)) (node (node (lf 1417379) (lf 819749696221659180) (lf 1417379) (lf 1417379)) (node (lf 1679437) (lf 9150639028225121796196) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796814) (lf 107764488126532) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 1116978478555529244) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 8633977040986658373676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 647243) (lf 792710508083281932) (lf 647243) (lf 647243)) (lf 1153054011597586608)) (node (node (lf 81605370723245044590002182) (lf 13690830859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 8412670160794827784246) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950551) (lf 8191102041038283653128) (lf 16711950551) (lf 16711950551)) (lf 3195139)) (node (node (lf 47832447049751) (lf 8633850931400998748188) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356211759) (lf 8412670170690432434248) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 882782497476739084) (lf 15504023779) (lf 15504023779)) (lf 3522857)) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 123159530176596) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071986469458690218) (lf 101165807747104) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3440993))) (node (node (node (lf 1122437) (lf 819749693805658119) (lf 1122437) (lf 1122437)) (node (lf 15772000427) (lf 8855392013067104190508) (lf 15772000427) (lf 15772000427)) (node (lf 6510190665) (lf 6493884492663606050824) (lf 6510190665) (lf 6510190665)) (lf 16510632146)) (node (node (lf 139277) (lf 14362001419) (lf 139277) (lf 139277)) (node (lf 132504104607917) (lf 128655075131446) (lf 132504104607917) (lf 132504104607917)) (node (lf 104576584816600607743361050) (lf 1071957875511640072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449)) (node (node (lf 1515671) (lf 7896071240443822080028) (lf 1515671) (lf 1515671)) (node (lf 1441187618913386528) (lf 9150639012831959007304) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15369789637) (lf 999880487445512212) (lf 15369789637) (lf 15369789637)) (lf 3244351)) (node (node (lf 1318945) (lf 1053954470104891432) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 125358687682646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177963) (lf 101166210400294) (lf 16175177963) (lf 16175177963)) (lf 3178861))) (node (node (node (lf 40134926016521) (lf 900819990092513334) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686315) (lf 8855446056262632734764) (lf 11879686315) (lf 11879686315)) (node (lf 14295916739) (lf 7453151213295266594824) (lf 14295916739) (lf 14295916739)) (lf 16577650871)) (node (node (lf 1812111379) (lf 15301927012) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 8486457142587358347328) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 1044957168468213768) (lf 14832804045) (lf 14832804045)) (lf 3227925)) (node (node (lf 10537361555) (lf 7896125283639350624284) (lf 10537361555) (lf 10537361555)) (node (lf 6644359235) (lf 1026932871938129996) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365787996386) (lf 1044931880639922198) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3342663)) (node (node (lf 15101075617) (lf 15301640232) (lf 15101075617) (lf 15101075617)) (node (lf 99739700883462732043010058) (lf 15704342618) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666995246) (lf 882806693846089776) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3424633))) (node (node (node (lf 81000834017453136398098442) (lf 963880280480464968) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 8265006136212335362102) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 8191047997842755108872) (lf 47834326425623) (lf 47834326425623)) (lf 892989)) (node (node (lf 10537312403) (lf 774704900767809564) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926440472734) (lf 828744804203675660) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490077)) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 128656551526476) (lf 55531042021381) (lf 55531042021381)) (node (lf 9150666052579048063176) (lf 999900282681540634) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473749)) (node (node (lf 1876101) (lf 100067101294636) (lf 1876101) (lf 1876101)) (node (lf 7315496973) (lf 136354743648356) (lf 7315496973) (lf 7315496973)) (node (lf 1080995317645164718) (lf 111063023042630) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 100064618266635))))) (node (node (node (node (node (lf 548869) (lf 117656804573195) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 864785692495446060) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 9150666053121420951658) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171696) (lf 127558248497246) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 112710479093893) (lf 1117002667811340360) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 7896107283534492270646) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 720650711867850760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1941725)) (node (node (lf 14295408787) (lf 10469310492) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 828753600296828940) (lf 15101321437) (lf 15101321437)) (lf 3277089)) (node (node (lf 88521223348365) (lf 1053928081825939484) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 8634040113371674230868) (lf 117111478853827) (lf 117111478853827)) (node (lf 1117024664621449416) (lf 127553684160538) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490135))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 1597587) (lf 1597587)) (node (lf 162730942472230) (lf 7896125292435443646508) (lf 162730942472230) (lf 162730942472230)) (node (lf 6375989323) (lf 101166210785318) (lf 6375989323) (lf 6375989323)) (lf 974931)) (node (node (lf 1302663) (lf 1035944471588290644) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 117659958689846) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843413) (lf 828759097586614280) (lf 1843413) (lf 1843413)) (lf 3318163)) (node (node (lf 14429642899) (lf 7527091322972686172188) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 8634040106774604464200) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 693635711173345300) (lf 15504007363) (lf 15504007363)) (lf 3326251)) (node (node (lf 6375858207) (lf 1116987273641295912) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 126458065109076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584194667) (lf 1044942876427452448) (lf 7584194667) (lf 7584194667)) (lf 3424613))) (node (node (node (lf 1220741) (lf 963864887317676076) (lf 1220741) (lf 1220741)) (node (lf 33538393350187) (lf 8634040091381441675308) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583899665) (lf 1044912088490803208) (lf 7583899665) (lf 7583899665)) (lf 8121147495)) (node (node (lf 270353) (lf 737291) (lf 270353) (lf 270353)) (node (lf 1080961229026328720) (lf 8633977051981774651456) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6241869901) (lf 882780298453483528) (lf 6241869901) (lf 6241869901)) (lf 3260685)) (node (node (lf 12416458889) (lf 8633941003393546321948) (lf 12416458889) (lf 12416458889)) (node (lf 106115288670369) (lf 954875277229064268) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040516) (lf 6125039690877872898070) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506497)) (node (node (lf 10625756950164884652048) (lf 14227767336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528713) (lf 131955757547606) (lf 4899528713) (lf 4899528713)) (node (lf 16175177933) (lf 1044939578295173158) (lf 16175177933) (lf 16175177933)) (lf 3309935))) (node (node (node (lf 13490069641) (lf 12214255623) (lf 13490069641) (lf 13490069641)) (node (lf 15906250925) (lf 125355869110316) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 6493929528659879837704) (lf 1744981) (lf 1744981)) (lf 206716307161204)) (node (node (lf 14161191059) (lf 1080992562489983082) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8412679173491640680512) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 18143888236557) (lf 8633995046589074866204) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 8412724216084984234060) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1071957876451164182) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375437)) (node (node (lf 10699552943005631823907) (lf 1117024657037197352) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 129206375243971) (lf 8634112177562782056544) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 1044939578966261808) (lf 132507192090855) (lf 132507192090855)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 900805696441352220) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 8633941012189639344172) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062970472097464516) (lf 74774642999304) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057856689) (lf 909834881834991684) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 918820095555379332) (lf 112159246467148) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226791) (lf 7896125297933001785398) (lf 12819226791) (lf 12819226791)) (node (lf 14967038103) (lf 6272640657369000624136) (lf 14967038103) (lf 14967038103)) (lf 17249018049)) (node (node (lf 14295408773) (lf 7527046286976412385308) (lf 14295408773) (lf 14295408773)) (node (lf 1556634) (lf 131954281152576) (lf 1556634) (lf 1556634)) (node (lf 17248821409) (lf 1044928581433901068) (lf 17248821409) (lf 17248821409)) (lf 3211559)) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 1026937269984641108) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261412394) (lf 8191102054232423186464) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473755))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 8633995055385167888428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 101166881923120) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 1695903) (lf 14227767307) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 8412724203990356328502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2040033) (lf 8191147077034557440008) (lf 2040033) (lf 2040033)) (lf 3482023)) (node (node (lf 7896026205551422750854) (lf 8264961085922410414108) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 747678906701889556) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 14966595743) (lf 1008911876090232872) (lf 14966595743) (lf 14966595743)) (node (lf 47833655337027) (lf 131955623329876) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584194661) (lf 1071944679626948640) (lf 7584194661) (lf 7584194661)) (lf 3359079))) (node (node (node (lf 73735) (lf 1053936877918584839) (lf 73735) (lf 73735)) (node (lf 59926672416781) (lf 1026915279752085548) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473472877395984) (lf 5903624711100845686792) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 7986798647)) (node (node (lf 11879456909) (lf 1080987064931844192) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 8265060184905422045248) (lf 3691405347) (lf 3691405347)) (node (lf 6510321693) (lf 8781532959386884407304) (lf 6510321693) (lf 6510321693)) (lf 3211535)) (node (node (lf 828750302433935496) (lf 7527172387765978988572) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027620231119008) (lf 8855392030659290234956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13208400238163494748198) (lf 8191075027137100775446) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195205)) (node (node (lf 12953329823) (lf 128649974726696) (lf 12953329823) (lf 12953329823)) (node (lf 128106595131529) (lf 1117015860944044122) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 127554489466918) (lf 15906480301) (lf 15906480301)) (lf 3482023))) (node (node (node (lf 352267) (lf 954868683179196480) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 128654404042796) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 8191029983444245594120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153058410315186360)) (node (node (lf 945840594210685075) (lf 15704342539) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 105015642742935) (lf 1008911876090445888) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 7010429357724455305228) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162395)) (node (node (lf 51129505521685) (lf 954848888949997596) (lf 51129505521685) (lf 51129505521685)) (node (lf 46734143692867) (lf 8634103159368411021388) (lf 46734143692867) (lf 46734143692867)) (node (lf 136905372803303) (lf 127553415725078) (lf 136905372803303) (lf 136905372803303)) (lf 3211601)) (node (node (lf 11476983971) (lf 7527091331768779194412) (lf 11476983971) (lf 11476983971)) (node (lf 128656686547147) (lf 136354475212896) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507192058031) (lf 127555160555568) (lf 132507192058031) (lf 132507192058031)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 1008892087498440732) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 7527172396562072010796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 666609718516678668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 999910174259494982) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 385035) (lf 1117004866834595916) (lf 385035) (lf 385035)) (node (lf 26941189365801) (lf 112162400469046) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 7231871349203642138632) (lf 14430150857) (lf 14430150857)) (lf 1157561459784024256)) (node (node (lf 14295474325) (lf 8264916049926136627228) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 8633995070778330677320) (lf 4362575901) (lf 4362575901)) (node (lf 7181475939) (lf 909828289194442764) (lf 7181475939) (lf 7181475939)) (lf 3326247)) (node (node (lf 2214846487) (lf 8855491083462813499420) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 14227816532) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407411765419) (lf 8191147090228696973344) (lf 131407411765419) (lf 131407411765419)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 327687) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 8412670155297269645356) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302231113) (lf 5682227753418909384712) (lf 5302231113) (lf 5302231113)) (lf 2023651)) (node (node (lf 1140957193) (lf 1080981567373705302) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 125356540198966) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825608357357961290) (lf 909828288926007304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529)) (node (node (lf 12416458903) (lf 7379562406379015110684) (lf 12416458903) (lf 12416458903)) (node (lf 1441187619047702560) (lf 125357748158536) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1603345246266892356) (lf 855765297758978068) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3408183)) (node (node (lf 12819095703) (lf 1053952271081603112) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 14362034262) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693613) (lf 1044931881713664038) (lf 7315693613) (lf 7315693613)) (lf 3441003))) (node (node (node (lf 1122439) (lf 11543085063) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 11543461932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107619411) (lf 7010429355525432049672) (lf 6107619411) (lf 6107619411)) (lf 16712130743)) (node (node (lf 792721505079361672) (lf 1035953267681312868) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1499191) (lf 7896161332227578953792) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1071931485487415304) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 10404368998033136959498) (lf 9150485866255372320796) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 1044926383081701398) (lf 131407277777063) (lf 131407277777063)) (lf 3227975)) (node (node (lf 123705863938193) (lf 15033172008) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979623499) (lf 15435874394) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 127555698245674) (lf 62129856929839) (lf 62129856929839)) (lf 3252619))) (node (node (node (lf 80999653353768227677749252) (lf 12885426187) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 7527136373262611120182) (lf 4228243499) (lf 4228243499)) (node (lf 14295802005) (lf 6493947543058389352456) (lf 14295802005) (lf 14295802005)) (lf 1007709)) (node (node (lf 1243008891726479364) (lf 16643981319) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974287311014) (lf 12885639232) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1008928926440472734) (lf 8191020978444014092300) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326235)) (node (node (lf 85837127663781805736280076) (lf 8634031075386093895708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 126457528238156) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388489) (lf 747682205236772890) (lf 132506789388489) (lf 132506789388489)) (lf 3375445)) (node (node (lf 1876131) (lf 8264961094718503436332) (lf 1876131) (lf 1876131)) (node (lf 5167996997) (lf 128658162139236) (lf 5167996997) (lf 5167996997)) (node (lf 1080995317913796782) (lf 909834889216999492) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 8855337969871575646252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647239) (lf 792710508485935116) (lf 647239) (lf 647239)) (lf 958563)) (node (node (lf 1187975) (lf 963886877550231636) (lf 1187975) (lf 1187975)) (node (lf 26941055115281) (lf 8634031089679745056822) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843415) (lf 1044926382142177288) (lf 1843415) (lf 1843415)) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 8855211860285916020764) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 8486457146985404858440) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772459235) (lf 999876089399001100) (lf 15772459235) (lf 15772459235)) (lf 3162411)) (node (node (lf 4228112411) (lf 819749693805658152) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8634103163766457532500) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071986469458493610) (lf 999900283084193824) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 819749693805658123) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 9150539918246993887276) (lf 15772016811) (lf 15772016811)) (node (lf 7583932489) (lf 828739306377019400) (lf 7583932489) (lf 7583932489)) (lf 991349)) (node (node (lf 2214731785) (lf 125353386082394) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 131953610063926) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825607806998102042) (lf 7231979435594699227144) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217)) (node (node (lf 12416458901) (lf 864776896402423836) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389105) (lf 128656283091016) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132933) (lf 127553281507348) (lf 130307766132933) (lf 130307766132933)) (lf 3309887)) (node (node (lf 53330676293663) (lf 1117004865827602472) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768159698950) (lf 126458199326806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726117) (lf 909828290939273254) (lf 15906726117) (lf 15906726117)) (lf 3195245))) (node (node (node (lf 9740061023700435124228) (lf 963870384875814966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 8191020976244990836744) (lf 14295916691) (lf 14295916691)) (lf 1117028512710705334)) (node (node (lf 3422724115) (lf 15301640203) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 8634031095177303195712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 8781650052977196253192) (lf 14832803997) (lf 14832803997)) (lf 3277077)) (node (node (lf 10671579283) (lf 918820091930968092) (lf 10671579283) (lf 10671579283)) (node (lf 13624713411) (lf 1053954470105006156) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 882806692101259286) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162443)) (node (node (lf 8265006124671624773776) (lf 15435874344) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99740291179273090748661770) (lf 16107044954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 101166881488944) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 1008916276754251848) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 8412580088802280210486) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 6125039683181291503624) (lf 52232641372183) (lf 52232641372183)) (lf 761917)) (node (node (lf 1220755) (lf 864776894657396764) (lf 1220755) (lf 1220755)) (node (lf 1515703) (lf 8634103152771341254720) (lf 1515703) (lf 1515703)) (node (lf 122609909481630) (lf 693631313126834188) (lf 122609909481630) (lf 122609909481630)) (lf 3522845)) (node (node (lf 121506840682651) (lf 8634040082585348653084) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926090784102505085681668) (lf 9150666036628746534988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117024664621465828) (lf 127555698114586) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490133)) (node (node (lf 125355869618308) (lf 7379562415175108132908) (lf 125355869618308) (lf 125355869618308)) (node (lf 59928551661581) (lf 8855491124144743727206) (lf 59928551661581) (lf 59928551661581)) (node (lf 1076488969238724782) (lf 122058139484230) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 105562176487435))))))
set_option maxRecDepth 524288 in
private def p29767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1a3cac7c50f291c1e3e287068d531fa4354469d8fd21a723a7c7e90e9d1a063fb86808fd71fd434047d58fda1a023dfc7eb0d011ef63f986808e171fc434046358faa18d22ddc7bd0b751aa63df85ba83cf1c2c0f340158d520052351c6a300291a7e34f80148d3b1a7400a46998d320052756c0531d593d9e0708ec780a23b1a7b0c1951ec13bb602d8eec9dfb19cc77e421d80b60872110c05b0441087e02d821e8447016c111412f80b204ba034c05700d1394601e8e509ecb1c140e24f638b961a227b0c06d01ba05940a94f5f8a5600aa783c6970d113aae01880c11e0e3aaa396c7cf0e593d760608eaa9eb71a547174f598d2a38c27abc5cf081d3d562a183a88e7b1b9c39e4f538b8609a239fc7970e7d3d46342834c8ecb1d043b24f4f870a103a790c6c10ddf1f9c37746cd81b6047a04ec09d1e421b327a6c1e903fd3d2e14685fe9e93015c01e80688da71b4c04e4ec99d9201ea7a3c0d301651b7e3e286de9e8b0f1c7a1c60308951aae21286aa9e8301bc76e4f3f8ea61ad2355c04f00e21aac7914f3d8e961d2419e4f3b88f613fa756c2751d591d863f487609e730a040594f37857e02ca79ac045011d3cce0278f329d97027476581209e67018400383b89e63016c14180b29e5f0f242244e578c02395a795c19f00da3caa78fc04f1e3d3cb63b684488e2b0b6c38a4f2b81c20b6c76e4f29814a0b2a793c02f00f53c8e20e804f06b63c8a792c04f1e470f1c1dd4f218fce1db42254f1f800e018236bc6d701393c7602781209c97140c7254f1b8d721dc278cc2a1054626d278bc6cd01393ac675882129e2b045c23c47d38fde1f4c31a4f138dea0192788c0bf044a09bc38a4ed186620aca75dc503089d1c560278ed10f2e1c54108800f000a3aea768c04f0d7a1bac7684ebf813a3afc0e44f0f848a0b0a761c015013a3b0c34e47258f2e1c92786c2870bfd1d463eb87508ebb1d043ae4f0b867e18341654ec99d920272367c6cf0139392e04e844f1c961b32784c2870c253c1e36d80f69e0b3bbc19e4f03819e0b0a780c3891c853bfe35c86c49dfb130c22b84e709713bee2738be49d47016c751422f80de08ba77cc2271def1c6c3f04e8f862a0a7419e47199d1e1c6277ac7750e821b2a779c7250f2e1b22778c0cf04ca0b0a76dc0cf04ca3b6a777c7dd0e891a9e35387749ddb0a0c10e46658cca3bae34087db0fde1fb238dc7cf0e353ba618282d48d631ac43bf4ea385063a8a773ce7b0a091e2e3f7878a9dcb0aa419a47dd8fbe1f7236ac6d501393b8e07882d48ef31fbc3bc4ee182120b5236dc6db0fd21ada38fc7e70e3d3b7e0f1854b042d1c463eb87108d731f5c35c4eab80a608947554edd80a2027476581249d5700c402f46c38fd21b0a71eceab055d1f4631a86811c7a1f4276dc04301193b4e037805303c63b4c1188ed98e1e1c863f487209daf014c7694ec98d9a1f9c360470d808a0242355c75d0d4f027435586d68d371c3438a869b0d4e1ad43ad8ec88da31b4404e4ec99d92018a76ac09d07761b443abc7d70ead3b4e0f182129da3017c001811e9d9f0a3c02d82e51d453b36765809c8d4b1a9404e46e78fae1b9a765c6e70fae1b42352c6a50da51cce35387329d93001c1dd46e38fce1b8a754c05f0deb027475486b48dd31f1437a46a58d4a1ba408f4ec7833a047a762c7e70e191bc63f486f08ea71f9c3a94ec38fd21b3a760c701038d3afe75487009d7b028416147138dd21f143894ebb823e017c75cc6e30fce1ad275bc0f70e063ad63f486da9d671a9c38a47b58fde1ed2758c715013a1a9c36a4eaf8d8a1a8635086dd01ed3ab60f182109d5702743988ea98fce1b32753c04101193a9602d828f1d4707a410e47cd860219ba39cc05b051e07a410f46af8d5e1f32359c6b30e7107c60f8863c8d631ac43f14ea182560bea74fc08108313a7632386628d5b1f74356874506693a6e32683b509093a66731802a8f3b141432184530f3a1dec2354e978552298a74ac1eb008607fa749c1091d211cd63fc87349d230c2416a4e8f8d5a1d12746c3050f13044416a477b8fbe1dea37cc7890ff21be2745c7771d131fe43c44e8781aa0b0a742c7770f071fe43c14e8385820ae40594e818d021fc435687a70a6539fe14482429cfb13742e5839d081d39ee3ee87df0f3939e6321845308d139de00c8027074d39d60f583129ce70c3c1898e7183d639be14582429cdb1a3434885868e771f9c39d4e6b8f8a1ba2734c0ab0055399e32085371ccb1a043d387df0fe1398e0f6863c9cc310bc1f94e5f886602ca72ec0e708c9396e26c84149cb306bc27b4e57883a11321b1c36106c618f272ac4d90831394e04f80a703bd394602b80d300d1393e2248e4d8ea6392e3f3876c9c9303fc0fa802a89f30a1c2fe44f589f202bc27a4e4788c2118c7214e458d020cd43f687ef0e85390e0fe81f70055390627086889c7f12dc34087891c7b1fe43f54e3b8ce616ac1eb858e9c7318fc33285331c6f1f6c3d2c7ef0f4938d61298e338d021cb43e787f29c63173c717c4d90d1138b631c81b103660be2715c673098e0f5c25e4e2981da0582334c63f0cd1199e31f864b0ccd389e18b8319142138964a48315123d388e22e845f00553886261867309ce115c25b4e1f854616cc1294e1d8416089a331c63f0cc5) (ReplayFast.packedGroup 6 0x1a8c366508f83ba0d4a846c1dd069d422e3bf8468a1131714344508789c21052842c5e70c29420e3258e38a103178c83fc7970da941f634086ff02f141ee31f8664a0f3145c299507787ae12da83ac45508d541ce1eb85908aa3154431e4f7f8f721632359cf7f0b3d0b8632582e10cc61acc3f250719ca20d4a77fc02f00c23bfc3e7506f8d6211aa7efcfdf0e153fe67fc8468a0db18fc33187db20d71e943e0862b0a6541a63f28662a0cf0a240f7821e9d733ae408f50658506417a831c6250c5e12120f9c63d03e60c4a830c06f04da1b5282fc1e9043d417628584fca0b7152c1de505981c23b2a82bc071084e1e8282ac27b034e1b42829c0cf04be0242828c0d5209f06b4059504d81aa06bc059504b8b7a166a824c5af201d411e28b8e38a08b14dc71bce370cc5410e28b85309123012c7bb4879a08621e41bb8890a0870dec1b98880a0830fe41fb8cf0a07f18fc775c667062a3baa81ec3150546391281dc6070d5e1f827d4cfa90771168e2d185c107d51b6e07b86db00c140e601783f900f140de25a83dca06b1d043934153833a03840a95033850a0cb2818c7490f2540be14580b2a05b17042ce502b851e0872814c0db01c2338a765c0511d95409e124902583c608ba811c04b00554086293901f8cb618f280ec2bb0b9e3b3604182688247065c7668122a0370c6c80cc22d06190b360678090858b0b3405182c4a02f0c8c186501589c2022c0c85013886613e2808c7a9201f1454299500d88a611aa805c309069d40263478688a00f135c34450058cae15d4345866ea0070a2c19650018b7a1a227ffc7a70f6d0eb63458688874b0e9400e83ac9ffb01142038ffb86be0e9a7fcc77f0fd51a3634686889fef130c2824fc78b523f1a7fac7790f4a14c431784689fe719ec33f806b00de3f4a7f8c5770a8d3fbe32e84929fdb197417c4feb8f7a1ee42c843618c76151c0258361074d3fa632e812b05f13f9e11e83129fcb147c2cd46fd8dfa1faa7f1c77f0fc6198a7f0c78d1fbf1dec2354fdd8d261a2208ac11508f13f6e291852100553f162678fc49fb311a41b584189e6f0adc79b4fb7898a3eda7ebceef066d3f563ee86669fa70a8c12b4fd1860a0d4a7e7c23d0b393f360a2818a9f9708f41864fc983d6090a7e3c07100de3eea7e2c06d00d63f0e18b8fc1838205da7dfcefd0f1a3ef63ee86629f77145c2c84fb98d2a1a227dbc45509793ed6029875b0eae3acc368800b04253ece06680b28c6b15343d886348e07071438180769cab0fbc1f9835f1ca93cfe1dd8f3f00c53ec6138833106413ebe292859a9f5b136c0c84fab80660f141dd8fa99e7e01827d3c1a305b6047a724c27503c639227d2c0bd006e0fec03d4f718b7e3dc21e8c03d07a201a27d1c1bb09f93d7e2968f5e9f43108420f8e169f3f137c3444f9d8e4208ca7cdc363074d0d261a486889f33115425b4f9789ce071a7cac4210f413e4e02c81b701653e4601783c907f6018477f80789f1f1afc3ba844e9f1b18443444f8b8b8216827c4c51f0a8d3e1e14382c29f0b0a1c30682c68de7171c34446a182a61a843794f83864e02ca7c0c5c71c81397e0dd8e5e9eff17f42fd85250b413df61ab83b89ef717a405940e381c604ba7bcc1c700f21c0e36187029eef0d8c1d54f7589a21a027b9c4331e490bce179863c9cbf0a4c72f4f718a3e16827b7c6dd0d893db62de85a09ed714ec31e4f6987f601e27a2c1210e26085a351ce6b0d453cbe01483a89e4f1e8436b86b50eba3c9a795ce6303fd3c9e03180070771049623f81249d831e847604f25852617f275bceb7038d3c7636a8f178f2e1782788c6b900c53bce1ab83ba9dbf0244270818a9da717043444ed19cca14c2764c54307553aee36c80f69d631c941184e4980ee3bcc1184e278d021d2419b4e2583421e8270fc29306591fe60358ec88fef014c75847f581923d1234dc0550d351fce0868e488fe3030c79747ef88423aea3f6c2711da11fa613d8f2a8fcf015476f46cd832e1b323efc1971e391f5e0cb8f108fab107c79247cf80d63c9a3e4c2751da5018e027806280bf013c02f4061809e0182032c04f00c9164e33885928b1f19c42c745918ce216422c6c6710b1912fe33984be897719cc25d44b78ce612da29ac6410a69054e03681528423014c108407b80d601ea118c06f04610556036815482af01b40ab43bb80aa0eea03bc06b00ed0f7e03883de877301541dc43bf80aa0efa1dec055077908560298214842f014c10b421380a6084a092c05102490486028812082470144091411f80a2047a1eec07107b901e6035807880fb01ac03e446d8c8611b2238c64308e111be321846e88d7190c235423380de08ca1f0c07107c112f633984bc897319cc25c44698c8611a23e3ce271c491f1618a8e1e8a6f190429b45318c8214c2299c6410a651e9e3ef87a68f831fbc3ea41e78fde079a394c7ef0e511bee3f786fa8d3f1f5c34f46dd8fae1b723d0c7e71e2d1a663f386988ebf1f9c3e0474b8fce1d7a3a4c74b0e911cbe3a5872e8e3b1d2c38e46ff8e961bfa3cfc7a10f3d1e463d087908f0f1e843c3477f8f421dfa3b5c7a10ed51bf63d086fc8f731f3c3dc47b18f9e1ec23b4c7cf0ed11ea63e787a88f671fe43d947af8ff21eba3a0c7410f911e663a087988eeb1d043ba47978f2e)) (q (ReplayFast.packedGroup 6 0x377c2a183ab07521ddc2c384751f19220614f80591102322c6b6488198e20a7c0a280ab014e220427e8d3c991b150c13281fe910331c41e081d3088a10f414f8c4d0966119c0a580a7003e00c406d8c8b1b56065c4408d1f191a058c0b281611b09323602d8dcd006202a407c86dd0dbe1c1435d81c51eba0cbc7788dec910305ac4404c8b98e2439263ecc7d1ae205a46824c7d82d6059467f47778b4a171c3bb88f111b2145c85c866898e311ec62683c9053e10f422283c100b6016401180170042051424c8c71075631646b48dc90296036c6d287df0dca39ac36186bb1eba37a463e81fe98e331c41e48e111c2612342458f6a98fb091413287cf1a3931c62a18cdd091a122c29e863c98df1fec3d0412385b609ec0914c4d853e015c86a8cd2986f173c0458418853f110c14f88f291cf15242c2429f8156029c14f84fb19b914fe01180170b8e17141d4429f87860f1c21c84450a7e1a1430586110156029c02d805900ae013427d8cb9193a332c6378cdf195e09f414f8c7d00da067436786f1028a052c62f8f6119150a7e02b805b0156029c27d8c9d19be152c13e805918de013400f8161028a052c0c88c5f191642fc06d819719b201c414f86a5194a0c2c661453f87860f1c02b853f21aa332a470c4df1e2914fe1e0853f1151235e0ce90589153008c00b8ec88a7f0f0429f88849143220c6278c3502ce3132441c883187205a4639488382d6059461b453f8046005c2e3853f0751220603c8f6f01f1195602b806b00e2200c61f8407196d11c67658499100d074e0e986550cda11c444084ab1105221623a868891070f04054809f00b6015c0118017110632d46de90df075615d486e82cb1f61220e1e080570046005c1e383c31d9232ca440c3c10cda015c01180170956128c45888830ade15d44404883905e21c4054809f00ae233c16582a9194e0f1c6ef4881919a0eac1da887fa1be32d243ec057197521ee02b8c60909b132c282480f8026001479f480189fa322a3cec05900ae31c23cdc05719191dde2e385c111cd19562388cdd0156029c25184fc88e312c4444446d837a053a0e9c30709561a3c0e9866f0caa381a1b8c03300c20e043a786b683a712c444483710aea15ac0e980f1094611c423688a1088622a2236c79d088611b2238c3c921c10dc625883710046005c1d580ab014e015c25184710ade221445488d906ee13dc66583c71c2111c625181d301e212c41b8880108e2220446b88b30f36228a238c1d30282128c078868f09620dc4400847110f6221443e888309962174229846b10821df42db901088e3074c0a084a301e21a3c25883711002008c00b83ab004211c4454885d03fd11c6347879d09960ddc238877d0eee1ea43c1885d101e145429885b7108e114c74d480f916a21342db880e90bb0af41a9480f86ee02ac05380570a62418c1e384f71995200643f88a11192233c25183770ade11b645888cd08a63a6c742846c86e3008c00b81d309620eac078805706e221fc45088c909460ddc2d788b108a611b43be87770f521e0c2989063078e32ca1b8c4b1088622220e9c4b103a6008c00b837118b20eac2b5857509462004221879d1151200645888cd076a34d23cec8cf11c222dc3cdc4cb08a63a6c742900c86e3074c02c805710fe21ec251814f099621f40de879c83a7434c018805700b2053c0e981bd0962030c0268023002e438c873856f0ad60eac86f880110fe21ec030880f104e221444084cb0d6e03cc2d7850521b21e6c42e8ff504060dc434e50e7a1a600c48718059094612c4061804d21ca37fc6b183c701b62004030887d11061ad41db8699041e436442e50e58156029c27e50e3894602ac053805b09fa3702869c0ab014e015c25190d2a1c3015c1e18cb498b331641e383c91a71316602b8c5b0786316286fc3c7079237d2432c86521ba20ba70dc023002e14fc1d54cdd80ae386c1e38cdca1bb15e42ba8827088620ca86dc4411051436632b8301218d4326154833c90cb15ac2ba90c921b2110c432820b11c13eae1ab8faaa19315ac2bc90c8a1b3218410588cc8cab02ac053865509f9435e45a885f041620b286ac0ab014e13ea869c4fd197143461128de29987016402b8c6f05b6330a867c4df09c20e9a866c25d0585432e0fd82c2a19321741058882a18f016c02c82faa18b14742b14fb180ae32d41128dde9e671aec3ac83c71e6516662cb85990ab93da60cc8fb09e4309bc3fb469b8d36084a3e4c0bd034205a425a8f691e421f22788c4491e221dc2861c7510ec5430605280a30bfd42fe20390bd86be0faa83fc0d5068a142c0ef47c981ba05a40aa4727811a39040484157896a055a30dc4610c2f0d9c31e42ab84ea085a152c6170d06186a034c0cb00d10a7e038858b03c60a7c3fb82130f921c5c15287410bbd0a7e14f82310e4e1c843a086cf0556177a14fc2a1053e41fc2ef50bb9fae19a23c7c7b90f1d42e63ed87a50a611be637c8176a16f116c85ac65d0c7942ce26d8510a1630bfc16a50af835a40ba856c3771fe9425e28e9096a1571dac3d54ffb8a8e012c7fd50a98b9e022c13450a787120e6c01550a58b6e0c54851c29d04b542860228092a13f082c6e1509d8ca61a3c337509b8c7e133c332509989b21a5476950978ada151a84ac0f108d5424e329866ea123) (ReplayFast.packedGroup 6 0x205c6e7487980b237a46f78d5b102f22a406d846701f1205602d8fb11b791f263c386f302da0f243e486f5088e02fc01883c1102a036c0cb8eb68de71404379481580b2008c00b8d691ade19b486788808f931bd40b683c90f92129c24f84af1022204c40e84530c92198c3ed877908d2131440a480b8cda2202402c30505851bd600f8163014e111c0b683c902c21bd2401c475074d1bd60b28163017e027c02d8059009a005c63e8d771af635146c08d87011e065c2058407081a360c3538071083a35e47ae826f0de91f2637988168f0f111c078805900ae053a240c27d04ea37620b6c057088e32d40b6814b190e1204280805700b231b40cb80db02421b9c38280a7003e031c0e3816302ca058463d448180ae01646368447196a05b40a58c87032e036c09086e70e0a031c37981c702c605ac2408c428de7140c0b4448180ae027c00b808d048a1bcc2408ca28de7015c02c8c6d032e036c09086e50e42016c64c827520490b760b582dc8903027c00b843784c2023216ec0b900f10816011801709ae318a0b6c0571a5e32d422383c10156029c04f8023003e005c25384af029605b416e850709b2136c6698161074e0fac0478c7b198e334462180390f9105b62238057196a34bc253814b040a321c063805918da065c257850101b6016c64c804d0a12334c240842102da071c38286e70d9a3e9c16b86f282db34bc34a805700b231b40cb850100b632646088c0f088e02a404f801702c605bc0b5816d1886023c1fa8437059632aa379cd1f198110de063826f086e181433288f8886f013440584f085bb111c02b8d2f190e0f0404f80170a221a242728cc3198e0b740b1816b1886023c2e7808c85bb111c01c8057018e016463681971a5e140406d805b19323044607804d038e1c1436e86e701f21b34229836f05b20b7424287850f0e1f4c3f181e50cd2203434f420580ae321c348820509b21bca104c16b1ef1081602b80c700b231b40cb80db00b632641e0804d0046005c1d38cc719aa00e443c85690412200c449888b105208141b7820b21210826026843706e62014453882b0412082c3524d2f80ae32d40a58c871a5e140c4694d2f80ae11ec05580a709fa334a692c4dd08b611e266ec057190b32141e18c8699ab015c64bccd50786333262cc3c3188121ee1e18ca8888f21ec223805718b232d4630c3c31965317602c8057078631aa43cc3c110f13166223814518b1314664c8c4f8786325a3ebc2db0fad21ee1e483c7088e37d40a28d388f331f84334444799ba111c3cc83c70782008c00b83a708ee21ea3ccc3c10046005c7aa84478f3205142234c4b80b6015c0638c7e91032204353c3491f1a232229cc14b0321111e29c8cdd08521e6402c8057078e312c630847f1a4a015c62e8c5100b2312c0d283f5009a111c27880c7189d13c6353844c888f111c2784c5d80d601c461a840718b913c602b8c5100b2312c0d2804d09e21b5a692c503189d33763cc853919ba3494281814b1a51349602b8c5b1a7e34bc33680591a4a069421080c30782013401180171a6a1b5c3ba854307520fd422686010b0d34be02d8d2f04de09ec13e8d331a6e350419f860d119134d6055806b00e233cc85f8d3a99bb05143cc4c558d6219a23ccc0570f3211dc62a83c71a691e6629c8cdd00ae01641e38c5518d2050423f8c830a06234c24f88ba89e31e642784cdd80ae337465a4d3d8c92198a68fc0a9014e1a541964cff8182089413787a11d961ad4001805e994b11fc112882c991f078c3fb4c6389b20e9a62bc5c90d11228e02d805704de09b46474539994a14e402b88a3028a32e2464c0a9013e0b2a451c53918ae329446483c100ae141c28483c3028a129c6318cb290f321e444583751145232665288c90a71337e2629074994b315c29c83c1194a141c2848145094e318c86f4cdd87820f1c4548e009987008c00b83ab0b960e9a65bc3c71b4932961e381451bfd318e011801707563d8c1d34c57994a234a464c057028a32d229cc3c10046005c29c8c591a7e3d54652853900ae316c69f8d350cda318c46883c918b232dc24c839d1162315c4644cb79a7e31641e088a898c714e469f8c5918bf0f046294c578c92198c3ed87d90f4a1e0c83185348a730f1c29c482f844a20ba629c4a7115114e643d805718be32dc1e08023002e316424c83ab0916123429c863c98a3015c02d8c510152027c13e827b04de318c62b8f0b18a5313e0a58c4e996f015c62f83c1196e141c28484a718b221ec70d8688996f015c8728c5e994b14040b44c8b8eb21d5c73586d100120482638c5170b5214ca439c81d038221ca440c0a9013e183c2c385cd058d1c5628a85308acb09ec38a45618aca18dc2b04777805e3aa20b4c3c100ae008c00b829f110232d486f8e0102d234d423b8ec882d3220414f8057196a437c1e48dff00b2358402d8dbd087210f422284430782074c05380f10062036c3bb86b50d6e1af437186c31d6a1ccc7d38df302d23454638814f20fe05f40b18d7b01f20674233812108f612ca638c0591ac2015c078805b1b7a027c02680171bbe3ec413782af048a024404684071bfa01c43d0819d029e05f46bd416980ae32d401880a700f21f3c0b1816b02d236746bd830b20fe37541248dde8eef015c65a8e0100b636f401180171eba))) (q (q (ReplayFast.packedGroup 6 0x181c3e587290ef239e433f816f04ae207480a88548e8f198c3ed87e10fca1de435787490c0e19f433d833508d23ee443746ad818e065c280804d100e22e4356812082d301dc22380f901f6195420f814b01b601340b4847b0932128c2228197018e1bcc090880911a21ab637381231d961c1413781c9038e0c5c29fc6ad0cd111161e088a90f3505a603b844701f203ec32a8209083e0f040a580db00ae102c6448c390f3601c40b6871f02d2110c22281a508fe22dc765853f04de1a9c640471f81f2052c07d807700ae02ac05388b108fe2002381c3c10046005c1fa843d087e0ea445888cf0ad20ed4466440b8de6234a0e9c03500d6036c0cb80b903a60b72202c4a708150826055802307d6195407d80f907ea100c20284070e060d2438f82090e8d074e36286c30dce0ec4090809b075e074a104c447006a03ec07c814b017a1a9c3cd819704111d1e07d80f9029601dc02d8057009a30e461d841f018e1bcc0cb8c471192180430684f104fa312238fc05700d61a9c62347038caa101c1e080fb01f2052c02b870300d630e43798c4718a62022381c655080e100c07d80f9029601dc22380f1014e015c00f8703190230e43cd80c906da0674639819102c10db601a805700b631fc13780db078201341b683b08e07195420383f501f603e40a5844701b601dc053805b00ae013400f81970dca30ec61e80c70de609bc37581c702c6058444146e5832e111c01a80b904131bcc104469f832e031476543b18dca0ec4367465580ee03ec32a80570d3e21ec13780f9029633740628197088e036c02687030de6072437583050ffd1c0e03b841f00ae03ec34f807710f603e40a58cdd06621c0c62c865504de03140cb8447013e013400b83c30de632fc38f81c702c605940468c79048a0c2c65081e30e4b08bc39290608e3f065c06d8057009a1bac037806d19420c2c63c470380ee03ec32a80570d3e21ec13780f9029633740628197088e036c026806b02d61bac37981c68dd71c1438086e70f420ec61d881208d3f03ec07c814b00ee111c02b8cdd032e1a7c28788c9048a0cbc1328c59006a05ac05c87028d3f01dc02b80fb088e03e466a860d0d3e10ac32a866d029633740cb80db0782005c37580c70de6220438f806f00d620246508c4109b2414a38fc27d0152029c02b804d0d4a0b5c16d8cbf0deb0cfc19646eb878601da34fc3c3199d195602d8057189d143e054809f058d142623a88a888e31de4234440b99860c862848688853f1e7c3a340f980ee111c1e0805900ae005c01080fb18d2036c1e1841f10fa32cc14f81a508fe102c65380f9006a323461f40f980ae03ec1e0844700b231a406d8077083e0f0c659829f034a11fc2058ca706421b9475a878710fa22a402b805918d2036c02d8c93014e027c23380f902c6129c0ef834509320bd465882db10bd102e02b805918d2016c6498023002e09bc0648ecb08e219541fa83a6853f1e1c07d8057053e01da190c78701f6015c03b844700b231a406d80df053f32e4285829f11a5074e01a806b01b6065c16e80b90d8a1b04373869f0f42083408f416d8046005c205880281f70f1c03b40df834a11fc090407782da0c8486f83211c02111c02c83211ac2036c0b68031078201dc36c80fa80ef0c840b6844700b2358406d83c100ee030c0e9850b1bfe069421086eb0a1e143437a8ddf068a037c34446f580b636f4026822504de31ba0e9c16d0642111c02c8d610186016c6de804d03a637fc0d284210dea377c40a826f1eba31bc35a46f5864205b422380591ac2036c1e080770186074c6ff81a508421bac02d8dbd0152029c04f834501be077c0b186f50242047c23d82d70e3e11d4344861105951c7e01180170756219425946f582da0c841e08447006201646b080db0dca3ad407c846711511bae02c8d6100b636f402682f51be609ec16d87fd0d49074e190807700b2358402d8dbd09ca074c0b488d10dd61bd418d82db05ea218237acddf037a37cc1a2887106763bbc33446eb82da0c84272816900b620bc6de436d9d6a03ee454846701f50c860a5807685c30a8c18a833c85930f2470940df8152027c01180170a7e0b242e785cd075101de0b6844701be36741708d9500ee0994054809f002e023404884e11b5a1a9c30782c680ef00c468280b706420db43628077048a02a404f880486db0c8402c8d4d01b600c41e086dd01f2119c6d688a907923692190cd0500b2353406d805b1b1a00c4054809f18fa1bd46d181a304f60b6c7d386eb0e7e0c8419782c3048a09741b68d928deb02a404f833f0616364c787836d80b636340f18275016e01ac1e0804d0046005c11787230e4a1a7c36487cf07ea0db46d68f551b490b86223805901be353406d805b1b1a05b47ae826f0d6a1c7c3718fa71b460b8437a8d0518fa0c2c8138d928deb111c0b680df1b3a0b840b1805b1b1a3d7435a86bd0e663b14137822501820f0404f8017011a09141578dad0c02016c6c682611b263b5c33688e685c301646a680db00b63aac6c640df888e05b401883c100b6016437a87c9102e02640cb81991ac235546ad83c90de63d741128d691ade1ad435b866d1d8a3ad4454846701f2003c06f821105c2129c468481782da111c05f80310782016c02c83c90de6071c38286b90dba21e47ae8d551b92) (ReplayFast.packedGroup 6 0x3a7e2708e9e9937326c3314eb786f636aa755c37708d1260e26284cb13053a6e26284d116c93a2e3d387449d0b11546d54e7f8c8e2f5a73dc37b1fe91fae18a87ea96b7131426884cb16b539a626284cb17a1389e1898cb102c1386e2d68a0a9bfb10c43094c73845a31ca6f9c4cb125d1ebe3d787d89bdb14543238e389bb33c2430e4dcd9e1a18726d6c65b05f536ae3218ff89b4715bc3374d8786360c326c2c5710c25360e20090ab0a6135e62e886189aef010c0494d559aaa1c2a30bc3650c2d35be34585750c2535b62b48561054a18147514d3f8b5234fa6aac7a70dd53516191830e9a8335042db85b5145d350653085b916dd34fe2d685ab14550966719825892e301d43f5876b080125864b08d3f12b613344b84d3f899e13545a4496189a2132c26989609a77010c0474d3992f613545a84d378382389a69ac6ff0e92070418b8313061a054418d8fc1067201cc14a82689a5f16ac2d48b729a3f15c42b04cdd838231d266dc4310c31335632c855c999f05841894cc38b521f025d9c45508a62eca658c32b0619328618681b302c1327e33885170b523a0264ec36501da39a41f94c9b8fb61e2c7104c95815e0cb2646c5051cf6198a08ac4dd073e0452444c0151111221e00a888690d700544354c898c921992640c5af1891317662e866898ff18cc25e4c7b8726203a62fc02318bd31e6230802a98eb3c143314c738b523eea637c1511f6d31961b5880e98c7072c0594c5f81560fca62ec4e10fb61de47ec4c598ce2146432387d311051ffe23786218efe1eaa30fc7ff0c3e18842c8878f09791ffe3df88931d121ffa629c36706be151a627c393212d313617c8c4b836203a40b04c498f82311e3ed8668987b186c1f94c398ad6147461c4c3b86560be261cc6530ab930de0158c1588c618f2609c4551f6e30467458468981f3fd43ed4ba9819202724afc6910a2123a62d4904691cf174c5d348d186ee39e2467cfe308d123360258418872b0e5420c48b1838222a67eb8666914f15dc1c983d291470af420a43a187421062449c6711fd5222e2d7868091071f6c3314881851a0a9243ec1c102e921ee14685fa90f3030c788440b8862102a438c0c31e6521be02990548feb108c3fa46ab81861aaa375c5a90dd51226324848882af06840ab48658856416a430c28520a120be0d7905c90571a4430e481d8b8e187240bc0bd1f211fbe06387ee8fdb03143f647e784f21f9a284c04b0a110ec60da83b0902b06d40b042dd806a0b72407c4e1186d202e349885c901316a482148078376387a402c4cb20191b3602886cc8f9f02dc3e748038b7e3f92104c553041101a608490b0807700ec03448018a961a6a3ffc62f09791ff6185835083b3076485947d183d208723e4c5b7201d1e7614182228f3707a411047878b5e14c23a3c7e31d39168e2d1859c8e3f030434d470388620a342cb85f88d37203c34d46f3886606ec27d42ab83c60aaa353c4c50d4d1bae1bd90428dcb1b9437585b10b5e2dba375c6e517e616d45bc46e58b4e16ac2d48b708d5b28ec2d98ba88913114c24446a789a613444af464d8c9a192460242c9878e0b2232acb390ba62cfa302c65b0a3a15722fbc31304ba39ca2fac90f12320dec488450984ba150c27ec1eb03fd11c605e84230ff1111e294802a888b132c83644158d261862205c59707e510160f78e7e876310bc27d43af8d160c24337436d8b8214ac1f3859a8643136c3488c5684bf06dc196420d8bea02c42fb42098c6e18ec0f882058506087a07dc5b50a6103e632385152172198a03bc5b51c71005602c8057002a03e403b80fb078e052c63241e589c2064207dc40b00ee00540f280fb18be1e720f2c3c718b9074e26e847882df13140b6c45508d105a63ed84c508aa11c204bc66d0b0d005622380f900ee0f040a580fb0caa082400a80970a12111c03b80f9029603ec1048655002a025c05e807300d60f0402b880b02da129c24c87030dca32040b481a506d905b60118017074e330c20a416981f6129c24c8c4d0e3d025e02d8057009a1e6c64f8cdb07f2074a00ac077088e03e407d86550412107c1e0814b00b6015c00a8c4b18fe326c61d8c9f0de601c40b6866d012e2204648409780ae016c0a58c7f032e036c04b81211d961b9c13888a30e0a32540e38165061631d204bc3c102da015c02d80ab014e11ec23f8c9d080a13f200ac0f901f619540a58169094e11141e086550046005c0b484a7074e0fd4223807701f608246618205095e127c280841f01b6015c35683b5075e11fc241847d002a025c0b78071064233620b7c0c7032e107c06d8057009a1b541d886eb0d4a13c475987610392071c16c86050c060ccc154816502de3c8476b81e5041a304c60a87d0841b0f741ef84b90f1e163204bc44700ee03e407d8209018e065c20f80db009a025c03883b10dd61a943b081c9038e0b6c1ee831702ca05bc19a90310971025e02b8cad0d4e336a00ac077088e036c07c80fb0caa082420f8169093e12bc1e08023002e129c1d386ad08fa120c1d780c7032e330c1d582050a020dac0a5804d012e09ec137827d04ea097c37687090d9a071c103820d002a03d4415425f80ee0ebc06383f5082a140420f84470eca1dd4226874711561e1c02b85b30b4e215447483df1ee2097c656478781e2)) (q (ReplayFast.packedGroup 6 0x438c1d08a5b9d262fba1d0c3a10af30c1477043a18c52296c270839320b60e842e585790d2e2e362078c5f0a4515e62bc8e730a8e05740ad85211e19296e26190590746422c7498b1114ea2ec418a86430f7e3a248868b8c8a4707f42918e731fe20574780462994b62f747ea8a5b0c520e8c5f58bad167e440c5be837318aa05ba7eaca5b1d26302a52dc6291faa2cb45e88a5b20b61a4c2218bde94b72d942208a5b17bd442e1508606a1c73a4c5f04fd59d2618a41d190e31faa416c349910313ae297c5988b9d17da0a8433487db0fc21de438d816f079208aa881d05b0d26172c1d191032216110c5d7511188c218f2885c4550986428e8518668a207138459286690fb61de43c591109fab3a4c31490e307463f545b68b31173a0f5c1b9816f18261dfc0a887e31a8a43b63338ab49fab0e8c749862921c63f5452d843d2205439e2208bae9fab2c9458d844116861a4c2e286891ce6060c0a882d516920bf43c68fd51515438e5f78b45087a2e0c82d8693219f110c60650a38fb639fe3bc846b18df03c47744a5b8d2617143448e7303063ba2314c3a30c522e743148beb0c523a4c52d905917a2416c34b84c517de297c5988afd221616b42b491128c530e8c3148bad0c523a4c52d905907462e5c82d86970746130c5d88a41164a2b8c88585ad062a15a4873907a8c533a4c52d862917ba132c82d86970b96138422a8c0b16162cfc537910b0ad230044f286471d3a3ef43ed87450f1a1de4747816f08d606f41b580f1031631bc207485987aa3eda314c4cb1d26296c82d869720b218a45f08af7165a295c88585ad062a15a473f907a8c53132c85190e30b5a216487685690c51428e26585cb09c2428c867910b0ad2444c58386471d3a3ef43ed878d0ef24446888816ea227190c3148315189118a622a86430b96138453486471f7a31643c6862922230dac2078e7318df0f54637510b802a43b62e58e7302ba07f42918547071a390a867c643219e1c2c7428fbd06d6191c7b18b38a147132c32185cb09c22c4453a83151d0a1a041b5872f083201cc85189ea94b70e8c8768b9d21da233c52f8afd062a296a876c3a3168e3a4c82c90ed2215443e75a8754a1db190c749910f087a2b545c18a35062a43b2887c643168a433c876510d82a239ca885d0f317622904571863f22133bac0348aa2a20f3bac0348aaca20b2d9421e8b2ca207110c5c0510186020b52786c1f71e1a390a86cce8909713c3686c8f0ca19f2b2c18a8a229e1b00ac86780a91e1943fe57b831514ad400e1899003061d43f615186069f9b052c7e650fb96da2d245e84fe38c923f8c73c50f986e639e2848c51d19a93fc62e28ff08ccb189c3324b5b83d642425a3cb5b168d43de3258fe302dd43d61b9816ea1e743cc2dc85ab147543ce5a685ad144943c60c5818f019a02425c6cfb717060f5c6054b4988aa38aa566c37318252b16562837315992d1e5a484cd09862d1a5a4cb49098e2e32877c6271b5543b65ad90592116312286ac51d203d4166338905894b72d6c5e887471d09233e46785ab0b5a28a2467cb690b72296a3a3cb6d06e62cc2291c5230a424352356c77f0e8d18ce35685a70b5a28f2314c6330c52233a875c5b320f50e8627085cb010e0e82874c2a104a5439e3238ba6a1cb0a7419a50e3981616b453a50e188a636aa609c4c51825433e87090d4993b192c3238ab8874732741d1838f073a137c08b82d503ee052c86750e18152090a86ec1ad031539f63c584bc993b327426f810b08f2117422f81fd0f12390c0a5809f0122064264ec4df1cfa07dc0fe81171ce6327423c50d58056057473750d3814a13da867c19103161c340ae809f005542fe325864914f542e605880a5058d42ae339867117b52bce339867115e52a4626684c3152142461408242a117422c2d585ad1469422e53785b916f93fae7f585ad0b4e29ca5bccb790b5616b42d38a3094a7422c5ec85ad14a5422e2d385b314a1409e81385ad0b4e29c283fd07f0b5616b4519507f94da16e45bd49fb8b5a169c4fd50638b4e16b452e505d83760c3a627c5cb189d416e2e58e4095532aa42638a928e571cac3a28335067a0c6c0de830d032208b4039825686730c6c0de8338a0b319cc5ee505597ee0dec5be4e858ce63a12829c7c10e860cf2828c4291f5540c618d8e44a04f301c2d98a6c9fd730242d98a6e96f33fac5bc85b914d5409626784cd12cd3fe61af83f09fd716c42d98a2e97e72fcc2d985af14c13f963258abc97e72fcc2db8a6a9fb3133c26189869f8329bc2db8bf690fb133c43e4fbb88ae12da7d8c4cd09862d725e7cbcf098e130c5b54bcf979e13345b14fa78cb614a431e4e279c4e03941894f9189ba021c7c6c39f083139be1898e6f061d3de67bc84c3099a2d927bccb6d098e2f427b7cb67098e2f2a480c4c312013dae49f84c312813d8e2e2851d0ad2151a7b0c6590c79386e2d48e1a9ebb0ca41864f3f88620a92799cf33099a133c4b14acf9e7e2b3c26a89409e7f133426789389e672d9c26a898a9e433c845b684d5131d3c8626684cf12d935be2e28d6e9e2b2e5c2638b529e2316ac2d48b4a914717244514f0d865a0c32785c5d1052a186271bc5a91c6e410a784c5b70f813c1682187aba1161eaa777c4db199d3b5e22a8ec988a62ed24c1c4d31305) (ReplayFast.packedGroup 6 0x192c55f449d802a210219cc0a301420cb20ecc1d9094e0b420ecc5790672076424e8bac8ccb13142688b5e893b0b443488f811a8229bc58583151d362f7482a8e8483b30ce40ec866505a21a447c0849d0f7216a43388641062a1fac53684c51d0a1c2c1bb8fbd0c922c6c24d8b5894db0c545b287eb8b5213446aa449d85a21a447c0849d15ed199619c81d905a22b8c5cb8a410d223e0478a83150d223e0428b85a90ce219043f5879116a60f5c449822d0626054433284bc948b19c45d6433997e60ce40ec47b994ae1ee451a449d8f722b5219cc49d067244a45e1433994da0ce45398a6d0672416432082d1062a1c2c5ef8fbd0c922eac24d8bc68673291453790590671291682c82d1148a295c22a8b8f208e1924511849b149929b68948b0a948b0c5482182a3045a361c897449da2522eb219cc3150c8232020f9c37b15d5076652281f31a7e0ce424e8b0914da2f6c22a81d921562d8c5524b09948a07cc19c8eb7093b29145d88339893a0b420f9ca451d260ce20eccbdb08aa1314168869503b21394245848d093607cc59e815117690ce62bc913505a22ec419c8a6d16122f6c18a84c51d0a0ddc24d8b3c86730b4464f8bb117c2115419c4eb797c21ee45c14a459d6e34fc749857921562ec45b18a45074242ac5c187b9154a29b2522c3db14893ade74985791d6d1efe86c87be9f831de484a4eb79d6e302a7d3d11704b53aee1688c118d22304275bc2d117922ec42298339193f1a447c04c1189b61a2219cca7516220c5485591350c820b4426d8c0d05462f8426287eb0f821dfc3c8874308d603c419c8151223212f25e1cbdd098a2eb25dac377182212e25d5cb0f14e62d0c18a910c971f0ddc7824b8b814a13fa5b1cb63098a131c5a84b63972a13445b14aeb86ee2c62552cbab16122dec18a8eb6948b2ed48708b6286730c3c19c818a8743115422b8b8a85a30b441d08be507420b445fb8579148a2a9424c82d107422e3a552caa505a20e843388a670b5a01a45758ab715eb192c83d4aeb96060c545334a4585a20e8452284c317a92916552867105a20e847398151148a2ba45738bbc95d316b45334ae78c7e3222522caf11f7e2b9c18a8a44954b0b4489f4a5b8d263a0c1a94a558cb218f4223c527088d1cae7d3802a85a30b445f5872b05a201a45258ab493e70e2c23c4799805207fa395c2d114b51a662d48e3886fb1e6429942d185a2045c16a83050d3239cc0a8837d0ce6130c7df806909321cac52389f3149716a4896472b8c8216dc3958ae91dd62a92395c5b70a2e420c320901914f50df608b84df0742274c1be8a5715ee43fc5ee829d0e5512ee40483d70f463a2425d4699822e0b541828e931ce642ac89a81510c821a645ed8b0914da130c18a87bf1d123bf424c8bc28d333a4c34c84c317c11a6628b8e93226a39cc0a886410a66327c3d18e8907b63bf424c8aeb062a292a1edcaf5062a29521bec5a91f810b462bc91310742442488e806920b218fc1688a6f16162af47e08eea85a341642d48fd51ce6054428b90590c7e058c87f845522560c5442b885b13fa192c3338fbd0fb61e343bc87d31f6e11ac0b782cf05a20f6c1be86991d7544ae2d4912d15054426571863f2256416488e9109148144c6898913f9d260e845fe51319d2644c45f7513d8b8e106289dc7290e8544c62bc9130a27311842938f60a26f118481051358b6e16a453651319d2629d474991311816132c3209019162144ce3498f80a2633a4c5d850438b6e410a897c6411c89410e82187c48f331ea43cc512d8a2e420a894d1290cd11c9613687249aab19043388d54a25716dc2d48a3aa2531f6c83cc7a520f1449e03990a4a24b0c544f851238f5a1c7470e4e699cd22e72889cb9d1f6e2f42395d1130e554486089911f810e07926a0c5a51c82350288ec4cb09862e5a88dc37716a5368e34586570602368a88cc3d505460c5432086810e5e096c03987bd0f5220241b5841097e72fcc2d385ad0b52298a2c6c5170b19410e88b907883e707cc7374e658ce2399482151178e5e1eb25c7c4cb09862e3a88ac37702dd444e3d39078a21b0ddc7424bd98ce619c45ec4f7f8f7a145c7bf51078a32193c2e9910384161532639c42f09ed2bc65788315149d304e7448efc8f730f5c1bd816f18261df40a887b918e60c4a87dc363075143861bd90e09a7f34fc6a050e79d121e8a871c641193d40c61bd816f0c43188429b5019862a327a3f5c6710b5a1faa7eac643099631227dfc6491f7d3c0614e86811c8a1cbc5c6c31b2032094a462c29d1c3918a62308e428a470aa44ff43a38e863a3a1d0c629074213841c985cb171a3c041d0c8c50c520e84469852287430e8c5a388c5074218fc5ce8bed1faa15e457e4fd594be2fac467905905460c543df8e8921f60544818830e918b18a446284e10726172c5c688c51e03416c1d086610af21a5a462c3a10c520e8c5a388c51e0223b42914f01a0b22de45378f010af22c2a780c63f1dd601a455e48c587460e843148f010a4639cc0a888c5113622b41eb8b4918261e341b58fbd1ec6191c4714f0187462d1c1d0905916f23c0452b8fd50af22bda7eac63f220d3c061d18b47074241647808f0da1ce2d4a780c57916f218fc7808a3515aa3bac0348a969e0339cc0a88b490f1a317e3ee86688743)))) (q (q (q (ReplayFast.packedGroup 6 0x10941dd515f805e0182543c64b0c922a1a8aec019004e0ea28adc1ef051208728accf4d22af0bf48a2c04705a91fde00680130fed44ae1438f2909f11a8e2df912a85c70b8c8a280510d4545565d184a717c9088e1488222a2a72d7c1868f3906993fde2738ff68d631ac469e5151883a112a8a7c02b229b03fc16a514b8a4e158a7eac2ff1faa04aa8a4c64120da18943118e80a28f045c16a514585be0b8c0d1812099b7336c2f4859aa2870bf416a51418a2e1ea4299513f857a1a4c1a84c498c7e135418b8c48a26b012c764412b85fe04aa7bfc6411efd2fd62e48fdc8e3f09bc38f4b7b97ea16d45bd5131847e08d41684f4381923d0a897c18102c12056212835b077103a60748814824b0694092487b8b2e21ea6cbcd971b2a11fc6a4512b8a3e167288ec5251f51116606d8459090d446632e88baa223165c1f64397872e3fc2646c4cb19194436649854b196941be8378662a21311fc3ef51058b921a4c15e86149f9f196c8634fa98b863f3a645c397212d21f618b887c959b139456645398b7a14e22c6c5a90b191a9602886a488270144645441188261a1c2084871879200cc03047df90e20f1c73587df0022000c7d450ff807a3a62784c6411e1141ae320906aa1f3131c38550e58f4a14da870c7410bc939161548e44a16b134487c43a780920e9a188c23506213f5e7eb8662a10f0a1c82645058382133c2824dcd9b9a184a603d087180e16c45bd50878b4e16ac5bf5085808a01240c44127805603f40ae8463024d156e2ad863ca1071154237505d8cb6158a01dc1fb0075041626f8e23020a00aa82ac1ad0311410e015815d061d049e09380eea03319748884fed861e06b48014fd583d2327a7c1c3b5179114e62f3859c82d316e42d68ad0807705a401d8538982b196460a4f03a1820a92778c4fb0762417229cc1090a723b8275ec15d0206063a742c09f01520b0a6ecc0b11e052eae14082870b39209e7fd880282d305a40bf8579104d05a6770868502d2136c168803b021206240ad8baa998b17142b4908497573bc42e286190bd62224059814d01ad1d1e0568ebc84a743047c341698af205a41428e85058505a62bc84e10982136c16884df061a07ac14082c3013e02947c18069061e0574015851f052a171412988030bce18341b085470c7a0dac32281690e8e29d45c18bb1198a2f823a3c63f0cc61f6c3f087790e3637643a3867302de29045d58b528e8f274c70e8bd684a70c34116851f0b8a0f547fd83650ad218f4322830f02a205a412987db0cc61d1a129c7290f163f547f683150b72094a7f6cb531f6e2d927eaca411f6e295a7c1c51f0b8a007402583eb0a8e18344014f03814a0b0a778c5c50bd2336c4014ec986be00aa01dc579007537c621e8a229bb32ab40b78aa2959b109c7d048878b1608c224ec36507d500ee01d849d09be045c23c845d08be222472148279be20c3a24ec03b093a209a435c6292169209e2e28c110a8e07ec28f82d0893b07ec2e28c1100763d8c168851f1bb205440ae81850d12182c2ce8803045a0f5424e88871c860db43a3cb4517622e0c5668be0893b0b4440183d500e619a43ed8729093a390c1b6816900d21d1a24ec49d104e21ac75bc3151d6d37661878dd91be306b403490029bb3171460882d1061e07f46ec88871be118a66aa86289bb3171460882d1061e0c6c0fe86690fca1d246ec8df19be2182c74287269be307dc0fe8df101223a1603483389be313841b68de70315376624e882710d6371e18a90e4971702845c54d9988ca039c16a412b8256327c7f68d41851e087a2ffc2930bfd235e23f88d6990318fc62441cb97de072c5c14b4789c20f9c20741699a8205a23a3c7db0fc21f943bc871b0e921d1c5a38c811672288c4dd88c515153206281843d146a3a3c4e04b478fb61de43a3878b168e320425b845516a610f45924bab8b723baa3a3cbd1173a1d1c0b74b9587423b245ca41598a963eaa091ccdb07dd00ee01d838f073a137c2e28c11008a07ec168870d0a3e027c05283eb0b42090408b8e431c46048a082c105024705740778139031500ee2e28c111ffa00ec091826105a2179c40141238ad217147fe8c11008a3dc4168808b04ca0e9c1b08f0320422eaa01dcffd0b8a30440fd82d10a3e200c2f485eb0b42150c6ec86851dc23bc41688241008a0b4c01d83a7010222240ac403ba0ce3ff4022836b071a1c3487880b5019a0c2c259813d08f600ec5a38169024626a44e389d31382331618a8e84824733146e3829d1b3237bc6f88d5d1b6e0154212807102453a162dc8e849e0715a41524dd98c3a37647814f818b72096a78ac1971d953ade14e82509cd344747344ea1938e05bc4e94de7820600aa62cc63f18b1371e52f8a23087a28d2662cde7198a08946e34e9b995611fc6334827802a209a72dc291043d33fe0298cfe839710f45a24159805602cc0e581590315395665d8de51ad308946e14d558cba30526a0cacb15aa0dcc5714c9f8cba3a82640d10517a105a65888b0715c62bdc0b48e9c98d7022c8434c6381ce18f25edc4df0a7107460e88c62977f19243238bbe976b0a1c1654bab86260c340ad8e1e96bf0c947c14b0989b63ee215dc07f057609a2575ce9b1e292a9672d8e5507c63982536c3771cc921067e4830c8fd731ac1e38d688f73) (ReplayFast.packedGroup 6 0x17ea04dcce704ea33a413d8cef0616009c00f8019237e09f467d80250b2a026c67b91ad08c630dc24880ee8137339c13a8ce904fa33ec2cb8cf50b1209ec677830b19c6026c06c84b502ae1bdc3b283e106b633ca8dfcce704fa33ec2188cf519e60d6c2198cf704ea33a41378ceb04f633bc04d80d90616338c25a81570dee1d941f085890bed404e0f48ce69c97066c725435d8b1633a2008c1a300a2052480991bf0d6a1ae43a986e3023e0044679841f0faa469c2a4835ca37f0524830c061078e33ca809c1a3000e000c08f86ed20ca1d742a48f7d8faa33ca78fc42304fe1b42443c05319d201bc35a87a119da04de67781a319c2066409b47e9812e1bd2209c0bf00c106c60d88139834a066c670813919c906c6215827900de1fa4209854b0361104e0378279085601540a486d70eba1e8435a83c708251fa602a81490dae1d743d086b5078e1524209cf1f0fa90eee14182c7083e10bc0d78cf51e461d6c3cb825d19d209e42c585e4837309e444341af8a9206bc0d8d06519cd06be2a4854b202633ea0d5c4130771025e04b8cf283271dd422441498186031c0a44097a37e339c0298193015e02b420f81af19c206dc0d881b9035633bc6718cf719ca09ec03680c70da21d5c3f48c35078e392c300809720c233ec7be83bb06ae33e41e58cf0a0c31fa461a83c7237e339c02981af19c206ac67280c7083e06c4671806d032606dc677827b0da21ae43ab854b2053018400383ba812f46fc67381af19c206dc677827b032606c4671806d0356339406381b919ee014c3f48c35078e392c300841f0da21d5c04b854b205233ea04bc3bb06ae33b467c809719e140a60d78ce10356339406381b119c601b40c991bf19ce014c0db8cef04f606e467b87e9186a0f1c7258601015e02b47bec5490bf91fa60d7906083770f0c7be41af883e46fc6738193035e339406387e908fe33dc0dd81b519de338c814827b05b6470a3f4c1af19ca107c06387df03ad06be20f91bf19ce051c0d481af035a30d46718cf719de030c23f87e88293052467251c380da1a928e0c00d19d20efc2a49066a37f02b485887d0a37b097416351bb85ae08728dcc11f032e052c67251b7885e33da840c41d06b20f7a7a2c549051233a4037828319d60a4467d805104d6032421186032101003e0d1805105b6002c3688edd0e22003c10b400b8012002c7a251b5851e46ce1d88ce68e7f1b5439f82d71ed10bbe0cb819919c20bbc67751b1867e201a8d7c47b08fe3e72033c06701ad392e2108e4aa35b06ec27f51ab9d9e33b27a3c0571e8d46a60cc82710f41469e03782770da145e620f8cf2a0470d8c81150cd814602942fe50618276338281ac33f19d93e760978ce08f870d1c676425f878e05260a48c34848f0ec467381e901921d7c3b687c30eae1e5c2158055078e113c123854920ce417c674828f20c233bc0d18ce104420bac6764247878e10ac3ea8f23077a091c67a84ed04be33da730c279046240d42ef4c8f85024332400c42f22f11da61728cec8ecf01bc647472599d20c2c6714147828e33b21d8c0e903af30d40cfc14d19d903a6064827d044a0f1c400409987ea0264677819f0346338c67080e903ae0ec204cc42f012a02647b985ff0c0216242cb844b19d23e743b7425f883e097c3e1875f0eae1db41dd8f4306ae0fd48b28cf084bf10bc02d819304e6180c064841f0bbe162439283bb0eae1dc422785010762338c0cf8195033a33bc6728ce1051e0bbc05981db04bd1c961aa8e60848f003413986030192107c02a86d7013a1dd43a0844f048e17821aed06719d1091e266835b06ae0d7400980c9083e015460b8c190b5610043b387690f661ef42c882470e4946963cb85e28aab04f46764137826e33922a8c5550aa1468e2db85b51469468628a854ea33f02fc0e2519d88421fe28cdc4e1081d430e1fb90c2a2a3036c3524eff816e3bfa374c6e908953e5e1fb81550b161ba63b7876107bd05561fb91508243067473586e90e0e04847cb8154a3333b2c20980110771464e18981b306193f8622a8fe1096d121622b84848c2b16f45d585eb0c290eb62de83ad2325465e0b990a48f9b195c3e6490d862a0c5c48643ad8a0e0eb28cac4af2327128c27a4403880645927b0c45b1ec1401e3489006a323171c6c2503d8b9e3902693c5b3207931f663e8d26a31f11dc1d5518d8b96151a8c5c6710b5613543e04ad995b2133c49d5189899e132c4b94f6b9312133c5e84aef9ed6133c2648aee8ffb1ff41344fd9819e023a5e6cfd9131a13245e651878ce2169c83d518585aa011c8bd4209a0ce08242ce51838632133c3e051818d0e184a303c5af0c0d445e2db825b222e14c28bfc5af20891d363a9874ca2fb030c4384e658b5239928bdc23d048207fa881c64f2205088e111879d0c29314e62983eca00b0c04802517986ca0fca7facff511053cbe00d8f2ea2ef0c5419a517583f60b126aacd550055421e21990869a9f06740ca81a11a9d45ce027805100aa31b28b8c4db02c1430e1ac83df21860e0283bc45720ed459e21991668a73149429c516f89be11e28b6c5e71f5d20062158800a2d702dc03151698332031c36b4d298c86134c3e04d2799e634a40b38d26a2cf0a4c2fd44bb898e12ea8b2c42f2179458e3308586812f150c04b516186b6)) (q (ReplayFast.packedGroup 6 0x8841028ce68443067c61a83c7083609f46768347067e339467781990d5633d42178cf70fde46943b94205a0ca3a8c2b49158835f02c467c8205058e376430781ae840b099c058820519f1087e7308cf70b161562102c6890c220b2c0d7c34919d9051e0a38cee803f33e40d781f119f6007c2488ce683e318345da41af803e339c67c81af0c1a07c20d7c01f19ce33e40d78f8503e3124467d41af99e6007c67382450a92152c20f81af19f607c412e8ce883e333dc0a4819f186a013c037827503c640d467781a7041a1b542c48eb0803f15240cf801f1869075e0f8821e82af07a48114147868a339209cc29120bd049613986d0813746dc67a40998d224602031c75f0e61014620f83c31de500b66798ce704de01540a4841b014a002c04b83b119f610c42198cf519ee01c41ad84b502721b543d086d11d661ad43ab8cf9077246bc16b806307a230d2008cced005a0044675402d84ee01bc17780bf05ae016c027800b0e7e07a404c802d00c20144678804b013500b602d800b005a00cc678809b9d9233d42128cf281331ad439d8f6880a30f14679401f8f3a004e676801185ae0bac1728ce1002233ba007c19b20ad002e679841f0016075c672400b840a0524679814704be30d4005875d0d7e0192005ccf30506339c12f801f001e33ec0058cf7210e33ac1028147186a1c7c2a4855519c2026c028812502ae05242058f27012e10cc0598027102a0ee467a801301320faa102c00f19f60a0c673800b19ee007c0eb8ce5028e421c61a822519d5075e0078cfb08160524092855519c2026c06c8f14801f002c67b815702920494679855519c2026c06c809703ae33ac0078ce5032e1f7c61a8f47085e33d40388eca801f055c0058cf7003e075c67581250aaa33841418ce70292026c679854b001e33bc826834501aa097c2178dd90596219467a86010eb61e5c12e835d0bbd075e67982832365055e092828319ce33cc2aa8ce1013605240ab8cfb0a96003c6778285236a33aa0abc1250506339c2aa8ce101360364149828d19de33a40d182db1e8104960a48cf30aaa338423d828319ce002c67b80d902ae065c08e8ce5028e142c1108c35024a33ec67a854b06b61f543ac8e6b237233b20abc28319ce33cc2fd8cef02ae0a141498ceb076233ea0abc47b0b2a1554670828319ce0efc67682d70bf633bc67980510136025c36886b903ae055c3b282250409055e1418ce702ae338c04d87670421075e10583b500ca075a1dfc47b077d17ee2aa8ce108f60a0c67382db077f0efc2aa8ce1013603643528595801633dc00f809700e233d42178b8b01650efe0058cf7012e02c427f4283877e002c67b828919d201bc04d828319d603242aa8ce1051e33bc0d180b101b2025c79d8eca877f055c67180ed004a087410f901f0aa633e2110c433105d04962178e58801700940058ce7024a0a3c8dd81250aaa33840d28cf308fe055c671809b01b2052476e806f042104966778cf301b215546708221024a1bb43ae86e70016339c0d2847f00a2026c0a48edd234e4702110c00b19ce0b5c2aa8ce1034a00941108f450439002e2aa8ce100160b6c1df8cee801733cc2ca8cfb0a96155467081a508fe026c06c814900163b721dfc3bf19d633cc2ca8cfb0a9617ec04b82d70dea33b22fdccf30aaa338406c8281050a33a467782db0dee04922cac55519c20694679847f013603640a48ecb0817009c20543bf8aaa33840d28cf308fe026c06c80c9077e30d40a38ce51d9601bc674815719c633cc2aa8ce101b20c2c67782db024a1cf47b443bf8192155467081a519e611fc04d8027044a0efc2a58cfb0b2a102e037807119d2102c67a45958aaa338404d81a519e611fc06c8eca877f3ed43fb83be82af33cc2aa8ce1013601b40ab8ceb0192165467b842911ad16560ab8ceb0b2a007c04b80c90bf602cc2aa8151235908160a68c3482af081467d815719ce1554670819d00da33cc04d80d90292107c67688d70d4a33dc16b82db236233ba2fdc20519f61554670819d00da33cc028809b083610c421986d719ea33dc3ae835b08fe12d41dc45958192081467d815719ce15546708cf3052633bc16d841f0bf508160ab8ce719e61fa4102815719ce1554670828519de0b6c0a48594840b0524679815719ce08143f4c3b119d508162aa8ce102ae339c2ca8ced05b633bc10287e88de33c8c67a45958de233ca102ccf308561554670819d00da026c06c82d702921a920abc02502ae1654064820519d516560a88157237e00942ca85faa37f33cc2aa801f012e106c215842919f633dc14880b3235b03bc2318b8a986f0cbc40341578292152467c85530aae055c6798cfb0de310ac2fdc55519c201b40ce80d901361a920abccf319f610ac2aa8ce1033a01b4028809b01b2009c012809705ae17ec67580c9043a456c36786d701621bc43ae85a307e633d41ad8157077e3cec67b4769886613fa3b2c6f519d51c4e7988ce684230c2c674406380c6001410846f78e260aaa2fdc283004a46ea2cac2d70441156e3ca84f28ab310bc67a44918a9633ca04dc55919f6026c248809b04d6009410f4559813609ac012821d04fe33bc3b4809a896b0f1c0eb44918aae33e21f0c5590ab5026e135801f004a025c673827d04de09d467d8ceb19d246fc04d82431e6e) (ReplayFast.packedGroup 6 0xc642dc8970840b0c642dc807509aa09620f8c5d10d4507be2c38560837315c488241af9dbe06220d1c45306f61344234400583461f6c3bc86390c8a06e40f7916f06d600142d28545208a2f92002c6390cb22eec0d187db0ef206e40f7916f06d606bc329857905aa1e943448697000a2db4254803b17ca16d429b40058c7245bc1b5839d17ca20245ed8beb01160204002916c83df194c5e881a30cb22eec3ed87790af22bf40d787a50ce6196c55a8e69173a39e41b581ef0d121a5c7b18be506f62db44078a5f062a3c220f7c63f0b4a3bac52f85cd0b86173c5f28beb0dd62db20dccbd101e2045c7349075173906be34384c109c2137c5b68b9d216a39e4598836b06f6425c5f241a38cb643b2081c019020643c20cfc5c3047a16820a4c2e906860cb20a3c02b1c460e2c8b741378b82173c16841258d0a1a0c207411f8b9e31aa074c421034e1e8204dc293209d025e072912e80bf0314092402d8d0a064200fc1b320a9004e0638f94802308342fe84310b41002e05f9108800b101c386400380060014673826f04fa09ec13a8ceb19f633bc6748cf919da0cfc306825d05890016001819f186a46ac677827119d6004c7514003a2f2002c00191ab19cd000e001800b0aaa338400880b5033e30d40278c171832007c6758097065e001435a86bb0d7a026c383873319ca0ab41598197233e07242d987a1099e0c64036907c800b000c00880b5033e30d402f802d0002001204dc34119d9025e00f8ceb0006002c2aa8ce1033e30d404b8005033a06946718cf7005a1ad47628cf301d233ec40382d71d5a0842016c0110aaa33840cb8ce5016a067c61a806504be33ca002c01f19d6000c2aa8ce1002202d40cf8c35009e1e843688ea919fe1ad4388800500ca084c1da8cf2803f000c00580970aaa338400880d519ca065c05a819f186a013c3d086b5003d000e005855519c2004405a819f186a013c1128ceb01aa33940cb80970f421b4435a8757005a001c00186a504163df204bc06f00da1c92016c011016a067c8308c34801715546708011016a067c61a804f19de068c0058ceb0136339c16d802d19f1002e005819f186a047c1129013012d047e00880b5033e30d42aa8ce119de068c04d856519cd026e00581e90022028c10e40978022028c0cf8c35044a0874673400b99de025c673809b023e33c4005806f19d207bc0388cf50022027c89a411f8136002400082d70aaa33840d18011016a067c61a83c91d72018204dc55519c2068c00880b50146067c61a804f0da21d5c04d8cf120be33cc2a480508137004404f800b19da0bb40ab409785ae15546708cef0346004405a819f186a013c2b2822519f233ac016c02d0f421a9435a800320c100b6008855519c202d40cf8c3500de0024674811f0a1239ac67886bb10e1007e67983c700c90046679801f0022339c137819f186a0894064809701d200b41e3841f19f61a6c2a48cf9013633a414680b300b233840a387fb026d051e0d1814919dd026e0088ce7033e30d400f822504de107c06483c70d3633e42a480e919f600b404d8cef0526051c0a48f9319c105260058097033a06940cb8ce319ee33947b9860b0c121a240bf8160828f0044673806f083e067c61a83c7003e09bc11280c9026f013c789409b8022339c037841f033e30d41e3801f04de0894064804f1e26068c0f84011803e067c61a809b04d60a4467d84230c0633cc12380110a92178a008c19f186a026c1448ce9051e33bc3cd801119ca052c676409b99f2007c0cf8c3519e6107c82f85490aae33ec1398603048e178a00fcceb013633cc00f8cf9033e30d404b8149078e107c0d78cf51e461d5c3b8813719d23ce47988ce7028e0884300844b0a1241020a3c05919c2067c61a81470d5609ec1414147832e068c0a3413799e6007c09b81b919ce087c0f8c55519c106e604d80971e6104de0d78cf519e6026c04b8713003e067c61a8f230eaa1c8467c81e304ea1aac0f88ced19f604dc0dc82851e1d06be679841f033e30d41e381490136007c67c804f0016025c7988ce7035e08141108ce9059607c4676828519f633bc09b91a70eae1c441de87e708f60b5c16d8f9c8443025c4648f38840b026c04b8f3119ce33cc00f820519f60a1c059805919c2087c43d8ce8843f107c0cf8c350292013c676833f19de04dc16d91a70e220aaa102c41f033e30d41e38149003e013c13e8ced068e0cfc6728cef033206c46748887234e1d5c81441b1850246f20d7c09b012e3cc46738cf3003e33e43068ced035e0af4741833f0042005c02c8cef03fe338416d8d6d05fa218a0d7ccf90c1a33ec30786110d12067c61a8c8f19d206c467b841f0292007c2018fab19e1026e679801f19f2067c61a80b1083606bc102809b03e20b2c67d8601043e339c83285710ad2088467a842f19ee06c46478ce88443067c61a83c702923c8c3ab877102aa112c67883f508ea0e9210fc2450836067c61a825d19d206c40f1821e8137081420d801f033e30d41108ce70f86339405f809b19f610cc218827719ee33d43ab807110de0a0e81a8cee8137067c61a827d19da097419f8ce9026e06c4355809a84ef067c61a84310de1088610282bd19f241942ab8cfb033e30d41dd8cf7036233a4009915a840b007c0588cf91f0a0b1c67d86011bb2))) (q (q (ReplayFast.packedGroup 6 0x36434814f061212b4250814b11a621cc41c88750cce1f6c3bc864f002e027c1fa808f09a2016c105800d0382206440985771cf230ac68483ff15cd003643a801500b601644548c8d18ea351c6c6831f063a10a4064847f001921ce46980ab014e016c02c88b910e620d41058d471b1a11fc27b8d8e903321d40e0887310321fa62da87e88d631ac442fc4d31cf12046184814e88db211c2db88b2829f053c43a88ab08da234c6528cfd113e192469e87e30f3e31a440881c110be1412634c05900ae31a46a5c14105a933f62508888994b12a444448ab829e222476584a91155053e765814f11f1320e3bc880488db12b4444414f9112053c0dec4ad11a5053e43a888900b2015c265846d037a0704250814f19fa03c42f1446d88da140444484a100d2431c3228c8d10bf394c6ce80591a9611fc641446d8a0222242368edd0942217c76a8ee1190721d402d805900ae394c4098d4b1b3a362c6418317194a31d276ec46d10ea22240de81c1094233f602c8057102631a6084814e88db132c02c80571a7a114c3ed877908d603c42368453099634f43ed877908d639e401c80f108f61404053809f00b2015c76a8c6922fa1adc75a814f03be058c40b80f701b6037467e817d1a853b5642f8c8c9d9f066c0e34c6980b2015c634847f19693b2e25888889d8b45ec1864eb98d221862759c5a920f1381e120831290bf1924325885e992f161c2b142c98592325a6c1c5151b0536861fc87ce8017381c70084291c0236846b2800b19753ac626b84649d5b050c16a474d910e45ea0d5c3fb006e0f0c1ab80510e9a0e02006d199001a06aa680c06b00e23402716ce2d07a134162818d049b3f367c68c81671af93aae4f48a73053a2c3a732c1431cc93aa614e82a914e13a66320864317412a9e3248aa69d2b10741fc84491dea01ea686c06f00d601c468648fd85520a8c47e4e8b8b9220aa73dce2308f139968588e649aab40646aa4e6585aa3b3c8ad830c9cc319244744e5b80aa10ac76a4e598286053416a4e458c92411a719cd730dd9373e34b84e30d1135ce1b290209a9f04640cb8d4f034a35ca4aecd411b9d256e4ad896b12ba1a9c4374e19a2b63a9418649e7860a0d2a4d9c41f0846107470c49a793ce269c15189b29c4b108c301844e85e3196c1788dcfa0ce0c326c1c7a90a6935b60cf84311f5108c60f18275046108ee2e1852d0476167269cc23d1ea534de21891109a1701b47124d05883a031c0078f2c81373d441a981db013533fe2738b2899f734e426984d112d533e6037826d0da133de037806b1a1533d605f80b71a091bf643e84cf0df933ce8738e2a99e333c45b985b914c933c62db85b5146533be21890bc99db1904732472b8b5e1caa675c5e7232133a61c9888699cf03447a44c55805614b485b4c3598aa30d2672c5192205338e21883ea99c316c42d78b7499b7199c5414cc9899e34da644c4cf17392b6656c84d30996250263cc03501761fe2639cc090b522fea553c64b154d31ae3288ac0821f19245db41018202043c0154c3b8b6643f261cc5b50e7d1f4630787d0986b132c7554c19898a3f8260bc4c720ed303e32391a097b7108c7a14bb58b7a336a0ecc52f03b12e3e2678fc294db0fdc84041bb883e06ea504c2611d2927ce26e89f292e302dc8af48d7805e45aa464c65922950efe0bd83be910f16fc7c4487b8b7a45b2438c05721fd21be3218c888c3f19cc30f4865885e3bc2431c5a9171d21762d48f04905f16d46c148078b6a40c23fdc0471d3106d60da80e503060582146c28d0b2e3f223fbc5ed1ad91fa6266837b1fe91f9e60786688fbf17247cf47d1a07a0b423e1c651076a1454105854e8eef1a4c16085c50aee18723b3cee71a791d963298c39218a0a443e846dd88a619242658663191a1f6c3ec87790f06403473c848708b200e40cb80f7018e1b747b245738ae642723afc7c91d163a3a3adc6431fbd1d5681d86628e7f134473d473d8a2a440a39dc3190b661c2a398c3171c891cae18b870a8e4b1a4426c85108e3f0e747b147138416373a388c5b321d11c361d68dcc8def301460685d318151bd6035804f016e1dda378c5a90b6e283a376c2ff228a453a36bc31900ea1354719825a8d4b19043218b1c8d37147c01d85fd87263fc2147c5a10b360a342fe40498092463a0ebc2f905f60a3c0eb4611a2b60c34189828f03660cb2307c5c11c81182e1918fe88c130aa44d445ff9ebe3db22fdc6932001178e229864920dd173620f87de8b3316a453645958d1e402a2c5c319062e28222b2c3f9199115660248f7687e70fcc208455581a63ba4647454b884e40da284c0470086063a25ac70b092318ac29840e781ce31e20eec691060a077442e44759e9617fc186440ba0421caa201c5b50b562fda1e8c0e502c10efe07281a902c10106020808e87770c5412d82a3053a27a21dcc69120010ec61e48ddc873f009400c81fe86bb3e9c29943498b8e1a4471743478b523dfa1a1c5bd22da166429c42ef8cc60aa477c4129825230ea176c5e722390bae34985c9057a1872172c5eb1ef50ace1bd80fa855b0e7c0e942898c5638e2143c68508310a0e17f8fe884f72f4413bc649093e2eda12fc02b01fe42c212cc2ff193d091e28e886a8443139c5e3421f836a31ca109ce5b0b39055e02d81568423) (ReplayFast.packedGroup 6 0x226e2bc83ff87fe2a2c19d8b371686256456585af062e2bd42648b2c912f07e47f3815d09ed0ffe545864b166e2d0c44187db07fe137c5658b430676045c8bf836b08f2288c18a8f09094e3de434b87d087ff192c59288830fc21f6c5658b2d0f4a16bc19d84c520f60c5451181f9112e022c1ff85d11d66138475e84f7167d0ffe357860707fe0a5469c8b3e912f2c6c44ac37b0a6d223e04584e10319223634b8e408ac3456c2b048898d2a423a441c6630c962a2a43ac5f10be602ca3c7c78f182d1f7e89187c880b31f7c26f805890e7211c73947b385fe1e2237cc6f9097916363d187b30b1921ae26484d516250ab6263894e81df03bc156802a88f311e4434c45f08ba07e4430c1f50055217642e83f907ee344a42ecdf707f6345a08dc11b10ab0fdc1fd8c44828f137c045818f02ba07e40fa814690a3346c01780b71c9121360d990dc908f0e7c0b04009801239ea41cc0091aa920d60048e328137002404d4833801231523fdc0090ff5040600481008ddb002437645ff801217fa123c009048d097e004825e81cf002407344478012111a418c00914a9102e004840a85cb0024172482d8012408a414c0092269051e0048146904b00247ed48218012454a40cc009229d204e0049042824f002409341d180120742082c009020920460048ec88c530024314480d801221aa402c00916bd1fce0048a5a8f5700248534767801242ba3adc0091e711b86004902e8dbf002443046db80123cda36cc0091f651ab60048e5e8ca30024741464f80121fca2b2c0091c8d02ce00480b280570024015450f8012388a27bc1bf1f5113962d485af167512464868937063227fa243c5b50b522c5a236c67f06f610a431286270f561e1a22ccdab0c4e41ea21dc109202903ee268837b0fd2189431387ab01f510a661c888287ff16bc8a0437f88a6217219dc67316590a7e6e38aca8407002472141f380ea308a0f8cb2303e62cd20f2c63d037f00247af41bd845a07c20a7c6731c7d044e00481131bcd047634886128237159462040099d96002207bc35706fd02ae229875a81530c1434a908c814f172c7ad409f8d0a0d4a004c889095a234c00483050952027c8a190c71f9e03c447c9119115a238c3568804813f12840048305095212b446988f905aa03c445d88690cce1f6c64188ac80b703c48a14059a0020b4202bc5c71fb9013603a825a8047174c61d40218b861a2200bc647002d00260a782ff0011005e2d385d30ea900260048888801b19cc87c4009895222b40068109029e008c0048295013e015c00b8021009a07fc45385770b8a052c048802d0c3901360fd8869001a0ffc46e814f0c96198c3ed81091872226c0a59014804721a41ff864b10ea1984004800d0cce1f6c256802310660a7442881fb11b230e444a86972079008e43a82a3055220940fd883122fe30e41b5880f105100562d784910d010026004881110d2003447c814f0296042425684a11176192c33187db0ef2234c265860108a639e4402804d1d0a405400a84e7111e068c0fd88be802b00e443a86630fb21e0c4698163002a02ac053805700461d9c22c81c301ee1b8436f87750d76055403084f707d63362026c03910ea198c3ec878311a6058c00a805708521d9c22c8487038603dc36c86e10dbe1bbc3ba86bb02a605540308c77195a087c6574009801a21a40a788750152027c0de845300b60c240848835059620cc69e87db095a052c3bc88d3100a132c234803900120c54412901521b5002643a88d31a7a1f943a481bf0fb21e0c328847b02c6005405580a700b2015c0268c75066a070c18e80091d3613dc657405b837a003443480a9013e0b2c0b1814f002a21d402d805900ae042408e820b1aa23244695811b006203dc36f84ad02961aec4698d890386018208ec0a9013e0b2c229865102c6053c00a8875009a047433384ad02961f6c3ec87e511a61de43c1874909964034234803903ca081c10181bf018600260048060837f0c7c0df833a840700e402c80571956319c08d80f7221e0142004c6b50d6e3ad407b800908b213ac3d041e580b6015c6da8c911b1202fc20f8faa823b04240a783090152027c1658163002a016c02c8057095a052c08e8d5119223624695811b006202fc36d411d8152027c165801500b2015c08e8c671a4635246ad8031017e01846ae86b507961d4c0288d58823b081c10188d30152027c1658163002a21d402b811d02360b6c0f28d951a6632ac0e180310db50796469887511e22034026847f03ca070c14f8dc710aa40542208896853f132c22987430ef211a4402803906ae10ec76141e5909a0a7c19d41bd837a12c425088b8837b0034434814f095a12840a2814b0cce234c45b87db09961e940de88b5088222340f29015116611b480741e5916e21d4434805b18f6143c42385b3207e435c61241bd837a22cc6278441111906f639488751872223480a81e5105a449c423400d90d20ffc006882110ea0c5c3258c75038206f2214c05909ca140c6cb400d801a20e443a82a911e50ffe40888f8801b204447c8869001a192c300887510420c5c43a8015009a12b433388d30fb61f940e08c8d0df61d2419b833d1f8a0c7c18e84211751003643a800d062e2082006c64310d2003425888f91042199c3ed918b00b623b447185e71a3d)) (q (ReplayFast.packedGroup 6 0x2bbc22f81fb0f1619c431f893d0bde41ea22fc1fb14020e761ce89f308be074a2f7c1fb128239cc0a88efd0bdd2b4e5778ad30ce2397c83d4ad39b6a26be33e912887e73b2c4a184a907e62b6432586630fc21ec43ed867103f62b4c0fd87c7128226bc883891b189e110449c43f395b2192c33881fb07e63b9e6fb907a87e715dc5008c4f07e5397e2d48b02929319c472f48ff91fe252488389449dbb0c4c562d19307a1250e76a81d50ce2192c3308ac51d963b7408484ad0076250c80a8a1120f6131457b4ee196c2080a4a1c64b1daa3b2c256866100762b1476e867112862b54268907a958b3b540ea864b0cc63b2c76e84ad02122bb43ed878b0ef219fc73c836b158a172c76fc4db0316054420783d51f6e2bda562c67f0fb61de473c84db031605443c58ac516922b5276ec4a715c53b561668eca98bb022c62e4ecb94962c0a676cced156d3b264ec85af13c135566aa8b9e9d6b16b48944e9b87f613c274cc335018e175c2ea831f1d8108762b6821c935f19c431f88ff135e397c4d04e858a32082c1da854e9d0715dc01d484d82ba21348014811901e204408f4e7b804e21aa508c5ad0b4e2842514c443145128062d685ab14012b4e83d91870b5a28424a1c5a70b562b4a378cc670de234a44a144598b7213441b984589cc32d340068b9085b3114c32582d898b316b42d589ee95af0c5c18a8910927724ec56b42d98a3231641da854f05b21222572c317062a242249eca05127a2b9472fc5ad2305394e1a48a2c87ff19841ff4147822e051a712c0c91c4931ae3248c6a8513188c14445cd817e1732724c56d2121320e2b68c8296c314845b04d0180da3402723c63f1d3127ce22e89f298bb132c62e44b58c8212d2721c41d1f2d34d62678d3486bb16dc1ae421189aa0842720c4cb20f5048607081208c5318ec31447658ad61d921a3c671068d0a2633a82889c7f03148d440138336004a719cdf907863802711c3191475386e51b831515b52496492831913d925062c589409277281418c893c86ff24e41bf90bf085217d6501831912750dfe297867f062a0c5c48985f506fe244249ccdfd12720c645004dfd862a0c5c4874df799fa25346f9c3191429251e6f98a0f0632251a6f9c315062e24726f3c96d085225f26dac993062e2c0a6cbcfb11edd363e0fc90fa9b130b4c0044ca5967e2cdc7308b2895332e6c267897689873dac26184c9131d262e168898b0986133c4c2498b9b12262a496ca9909a613144964a99953213244944c77953a132c5574c699212133c4fb4ad795ae34a449e4c41a04a329426a8b6896bb2a9c83d4a6b862a29024cbc997063229aa591cefd17a925e62628b2292b7045c8b781fd18ed0b360fd82d085230994166425780ea371c14e901b04ad08768488c83052207dc10e46a798d213545ae46778d4e310433b48d991b225dc268896691b3134c26a8b4c8cef19dc33f86a711b2256a4b4c96912f1363655784cf126136262648bca92f32d3c26a89789abb06cc70f4d5b861a464c1964d5982ba00aa6aac5b516991b6e36d825d23253546186830f046a057c0594d178c9e0b52033c1db0582019a4dec90500ea26f2611cc23153923b668b88ec9a931eac7f84d479dc205341e948ed91da25ca633c8f918ce250a48dcd3d12360c544a24d3d862e0c6450643f387e6296e0218a5a9a773b6c2084d33952e13445514d2b9a5625f4268896c9a57134c620c4d516a52a6e6208a9b099e24a2691c6912111345e26984d112c533f618b831512451bc63788e1b15fd3366023802a995f02b41218cad864e0c32298c62f0a613296812898c9923324454684d51251324626984d1124d320e32c90c4914f46244538b9898f707047474b05960a16b45064c7783ee143a22fc45f0405285e63b8a170b56287263bc5ad0b722c5a634c985098e258a633c31914152d762648b5c88b311a422c4a1f98ce2cec2d68a1e98cf169c2d98a1c92d3134c268896888d318b42344c5586320c5c4d04c4d860a2062622c0ad064e2102620c4d31be5262e168898a9847131455547f3860a0c9c40281db0fe5305e349834d069e073c3284ba9828205141a74b61871a46325afc043008e06425a5c1d103210fce2fe83930a420fca599c39d23192c8e2688b60962b0c6c6e34b138ce2279249fcdd91b99084e83382129103090c14088808bdf281c18c893e8abf17a485e421b8cb617bc10d855e87e710441f98dd91e7d296e0468edb1e05295669d826892df090c140861c92bf0fcc6fe8410929f03fc101493783ee1bb248cc2fb0e720be247cc315062e2462479c5b70e1523c6014801d03fd23b626a8b4a91c70d3c8ac813105e92376160861c91b3131c4b748d38142434a45fc5bd0bce184a45dce6507a522de194832b0165121e45b8487166522e68b8895e916f121c2d58b14916b0c8c6268d448daf16e436b48b381e242c2456c323069d086610c905c915719c45fb48a7a312134c4c5489f8c9e42c244dc3171a5121ae2308830855b21ac15689529107201418643ff9136256459b8b430b5e2a2c32583ff0676220c83d84c1099e13545988b1b1f7217045258b3e91070ffc7468b251136256418c8a231686220c3ed87a51516192c59b83ff113e0c1416a864f22fe31c4293837b167e067c1f38b1a913f2d0c59b90491671) (ReplayFast.packedGroup 6 0x2e621f9c0050c9623a433f83f316ea058c33387db0f161de45ea80dd88aa337c0b78b4907ae12dc01c80dd03421a821f9c49917450eee33885ab09a22bd21dbc6710c9625045008ed5159e3b9a1bfc1d508750b661a48bf2800b0fcc1db83bb09d60b641bf800509a619fc280864b0cc61f943a487e10d5e1f6c3948923133623f47f982e11876207c74c400589d60eec1bf82d9000a192c1f986630fca1d243ed872904b725f45208baf0cf619fc17082a302e6096a1bfc2d907760edc00283490cf6198433b42d986fe13ac1dd83b7000a192c1f986630fb61de416c87b509b2172c47685ad0b4e18cc5248e7906d61a24739812502a20f544a148ed8ce2192c83d903f062e248a3dac64b0ce22de43da84ad11d90b661bf84eb07760edc00283f3095a0d2432586630fb21e0c3f087b10fb61de433887b511da16b42d58a17144e39e416c836b1ec6394a476c64b0cc61f6c3bc907b207e226c6fe890d216a244a3dad0f315ae41ea1bfc4eb0776192c1f9837f17e623b448b80050f6923b6338864b20f6292c47c437f876e0d241dd800506fe192c47488ec86ff13ac1dd83b7000a192c1f983490ce234fc1bf44eb83f60eec002864b09d61ed448bc4d311d2264a3dac64b11d22e8a275c3bb076e13ac1a487b50b52169c5fd47b58c96198c3ed86710f6913ae1dd83b7000a192c1f986630fb619c427586e50f6b41ec7598db489d713ac2e4864b0cc61f6c3da87790ce218fc48b8151061e0c4c18d822d12c60c5c8c5889b115216a40b2900d16a9258e34885f711d2258c4c28d791c75245e32586630fb61e2c338863f122e0c5c8c5889b0b522dd248bc8e912c62d244c244eb8c9619c4788907b062e23a44b943bb876e00141f981d509b604240c5815109d6405488f8349122e07dc1dd894307aa262e2e584db109a0e348cd43bb876e042427581d51f5a0d2480a80730c960fcc33187db0e5219ec4c584c50776295a4c5c67b09d60edc0ea8109069240547d68073000a192c1f986630fb61ca41dd8a409287192c33187db0f1619c44a18fb714a640fc52b49438c9618cc535907a922f0edc0ea810909d60d2488f901507e6001432586630fca1d240ec84fd061a0c6c48b8943098a293c6e389cc928728dc6e389c2922f2fcc338903f14cd13ae1db84eb03aa04247d681fb03fa211604880a31f92210e19c830c89d70edc0ea810909b6062c0a880050c96198c3ed878b11d22dd45ea8b4917450ede1f980051086250c1db8983131607ec32586630fb618fc520897d12922e721dbc3f3000a210c4a1898b03f60fd432586630fb61de43388df720f6461c2d68a411ce605444228e79201a0edc01c891f09d6418a422c64b0cc61f8c3cf87db0df621144898a4310fa07042828b8f01ea42ec63a8849884202ec18f8916876f192c338907b0b5a14bc1fa86630fb21e0c3f087b10e361f6c3bc8e79201a0dac01c8f63124613ac4d18a590a32082c16c8e1d0a9e08a415383b706e113ae1fa864b0cc61f8c3cf87db0f161bec0e085051dfa2e3c85d8c7509d613b405d831d10921fe24c5c98b135e192c3388a4b11f22ba483d49af8c9626ba4c5c64b131626be47488a69317192c4748ba3177a192c33187db0ef239e41b58be50c96198c3ed878b17aa3efc710815107aa0c4c4bcc2610821250e421890b05a1245601d83930aee351a485c08b09c207e475e81f51021210e1f98005108624540fd89610c96198c3ed878b0ce2242c49dd08b20f5245616881fb108700141f986710c96245469f82d112c20dfe421837f20f5245648a800507e6250c4b0867112f224ec57a4979862e264a4a1c005122a258432583f30ce216a483d83171bcd245608480050c96198c3ed878b11d224540a8830f20060c4c130801e922b24544a1484d90262134015494397322d9c5a48bca922b2c8c5de4005894e0012421cd3f11f241ea002c111000a0e741f9864b0cc61f6c3c58005059a24540fd87e30f3e1bec3388e7302a23c8483d85ad0b56233c4878a27108607045c7850510fa42ec01a80bd09d613b448bc31d0ff124560fd890b862e0c5448989171ce6054477e8914800b250c525897915d20fcc00289431216292c4bc8671131526b658a830c9317262c57a49799496192c331811113e61374233878908f204f40fa847301de05445de87db0f162c8c8aa4943800a0fcc485893d8c9619c45258f3320f624ee2d58b7492170c5c4d78992800b00140a382d0800b0b44254864b11d200145de48ff83f2143a002c4df0222192c33187db0f1611e41b58e3709be044423c8661228e3f346c781510cbe2c8c002485f8b56312222fc979169e131c5c943f38c96250c1f98ecb08be129c33886630fb607ec508894d15c637cc69445ef91fe284433885ef1a521f1c62a91071a7917be5708add220e26b222fc64b08be0fcc76584ad0cc61f6c4a185ef1ec60dac5718aed0ef2217c4a645ef8c96198c3ed8671129a07ec2f78a050b5a24ea2f7c64b0cc61f643c187e10f6219c42f784d3121641ec24882d91235242e2d68b0505b227fa22fcecb0b8a401c1f9440187ae10021f9c3f3128619c4325863f0cc61f6c3f087d90f621e0c765845f15b2250449e8df720f616b4508890b140627fc35882d906d63d8c582494183f63b2a2f7cac315ba3a144d6445f8222))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d407784d90c96096c33187db0f1601ec00281d50212062c88f815103ee29bc18a8bad20b22bd44c5885914a5063e07a834901dd03d603d908b00f6001407a89470c96198c3ee863f20b21c2a07ac0ef00f610ea077c127000a03bc07a8c4102ea05a654c84cb09a6263207ac07b000a03bc4a3812702d2096c5f581750c96198c3f287490fb61bec1fa818f1ce6054407a8257133207045c7824f0679095e32586630fca1d2457a86731332070474789ce81eb192c33187e50e921f8c3cf87db0df6213c48e81c110fa14145c7833d115203d4424418f92ee28ec63d89c482eb04441ce41698c9600140b486630fca1d243ed86fb01de01ec0c788cf1ce605440ba891d145e0ff45c741758b7205d44b3418f8c9600140b486630fca1d243ed872900f603bc4a38a6f031e26344ea825716d1063e32586630fca1d243ed86fb1ce626640a8817583822e3c74789bc82d303bc002807b141e05a44a3864b15e641ea093c07b000a049c0c7894702ea264415784c917a50abe15788ab15e905d603d8005031e049c12d89470c96198c3f287490fb61ca4157817505b2129c1db8dc7053a2e321dbc90509a6271216cc91d09922942157c2d91a7d063e093864b04b6198c3f2874900f600140ea81091f5a063c53089d9141226b20c7c07b03b1049e325825b0cc61f943a4807b000a03bc093899114c22f8c0e08e8f13b105d6325906c824f251c32586630fb6049c5e6906a824f16dc53740ef80f60b4205dc6630fb61f743d284b480f707ec0c78127000a01ec12d84a713322eb45fb84d3062e0d2432586630fb630242d7906a80f7096c002818f024e03bc4cc807b09a6133c5cd407b97d60c5c32586630fca1d243ed86fb03823f1419e88a906360c74187815102ea2e3c01a807b0c020aa44ec8ec920d501ee1fa8245017601ec36487330d82198c3f0871b055e2eb464680e900a6013c11440ef83f2001412d818f024e091408884990f1227cc0fa850f027a05340778151076e2fac18b864b0cc61f8c3cf87db0df60fd40e08b8f0a0a21f44548035017a0c7c18e842122e61fe21dbc98d12fe3efc4c3418f83f6063c0028b7c831f100c0028b7d031e0014093864b0cc61f6c1db8487062e236457a862b0f4a2fdc1598bac890f1e944b3899112ee0fce2da8894876f0edc25381fb07e6100c5be43f3862e192c33187db07e62da45b784cf20d50fce18b864b0cc61f6c3ee863f09aa00348358bd2876f192c33187db0f4a259c0fd89910b6a14dc1ba84a912a9063e0fd818f000a2b4457f864b094e0eda0c7c00515a2063c57f41a3a1ca1f6a0c7c0050c962bec3f48adf0b6a198c3ed87a50a6e0dd42548ac6824f042409381f503f21384045818f02ba2042093c00516fa192c33187db024e00143bc8661034616c41f983bb18110fce2da85a50dca401c2568d55090e43d45e941a383f6192c3318127000a129c5d687db0f4a22545fb412783f600145be81a30932001432586630fb61e940938be3173616d41bd84f2824f001409385b517ed049e0d180050c9617bc24c864b0cc61f6c3d28b9f093207e40fa900f024e39ec5d241a383f600145be864b0cc61f6c3bc83f3000a207c5dc81a317c5207e32585ef8fd22fda1f9c1fb0c96198c3ed878b0f4a00141f98b9b169a2e1c6aa8b9f172238841fb853689e714dc5f143f389be042c0028b7d080611e41b5864b0cc61f6c3d2853717ed0ede2148ade84b72c2c002c64b0ce200142f786630fb613cc1db849907e6096c40f85a7113633f457a8845898a262240fc0050bde13cc1db849907e6096c32586630fb619c44cd8feb1135096e32586630fca1d243ed87290ce22b5c319825b15e90fce002849f05a20ede0fd83b709e6192c2f786630fb60fcc474881f0b4e31ca40fc6711136264a350c0f500f50fce002864b0cc61f6c3d2849907e50ede1db84f30b9e19841bf888c89e713cc1db864b0bde001433886a1103e127c42289831bee41ec2d68a5f0c9619c483d85ad0cc61f943a487e30f3e1f6c37d83f51ce6054449181c10a0a21f45c78337034e03d405e831d10ae4672422c6a1093e1264325867115ae2e74422907b0b5a2902422c4cf12f9207e0fd84f28d43171c0fd8eba89e717bc00284f30f6a127c35085a915d11a8624c8671149623e44538af489e70edc1a48005076e17bc48582450c96198c3f287490fc61e7c3ed86fb07ea11ec350881f0cfa16a44c98be51f8a07042828337067a069c4ee88db06360c7415380e908421b4c18786c10f2a0544279887d171e43dc01c807a903f1a8432586630fb619c444d881f1c82263a40fca4b1b691a8624c86a10b522e8a350c4990ce21a8418b8c8915e91a8624c897c8bdf207c3508941000a1264422864b0cc61f6c3f087b10bde23b632c851d182a18f42308202908b207c4a08005076e192c24c834915b219c46fb907b0b5a285240fc941000a1ed624f82d08de3134c87146a1800a1a844a084990ce2192c33187db14961bc456d46a192820764581467798ca38da275c45518b910ee0ea81091f5a010c42243f398e22e8a1ddc4ad00750ede002849f000a19c432583b7077637dc24c896112750eee16883b783f60eec49e83bb076e0c5c5258992877707ec002849907e60eec32588e916e90eee338864b0b560eec57a84cd11d2) (ReplayFast.packedGroup 6 0x340405c885d06e102e66af8d9b1a26353c05c44cb89962a223cccdbd1b8241446dd440385aa0504375856b080619fa375c04d0b0e160418385250ca60b548c28c63195a333a372cccb0786334a364c1bf0b391a867b886a30d1f0d942a8467f860e1a3c1a943519dda40ac1a841b384c20c4a026cee9028201343498305069e19fc0d983d08cff0134182880b1ce519de0238e630c7a1fec29081fe8ccb02dc05f8d028cab150c27540b981723afa25ac4e31fb910ee6228872876f0504748404d809a0c141db8e5111110ede02684b3031f0c1421d4127876e314207acfe520f50136182818f096a0dac025812701ea13ac0fb865512aa2cec5938b21136e287450f84d3103239e4150831916c21df458b872d009919561828127055d13ae3cc83aa81eb12d40fd83a501ea3d6425940f5831e03d2093c4b5031e0cbc2a19163024d12d625a818f167e0b6618282d8896b0c1425a866109d6458a2f7c13505f5175e7518ea5069912d60c7832f024d063e0c784b5060a19842ccce510b3117561828599911212ca25ac4b503f60c140c78661096622240548285058e0b5473880a109e70f44189438d871a382a275c4b301520b5407f81fb11120a1416380a11ce215047778fb8899705dc5428a8720dd12d60c79163060a198425988891db60b5402384b503fe00a41d582c9194912d6182866109661a548b182451c620e9465d8df91a360b641fd8efe890f09745ad446b90520d7c0fb83aa88771a3c6739070880b2cb467f8b30880716040fb81fd10323b6c25785410a76150c33590090c7a138c1b28410876f0f241e38dc8800700c40178002873b32a41e18caa871b19545a141c9817e072216cccbb079237e2166c47f1c050abe65d83c71c0108861108bec8203040416a425b937e0f5c4e8418f831e12bc5a28305111212bc12d82af052a029c67d8bb1133a2f2416a80f103f6114c235877d0e5a169c5c18a7506320132157cbb1133a134c76b886317f9096e2578c0c831f063c5a290cf17dd08861108bde831f1a3c1828e9101fe05045d48353064e05842fb417790fe437c63041698c821662093c1270962302a093cb0b181603d674684a30d1e0c1407a84af05aa05040a1813517520d4c1428c09167e049c0fd82c711a6002a093c4af024d03d659f80f5095e3024093c1690946110c5dc8b9b17c616bc1bb862111a103d6335868f0ad6049c07a8b3e824f0c148a181f7026a2ea46a082fa81eb3a442b5868f060a05041a9879d0946049c55d8bc117fe03d44f04127895e049c22189d4824f1a3c182814106a615ac3ce84af09462f142218be7156603d61da820b1b7903be4be84c9172d037648884d5144901ee48184c91395001603d8005157901ee06e849f00f603bc002892d024d01ee093800500f61314556407b824e01ec06e86690fca1d243f086af0fb61ca40fd816302ee03bc280800514f22a8407a89f082ef049c077807b01ba001433084ad007624b2093c12700f619c400281fb031e05dc4fd8b5c82ef001406e807b01de049c0fd8349031e19c462c817710de29ec4958c49151d05de3388a79151a217c494412781de01ec06e8671000a19840ea84db0212062c0c884ad02a200ec0fd89fb190219a43ed81fd02ba1e2c0fb8203024e172c4c5838d07aa05dc76f8fb7062a27d20bbd12514f1049e04880a30486210a07ac67f1fe60a8c61d82e1066a175c2ea80c70332219c760407b81ba001403d84a71846001406e807b094e24b40ec837f1a6501ee002807b21c62ada03dc00501ba03bc03d8177000a0374077807b024e096a03dc07b01ea2a8a03dcab700f6096e5418257862e24d203dc1d509b6042403d818b0c4e2a8c0a88a970dd61e8c7448e2b04ed05de53f8317062a24c41bf89f8824f0dfc0ec407b8a2e01ec71c40f599da2adc1bd8a9681df129c06ec0f501de03740028175059a2a6a07ac00501ba03bc07a82d11b1a3ad463440f5898219a407a87db0222051c3d28d8d10120dac23c40f58cf644a463b40ef800a037407781fb01ea05d41fa86710cc219a464087db0fc61f942d689fb0df61e7c3a489f113da20f441f89f7122a24244cf81c10a0a0cf419b8421034e032414c831b0f421b040938151061d049e0e0887d0d4205da077c0ef000a19c464085a9156d03be06e800501ea03bc33487db0f4a049c6388aae824f19a43ed87a5024e095c54183171d6624c212bc5cf18ba13ac31386771555049e6388a9c81eb0b440c740ef81ba126433e814701dd037600280f5024e0374002867103f63164640412781ba001416681fb031d037600280dd01eb2a4455440dd8ce2001403d8c8101ba001407a8126831f2b944924127824e0c5c4978927126203ec494412794fa29dc53f80fb14f103d606e800500f61264077c00501de0c5c4958e45126103be85f8ad281bb0b4400280ef02c619a43ed87a50ef21e2c06e8eb3152903766388a9d01ba2aaa077c10909be11e41b58499000a2a9c71b8ab680f716a42d58a94800b01ec09380ef02ea00145e140ef80f603bc002864b0c7e198c3ee84a70cf619fc3328e6080f701ec002825b031e03d44a38a6f058a3fac32586630fca1d243f086af0fba18fc3858bd9162623ac47782e118760a8c6e3842306360c748b4830d0e8210142f2820b184903d60c7812701ea)) (q (ReplayFast.packedGroup 6 0x207e07f8cd884ab0a8412a46c98b661b222c6c58d18e1202e1899193108d0e6628490f0870f045c23c8399070e2182148c04305211ffe6978b7a8ff70f5c41747eb8542284a3f4c29d19b91ebe2e482b70c31026e182809a8f3b199c3d791068f330f04026475b8b6a2d3a375c1f7104a3522370c3b50e2502e61cf80b88d930a843aa439d88060e72350c23d1db90d9e7c18b4483e30d9c0f846958c823b4230fc3d70c3d19fe2ce859f0a560faa33bcc630055193e04680cf0be118e6172859c8bab468c2ea40ef81de134c422461b896e3eec22a8b848beb179c2928cd48be3430475c45d596ea16e453343b78ce62f821a7c34f14260d3c1db459b990a16661e48cb6848702b412191928acb2cf458c83d71655158e1bd87ff0565158626d884c8abb198c3ed907b1e1216bc53944f99f92356a235c0890055039e0738a710b5e2992230c3850b822d1a1c1c0b11929024e29380930ab90d161a2838317f110be5d788e71759103e3398b96876f0c5c490438d8ce62ab21c1c5af0b6a2dfa1b3c36717420dcc1bb8b7286cf0dd41bb8b5086a72b5c2fa434f86320c544a543458b6216bc5b942c78c823a02160cefb17a90ae60d28d7c856b0f9c7c5425f885e167a103c975063228e20f6c1ed0b6616c42d78a2a83db07b453185b916e107b62da85b71461063e193830e81cf16cc2db8bf880af2fbc5f084e7179101361828ead0af2015c24f804c80af0134251805701ce07d402691571faa44dc12f40e7809a015c7ea8057009a455c1238f4d04b1015e18280e70d261664182805705a904862a1858280af3a34073812100ae03fc18282bd0582011c76d818f03ee2064770860d06da0d3a0c7c5c70d26160c27e84eb0c261044218888281cf0c148a2830505aa015c2c2812101ce03fc77040e79d1a015c2c2812101ce063c1d582c9058d063e2c2879b060a063c72a82af076d063e47885cf0c6e0ad412e801111e2097456285f681cf0c1474680570b0a03fc3cd8121009a1564073864f031e395416483b6831f3b6c85c8411187a13e42e0820681cf1564230861b028234ec1a98685031d015e026865902420c1415c869300ae0b5402385d701ce00940f686390ac618342f6809a8573013432c830505aa011c07381f703da0ae2073c0e701fe20c20c7ce630cee20b431e87fb0b9e0d9c2074121824201340c78fd485b308341c6418f809a04848ab9143226e096407f81e90055048602684a3060a0b541a282d902423a3418280470b0a03fc1c181fb217213e40c7846b100615941c6418f87061614443818e87070e941c142d9860a0b5402682d90a3a011c0fb84ca85b301347468345052a048418285871d46232416c8d170ac10b661d282d8868b0c141a282d48acb1614157434582420d1418285850f36395415789ba868b048402680ff021a196422388310996159415cc1e9192d04862cd869302423a3415c82bd09c640044204121860a166c2f880af05aa011c09080ff068a17541e881bf0bed0d16182859b0be20b540908345086a1834279c13500150486182859b0be202bc16a80471d1a03fc23584f305820af473881210e9918e632c84470acd17c62cd82c1060a201460b45d5815e10cc1e8904b0bed166e18286930b33352c1a9459588b623821aec07506b9158619d83ff166a255c58c8a210c821b5a29dc31900ea3e0212dc25b13c50c9629d83c9064914ee65f83c71c19132e60a886b0055100e1e483c71bd10e0e2c182c907fe0e0a1f4c5251ec10ede1ff89b8809b15e4026438396822c642208b2e86cb00ec1d2404d9d1a01321a8c5e70ac214e21a7ce6f195e0f42192c3c319810b1e1ff8b44815302a464940e38fd60f2407141ab8486028c05680b11041063e164838c81c70f0c63640938c720da2026c04d031e0c142cc404d8126038c77480ff021a01342de81ab03b6073c17582e5040f1b2427e81bf1dc2209a0d5c0930d260c141a780e3009a06ac2f487f2835716f430940e3809a024c07183050d2616f40d581db039e0b5402380ff02420d3410385830a760b942ce8bb50dc1081e2de85e70829048618285bd057a183436481eb09fa1d6c090881883570c1434985bd1dd2202c1a9834f008e03fc30686c903d613f440c87f302430fa440140e3876e15d418285bd0cfe3ba4405860d008e03fc05cc4fd0d9102a61e38dbc8127024c1828d4a812704842ea804d060a0b5402380ff037e024c0d581fb0b7e221c101846b1ee208fc05c82c70152028407184b31f7206c6283800a8357013418282d5230a32b42794121860a024c84e8595064a19fc02682d5008e03fc0df80b9230a0c9c27940118022167205cc1fb0b7e221c163846b014a0a3a049c3050806161437585410a7607f40fb804d10321a8411f809303b6073c05985f107d2166a054c2d5204238b46a24093809a1bac201858503fa07dc40c86a105aa15242a0853b0a8607ec29784b3026a140484c8695111202a47dc8507012622b41a881b10616130405a8177137602e461f8cb3035632d205cc32f0a920d540bb82d501e21e6405c855106d20f54545820706ca00cc03086b70d761d3c1c181211b3e30644a94121a0a235ec68a8d611b3a059c09043659abe344c6fd8df51a9e01ac72d40b98f320d540bb917308a20d94265820701720dc620e8fa08173) (ReplayFast.packedGroup 6 0xa9c1768c9d0cc61f6439a87e10f621f6c3c587e50372001403182a7069217041f484c3047a3f9c21d81510bd6167c25483d50942444c69a89891f7e26022aec31b1f95130e261878b193a018c0dc80050b822c1c4da8a8315ee082c39e85d11f9608f47f3831b0b3e054416f83d518fd0fa633081b9000a0a9c29785831f9610ec1c186db0bd60a92153c0630372001429783e9054e33ac342855c854f06e464e86630fb61e94153867d201e246a153c8bf193a198c3f287490fc21ec43ed87a50c0206e40028589098619d4311867b14be29a44d4892310ae216c105873d0382303c454833d08560c7c13f82a71e39188e58387c91429157640584fd1412012c89e43e983720014031862310f60f541a48df7037200142ae84c30cc61f6c3f287790f161d2433d8a5f1446295c4d48e21222a29341f4883e8cf716dc8354675871a3c244fe4623993a198c3ed87a50ef21f843d888bf0c461f943a486750cf620bc534467b8ef206e433d8a2314ae26a488a87c3119e20fa33dc7a50f9119d664e86630fb61e943bc87e10f6219d4311cc9d0372188c46c88950cf5236650389ff141a268488a87c31406233e24c8a4c917f0d2403148958f92246a417c99513be31ec5f4467b8b6e1f24144894521362be233ac9fd193a198c3f287490fb61e944d587c91d1e24cc0e08ab08c472a043e489ec887708f46ad425784820c320dcc04d0372189c3258aa7092e24b48518aa2837323a474686630fb61de40dc8bad0c462f720dcc6630fb61e9412b8063037219f40ee85130a6506e633187db121e06e421d87790b5e2ebc5ef862398de337a0dcc2570d260af445181b90bf5157631286230c9627f455a8935120616dc26782c68a9b0ac4222c4c3229110ee144907b130625f484d8b9c856319d433d855c84af14bc47e843a83bb08f47e58d6d203a201203dc07b099e24020dcc5e90135018e297844503f2095c0ee8063000a2db454b896d15aa070418b88a906362252031c52f04ae018c33e81b9152e44b45be41b980c619f46f6852f088a095c4908b7680c714bc0ee88eb0a5e095c2d48b7d0b5e16a4297804d065e1114122825713822a5c43e864b0372198c5bb87e10416145438d87b10a9a089c1148c0f04e6030421585e100c60ac2222c52f04ae077441784451272468c475482f8a5e34fc79088d922911116746852f088a095c144882f117d219e467804c905f01340f68693105d111612b88671d1a1112433c67d1bda219a222cc9d04ae07745b691a3088a2d4a473c23d223a17cc6ad425783ba095c00285b51bda239c489891d12431494488491d960e0c5c4ca49138b6a23ae790914891cf077412b85b51e42179e6fb914884af077412b8e8d0b6a244c31286630fb61e9429b837b175e11045ce425784ae179c47388eb0099239e2da8ded193a239c60049138b6a0df22f3c04d0372327448941b98bce06e212bc2570875245e2f68d1e84af01342da85fb0982233c6f6914914d20c644ca41ef860a46120eec1dd122e095c144866115aa2a5c4b689c1170221f43258317055241ec1778ded0eaa34ac1008b770ba212940f74917923a077412b80050b86401c3488a9713822d945a9864b0cc61f6c3f087790e361ec488a8b1b105e2ddc48b8f0b1c3924760ee825712720a248d18a9712da2bd42648b6483bb077448e8257152e192c71c85130a2e24445be41dd83ba21f248ece8d03ba07b412b8289117f2a5c4b68d2b146a192c18c907a90cf28b418c896483bb0774433804d04ae23f446c9149094a22fa46cc96d063228d245fcc9114962362433c04d04ae22fc43388a30ae2174464e86630fc21ec448bca9716ee1cf44e048bf91fa34fa12bc90f117e16d412b84a507fe0dd429b87a90fc2198c21f87b884af16d46959149122a0dec29b87a90fc2198c66d864b04ad24564be831715c522fe48788bf000a2454489c91300ed245600282ed1939244e2898910917f243c00285bd200e243c6958df7117d21be14a886e922308f47f388732326009c0b0490f895a0132486c67313a524267118976920b0b548c28edc920724d418c89fc91fb0c1447cd185101523ae2b882ea91cf145c03b48cf8ae20d42421c3d5045a1682237c37b08dd1d1631f87430e8a210c3e048c980ea429245fc5b5229122b6292901e915713548a440bb8c7e02ec31286231da10a2e2de80ad051618e242ec37b10b9229e1bb8fe281bb037426884d3121d22560fd8ec48beb15c42fa42b58a560ad200ac7ad00291bf618b86fc8df3132437c4889818e392a43fc3591c8521f62da85af170121ce0cf8d6d07d521be182888890d7170c11e8fa9232621d40084867857a3a2a431c37b06ea2c9242fc63f10be1f022d8c2c9029a38ca1b9c4d106e621720ebc5b1146904b609681d690c302f474a455f8a3e16fc2d0855f0d45217e3398a5690bb18fc23487db0cc6188c87744698ef211a2427d0171a8a419c62582f48b6316e42d88a7287370e6c1c4881290930904082484597be05bc5d748438c463ef2234c4690f81210614282ca83231a240c881d50d2d1e763ce89fc907f2b8c520897d18f62e7241ec96d0b72248a418c5bd0bce15c408e482f8ae222fa3f5c7eb134d20b617d8827826a42c2412c5c50aee20aa118ced90461208618b8cc88fd73aa45868ea90fd5))) (q (q (ReplayFast.packedGroup 6 0xd6c1ef85890de6459c2808e568d9b034c6d980d11b16032c683806b016a1b1c6d8826d02771b3c0cb813b1aa500d60688d8b033600d2363c5971002154486041c587ea0fe46df816b86be3d52024c03f01be0fe46df835f0091037e16e81431a5900d601f80cb1a0e01ac0688d8b01a636cc20f8055016a00d46df835f028604ec6968d5302d6036c02486c50d821b1c3738e3f0e0e1b3406f8db9038a0b5c61b8dc08093150c02440358196341c1fc80d11b16050c09d8d2d1aa605ac01a82dd01b63aba489c24504920a346d843a992e2324a024c3a900920fd416e8d2c9207107c06184490ee21d5c35c9028916b1a2c84947df85421f7a2b9c3070ae6013244ac5b31a4e406c71a447989be045c23c48818aee1a6c2af888690cb1bcc432859e90c705740d98ebc846b08d413443119aa202cc0b083109023173c1ca8810907f10ec7e58293112d1f0e00f85388f1302fc76042cd9c120b346b34787989e314a3a6c43f14691cf62a183a48273155c09c470d8d7225c20d7d085035d05666838d15187e056468946df86460bf439e469985fa01a43e14677804e00a475d88b48c9b013400245d58b66442a2bdc309228d15ae09a82d48a130c243c443db8ca615aa1d7cb290c9a2ce459b8b3f168a145434c437d8ade0eba11dc3010a4a196c16a823b06d2011c33b43658a56227a1a1c895160226c41508a0a85830b0433142c9864a0e740a583310b350b063238b388007000c0304065817e0192152c5770b8a394430c42878b8a1a2c2ba870c82071a0c143403d807a01a402cc46d000900f629c823d003d00b62b883430cb60d4200fc1eb005a007c2e384eb09fa17f42bb851f1101007e15282d100b213f40218047230a00f40c4830f003e0d0417f9002807b0164016803d054a0b448c284fd003a006416084c109be15e4250857b02a215c423280690cbe18f42898103107e2ff41408c9d0cd21f6c3c585d520f6386c5788bb30971040e08180570baa0df2081c5d506fa14cc1db8b9502050b060a58b5e85030b045de4103858e1e8c86c83da807b016427e803d00960f4c01640598b8a3044016857705a2221c0f5839b05a200b42bb85c503d6221c3d58389061601642f481030d0a187414886df02260622081c577110e040c3d540598c261a14081402d9d2600ec27e80431d260a0416882c9007613f402380590b0623c48c2852510f601341f58dd9176a052c01642c985020b442de82c909d613f2164ce9300750a06749803b09b60a0202cc059054b136c3489089050313f40ea8b5e83a3056c28484fc80b3016474985c703d62204275869b09f901660f5888100b217ac14082a480b307ac44080590d0a3a4c01d84fd16be1a4c74382a50bd2074202cce9305a244c402c85bd06ca221c3a69185007a013430e8e87059212cc09e847b10c6369c6b58ccd0b9a384a21bc5171c561e343d38786871b0e4c28f85fd189e172c1478f71014a0e342088043086d24061fd8e4f00a11556728838903d6207c2aa48fd883a0fdc3f8426784ce0b12475c0b11e5123661a488ce90c72cdc4318b1a919f185c1f548cd861a0a146ad42cb81aa0b2a45fc4d91da522d612181611cdd22a62e58e2e914322841e38c7c885b013c02a8cb4885710b42158dfe8cdf19bc21e843f14b919be5148a30825b0b5402381f7025a20322b5c56b0cdd225644a829d1d2d22564d282a313b5217e5648b1910bb255c510829d0dad148633e82d4825b18ec290865d025a00aa372c6e5078e0f24708484f84ba0042419c54d106520fe3398bd4842707a4109482f870a1042409c3d50bfd1f0e191873d909e196c45a467d8cae368c09a89188cf712c402646758c2e0fc231cc1150209188e5c1837b1761130e431911a823f117408f436786ce30120b2c1651df9105e43a902c820316f431c40b983ea02e408043e9870a0ad41f38978871716bc26883e8847308e418643698b8635cc7d7423785ca228a08fc38b07ce0da205cc4dd056a0e2c1f38261082d022e03180b90116130c270846d000a047c1f283e7046e0adc3114237823e0f9c1f2808b09c242a411b862383ea044c5a540b9898611b400285c100c614bc275917b017217ac6ad45b18b823e442a6825681fb138407e454d8b820e2c5a344eb89c2021c466439589c2021c1ca44c380c613ac1bf84c289d7130c256852f0cc2161c1ff84a700c607542d8912109d5130e23680050b82018c330888c85630f9c01540fda24203f4158446d8af2018a1f4c46d10b903f60ae80fd03150e362e083e523350ae62be82c883cb143c0f2419d833a0ae46a1419d833a06846b142b186da40b4120802a854f0aec402425784ae204a0dcc5b7058d018e0dc82a7000a14bc03188e71bee202c11683e9071a192c33182b10fb6188c2a684a701dd0e363208abf135624d41c68aad13fa16bc15484c91c690fa60dc8063000a239c6fb8af70ce60a9c0dc8a830c96130a031c2a70cc2018c0dc80050b82327433a86970d120fa42a6cdf70a9919d60dc82a7193a198c3ed878b00c600142e086751f9608f47f383831e4a40b40a8859f0a260f5471c84a70b5e2ebc7db8bde8ceb06e41538c9d0cc61f6c6fb82b1094e03bc311c67b10bd130e587894d15ee16bc264907a87d33f2c11e843b07063c942cf8285081234e2153c1b9000a) (ReplayFast.packedGroup 6 0x1bbc0a940338286058c40b8c92805f031c01789710d6e1b0c03c903907ea0112018cdbd006a00c41e58dc2806304d46a981411b16050c64985cd08fe370420f80c7006a12841e08001184e30a46dd803322fa0d5c7d586b50d6e1afc35c86e30d861dd40188d0700be35d40c081b5043e3a9c7ab804080bf173423e8483032e013c063806d01c23d9c34e82cf0a361f4c31a87371e3e0b7a024c00107ea01041fd8d06806b044401a81411b1604d46a98143192612cc6de85cd08fe46546e0403f8b8a15d46b783ad0d1610cc1ed8dcc806b36f423d81431926050409a813b1b15004e0a18c92800f10746df4001800236f40098d07000e00fc6dd83fb01a2362c0698db3006a01246e2805f17b5012602a841f07f601246dc8035016a1bcc5c5850108f6112472681ba809303446c580d31b6601ac71f86c101bd00fe0098d070002012400380131a0e36f400080a5014200fc0688d8b083e00d405a88d30a02112402fc76f0d86037a01fc3cd007e1234245863d0a7a3ddc24a84fa800f004c6de8001014a02840038d8b0a1613ea003cd071926107c01a80b518520d540aa86c50ee200c46dd8007089201261fa83f9008b45946df403192e21adc3a786b50ea600bc20f83fb102e3e940dd82dd089603dc0b881730b6602aa009c001006a02d40658c93002636ec022804900c200c46e18d2d079611dc39e80830ca901260008dbd0196324c0668d8b02aa004c6dd80cf1b66107c01a80b5014a1ad435e86bf0e661dd4024844b089e0fd4280805f1caa1fb47d18db882ab11ec247813b8b9a354a02fc5010ea601141e5803502d636fc469847b102901263a98001019603340098dbb1b16033c6d98c931b7a107c02a80350c02180c6e28dc3079601246dc8f730a92154479184731ffa36fa024c31b066238fc1a5886c802703346c580cf1b66032c6498dbd083e015401a80b5014a028c01980131f5601842a486b50d7e1ae43a58775009218043018dc51ee617e46dc85890332469c5368db10b2e36fa024c753037611ec0668d8b019e36cc20f8055006a02d40aa844f1b7e140410f8d7500da065402f8cf91b8a1b1c6d8401381960dac067803507a639544dd40078a02234a000c0011b7a028405180a51b82140c6c586d91a0e001c6df813b000e36fc05080a3014a140c6c586d91a0e034464980d51b6610840098245049236c41468fc91b8a162413986030fea3c5c3b940138142028c05285031b161b6468380d1192600bc02780d51b66108401a80b50f9e1b1436587570d721dd40e288d70896180414d87f909da06ec1de8dbb0a92150c1e58580800f140c6c580d51b66028405180a50db2341c0688c93084200d41ad83f9000e368436286c10eae1d2c40a84e707b9001e1fc8035016a028c12282491b623f242c483df0ec61d2c35c876d11ae0a8422540019b82108401a8dbd0002341c0098d8b01a203546498db3005e001c6df83f90092218414b8878800f034464980d51b66001c2108035016a09b4224876f0d86244c3e7426d814a04ee1fa83fb027501f60988d52802701ac02a8421006a02d40cd807d00261b443b683550892324c1fa83f907f636fc6dd803f1b860f3c0b5407d800e10841d48c9301a636cc138826d1b7236c41f6876f0ec21b0c03e8dbf06b60fe42a5838080fb02d4051859708263f24122830b0d9a01f2209c3f507f634dc1af8dba87db00d405a8449089e0fd41fc86011b86104c6df43a9884200d405a80a506aa1dc422483f507f20fec6df813ba17a36ea003c421006a02d46e280071b66034c649813b1b7e0fe41f68448827737140038db301a6324c06a8d8b00aa00d409d83a90fde0fb61aa87708753001c6d980d31926108401a80b5014a17644808dbb06aa1dc422483f521790d5601a870c8277324c6c5806b006a004c35a8970800f01ac02a803504e6180c71288890ee2362c35c80d1075100066de80551b8200d406780cd1b66362c0008dbf00e2001c6e282730c062222003cdbf06b603346c580cf1b66032c64980551b8200d42e8813b000e36ea09dc03311fa0fdc3b8876f1a0a1d443b0826d0275001e6df8071019a362c0cd80cf1b66032c6498055006a0d546d8826d0d56001c4444355808a098427e85431b85001e2a48601219900060668d8b0336033c6d98055084200d405a80010d6a1afc35c87530eea33e41f684491c4a36c41aa83f51a6e3712000c0cd1b16066c0678db300aa108401a80b5000211242278e2507ea18046e18dc5082636c467c80070eae0fb2209cd370d1e1c0a003c0cd1b16032c6498035000e104a1f6c035019e36cc7128dc5084202d422786010196324c3ea8549219900060668d8b0196324c01a80b50ee21d5c00080cf1b66032c64980a504e609b46e28db10b2e1b3c1f683550faa152423a46cf819e36cc1368db104e63714041828c8d9b059c6ba4381861635d20e2cd6911ad04ee536858d0701000602787710eda1ae4009800100c10126649802f009e36cc0358421006a02d41fc8861089209243b68db11a1603a46ba830b1b7100d61e080b5015236f406980cb01a2015420f83c31b66341c6c58dbb1b8601ac02486c3006a3714139813a806b034c6d98055083e03446c580cb1a0e01ac02486c11c7e36e436587750e961b0c01f80b5038a00d46e086cd1b7e)) (q (ReplayFast.packedGroup 6 0x514112826f041631b48a88c5a808302d40658099009e183401b8691007e171400e81230c02140466880410a86383a027c0990ad202ac01f80b5003a171434886010a02144430c906500ba014c054804f012a003c70b8ff900823842054cdcb018601047fc8dc8809f02a42a18501009e369406180408153121c240404f817e013c28080410a02383c1f883ef090e0a4401380af1a3a33dc8b88ec102ce3602029c05d007e02642b486910b8a186483280cb015602d400e86010a02321c6698cd719a232640078ff9018e014c13e84870522331c6218cf71d35017601f80990ad21a442e2861920ca02d405590b301961804280807100ba321c6698cd71932003c063805304fa13c41fc83f71886331c0678f3480bb007401f80990aea001c2568565019602ac02e85430dc9017604c803f0ad200742568575000e15940548c050a02003c02e40a98792150c70a405d8aea096c2b2805d0152176c60540a9809e01c430086d50da61e5c3ca84ef0bc20f5c5c14037806e321c0628caa806f030405f8d94801f02d42e2819b034206946b88d4d1822312a003c037001e013c04c803f0a8602ac05a85c50d22180428090b30166001c5668619018604e40548e0f1bd237246d28071044a09bc0cd86f51c7a34741228d768153030c5668041a2fa0f247c74007806e003c04c85430ad20074280860d090e419402084811b96001c6e440418c0202d404c803f0a86003c01b860d003a121c1488cf50152140405580b303360102059ce11000e385a054c5991b5236946c9887f1b5d010601b80990c1a26cc05a800f007e0a4467a801d090e343402785430c0214043d0876d008216642274041801e013c2808037007e0a4400e84871a1a026430689b30f1202d467a87a10e02072418b82951b0e14fa01bc03f095a00742e2869102460fbc05880a5009a432a007c099007e150c2b480cb095a02ac05a801d0b8a1a446438cd3198e066c007812307de1834243829120ca02c40528cd71946310c64c804d058609e401b83fb00a60914238400f816a032c64380ab19a6066c04c803f0a86331c2b4801d0c021404668804100e2003c30684870522419466b8ca31886215464c80bd04f202ca007c0ab0196010466880990a86331c66980b5190e171434886010a0232ac062861907ee04e42268c990eda014c137800e813307ec2568099094e00fc2e2836121aa007434880a92182243c7c3861c8133129c01f84af003a127c25685c5013218dc2a3890f000a2d8c5ca90ab06d600ec0fd834f20fe02da04cc5c5013200fc25384ad06c218f204cc4ad009a171428e801d0d2207ec30e868904a60262065c0cb095a17143488e510c39032e256801d0b8a15a47a48e510be102de6d58bb081531a442e28612807f02d439280a9061200fa054c3bb016a1c9426c801d0b8a1a4455281fb1db602a430e40b58a1a348a059c05309e1007634888bf1cb2007441280b5137602cc348801d0b8a15d46628825016a30440fd804d092235dc05b8a2312b20b043ee863f06762c6c26a85b90e1502de19d8b191442255c5648075053a307442e40b58d2200742e283b90c3202cc412850d0a0e136c66285010a861b940fd8d7701ae0b9402680b50b2e464a05acd770b36066c2e2851f0426049c2d08acd016a0b4c0bb40b5873a09bc02980c90b360b5409e82ff01c602d4185832505921f5c16d811b14ed02d64508d011d8102ce00e85c510550106669842719a100760208019003a080a020c691016e147c30682a50d46127c0598577009a15d42b485c5041230445d585890c023f6411e8dd905861d1c46c80b509fe42f41f5865f004e0bfc0b082d5000210b40bb813516520b340ce842b02b209f403587a10daa1ad43cb89710082177a05bc0b30a3e17142a38cef023902ce28f85c51756127c34885a1100617a430685470aaa012c05b80b30ca2035480084d7095a13fc1b08e771f3622e4187900305e60ba400540b7900618342e2851f0a8e012c2d0825d17560284161818f009a057c37540ab8b8a1a4428386888153171c2a18569227a010c327408d96222fbc0e0899c80fb070c064833c80f3082c00040659dca2772030c3051dc641ba02fc1bf0515015664788cc8093021413440458962195c16a81351232128c16a84f5081e011416a8e930cae07ec2ac85211cd2050c09a82f91b5a0c6c2ab823b02ee2c7435284e516862b0c3988950808b05040a184f28083443465e40358f360002019c305004e009440c4031903e0b52017c56f1169004e00c8fe70119000600082d4800f45f478d88fc800300c40a18c930a0236f401780a9083e030c0098dbb08ee00041fa8903089215243b886b91b8625c4683840d09b2150c34685828003004c6dd80c3000e00c428080011e6a0e9c683835f12e236fc35f83f9032500be25680308027001c0188501009245f478d87f0800f00c42808163005e341c0c381811b1635d40ca80071b76031c0e387050d7245f40094007805e341c0c38d8b030235d40ca806d02c600c428080c7038e1c1438486b90eea36f402a841f1d82050c64980a900ca001c227829b052236ca003c3f5080e001c224402f8062058c28080331b76050c64980351b1602a405b8971005e1aec6e087071d9d00d60a1816302f635d403e803519261ad40548970806b) (ReplayFast.packedGroup 6 0xdac44e810703a501c60b581790116206c2538fc5119501b6457878b00da01c47db88c6843723bc11c88ef02f2086c62f87b6843705e40b5807100d601bc10d85a711be164431286630fb61ca408d825a8437098c472827911ea237c0bc816b065e001432d807100d601bc28e8569043619d46ed8d2104c23f2213cc8f502f2098c472806d00e201bc14686250c5e198c3ed878b11be1c7c00382791cd2174425e858f0b5a07ec425428d84c62394038806f0b26174446f827982f205ac19780050ad21812131c07100de14642c888df0b5a096e0fd885a84ab05e403688c711aa3efc45e416b82f205ac33181790c9221dc02684a1117905ae43b825502d623d43ed878b0d26096c80b8d4522ae0bf48a184fd030e282413183bf0ff9096e0bc806d00e211b44608fb704b505ae47a817903fa07dc0fd804d0cc201ac03786930b8a3f740b587770aee1c9c137896f1a1d09be003851f007e17f4271426d8646405c24383030699095643b826d02f211b446f81fb10b61f6c39485b304aa20ea136c69910ed096e74688a484ab01ac0378254847331c47ff8fc682f323ec12d823900da01c403588c7104621dc264831704da22bc7db87930dfe05e40788e9084db09b425388d484db096c411823904da0c5c43b426d91f608e4036807100d6231c43b81c10df2115428488ae84bb1904445425b9d2623ea129c1fb11bd09260df819e848f35b42e1823d054d08e633d88fa846b15ac48c421f843e301411c865703ea44041808234847308e410f8c052202011c32b81ff09fa3cac73a8cb11d2638a211cc21f180a440432b830103ee08d64ae85ee843f01a410f86631faa2efa10fc235043e1f6c394823913be2654534829d0a7508e63f28749047208d410f866117e2277c4ca8a6916ee3a3c0e08be9126e12b4003858516c108e634c82351236265453485b7229213245eb423580d207ec34c8bf1123a265485887b30d422e9c3788c00844b1a84858421f8d322c1a109c5cb0d362232104c04d03470fa444f403d8a5e11b40318059011608440d18213041216d403d80630422022c10f8a1b06ea03e452c803d0cdd087e104807b042237c2109c21311c245747978829043308f42e18fcb1fce35742cf42138c76117443941a38116068c10f8b6c8347068c07d821101162c6c0d18c3506ee19a431787db0f4a14d20d1c08b00b2018c236807b0432068c108805900f614bc1ff8a1904260bb458f41a38b6a0dd40d14211895208941084219907e2892108c08b00b2018c236807b154e198c3ed821118720862112c209092e087e10f8ab501f62a8a10fc5b508da0164031807b0c96198c3ed873f043320fc52042138b6a37b2108c83f14690826045807b146a0164236883f00c501ee03d80d3041101ee03d85b7048a3a346fb8444841301ec10485b704220dac0d1c1a30cd1084603d81170422137c2db82450b2a0e647bc8669229205443ed8315003a1e2c57b8efd15d90846108807b09be09145b68be9007a2fb408b843f1662125c5dd83990c9205447bc8bd10cc645fc22b87db07ee39f2108c5b71bd908263d9806280f7084c108807b04120c545768ae315fa1b742738af6842711b4122852f22ae13f480b4211848a14bc108821305fa456464f4213848a08246fb866104120c54109869715ee2b8c40387d115a9084e10482130cd21f6c3d28315048a37dc16887c90bea2c1a109c66904120c5456587db1cd216dc8568ae2842311b40458209062a2bf42368ad501f62b8a104ce690b6e4522102c4e10b82466c20c8087056101ee0b183190b6e45247348e8d063216dc8a484cf099201ec13d866280f71f6c3f2874900f62bbc0b9c1731d1d07ae0f585b5040a082418c88aa841307ac4c785b5099a179a102c1eb1246018c2da84d52292162c07d87b306a507ae53389dd17ca2c0c4c981c1053a3a3c89d853a8393028419c8161061d071e2be82d8838b167467185a0838708e416841bb8a2a06e20dacc6b179106960f58ca11ce90686402830e833b0acc31781588337150c44841998a4a165c2b3419786f618840ac404f809e1df20cac1111d1a42c4002419393762d0c1508522830f461424341818ae645d20bdc7191c3905ce18a85b70e52465c835417182ba06fc2e0830d1aba16720b5c5c502cf026475d416582ca3fda022c301008904b6123812c82bf192464d415989a211ba0aac4df070d046e18a811a82a70b5c0454145898a3e6209dc5290431049e2629082824b190c234412385261eba04dc685013500563208014823716cc7e940f783fa1baa071c4d10ac50386025865481bf07ec59b40d380d2022a068cd591cdd033e348843b0bd61eba065c3010a41031e45b8fca818b15a41a840c3a01a2e7205fc5ab20e502de1628dee816b198c3ed87e10e521abc059c7c5037a30ea057c20510860842055c389212d02a615b8234813300ec00f8880812b04944544079860a000202ec79b00f1014e2bb8ce8809f0ddc6c140418a2e1a5201fc51f072d007634c846c800f001c256801d009a00de00285c503f619dc49b400f8aea3a0a003c0990aea001c2b484ad093e0d9a003c0ab007e0074003841b07de0dc2003c0990aea15a40038c05019612b4055803f016a0074027860d006e0104038856504b6150c1ce81390dca05dc093800f027a)))) (q (q (q (ReplayFast.packedGroup 6 0x23c473680931d621a22088c2d5005e04442594045805e00c416a81fb0b0604d46d6402f8946195c08c82d5005e0bdc17d81b7000203e44dd8133095e01a427a840507a232e47f385f721a100be2578657023207d4732803112ba154c31e88ff08a203e40fd8b37005e04e411d84e505aa011c41c80f1048a26ec026804509ea10140cb806919723bfc76e82611a31046632b804d02320b146d190651059046607c8119166e00c44dd804d05ae0b5402384fd03fe3d3418681e100020c6c33e8581032615246e882ab04ea1c3c390822f046631c43d68749053d0466096804d200a0b1407c819301f212bc27a84051bc5024e07c804d092226ec19d85a50b8a171c59b86410126452442f409381f20ab2018c11900620bfc416403185fe399409081e902320b5441a804701fe04d40a08031103e055c41c809302521da4005412182320bfc11a411985e20bfc16a865b0cae197431b82ff01f226ec0268143022204d40a08e5509660bd41428119058a099c0fd884f038d046632d86570cba03e40038691075e06c480040f985fe03e4087cead02ed03ee2c180070b0903e641380f90cae196c17f81211d5a0bfc15740f985fe0bec1b181e90dd9034e265851d03fd00c6293803081a301841a640b986720152053c3e7071901860c3830c80b709bc8444033803200ca027c1c11e7900fe00b8be1009e052200bc061009e2cb400b864b0c8e043c5568bd7007e295c03d8bd51c92320c31483e0807f005c3258aad0c4e01840278b2d03f612a45ea8b971cd203ec57b866922863f043ed401780c2013c596801717aa01ec1088a570cc61f6c3d2803f17be16bc8248e3917ae144c317865b0c7a07d447f8b971cd203ec57b805b20dd00fe0308bd500f6295c3d28c7117ba013c596803f03f2029c0278b2d16ca00b42da8ded17ad029e0fa85c3017213741c88d88807f01845ea807b14ae013c5968211172e03ec61c8af704122d9200bc06117a218fc0278b2d03f607f40fb8a57002e2f7c07b8027007e41645ee85ad0cc61f6c8c180d1131100fe0278b2d0aee07ec52b8061007e147c4438b971cd217f41b5855f16ca007c33185b913121f6c18c8124802f07ec52b806117a2274c0278b2d0cc60a843f0871b0882089c5b28c4f17ae082c00b8aad17ba02d434c8af680c3274c13b80f917be018457b82a90cc61f6c3f287290e92029c0fd8a5722ee406c3e240a780c22bdc330804f165a034c5ea4061814e018455640a782322f540278b2d094a2e5c8a182fd01e2029c0968aeb0bc62eda08cc0f917be09dc2d7846d2286198c71c80f10fb6145c3d2877917ba42645b28e8d033a2e5a07cc00717aa19840278b2d01f22bdc069c0d3094a2e5a07cc00717aa09dc33187db0f4a31c407c8bdd0b6a42645b240f9809e2cb48078c7117ae20c45ee404f81f22f5402783c1009a2bdc0698b9702321ecc556411981f22f540278be105ae192c0a9803d16ca10a42538b9681f3013c5f080f90c960b5c4e986690fc21c6c1e0804d03f62bdc0028a57118a02d45eb80c517bd03e607c8bd7155a274c0278be10cd21f943a487d90f061f8438d87db0e520f0402681fb15ee295c14e9177044e0c6c100825905fe01a45db82f513120ed408c853b09122d940ba8b9681f32ab41e080f90ad201345ef8aad13a6013c5f086690fc21c6c57b82a903f60bfc2a182c5076208aa07cc2ff009e1e6457b89d3078207ec0fe812d03ee295c86a850f053a12cc6f280070589013e027865306fa12bc5ef844317a1013e07c8bd517ae12bc25184ab1cd22edc5cb804f11a103e65eb89d301f22f7c34585c50aea1f342518223155a1b845db40f9888612bc5e840d381f2034a07dc0f9027a034e5f080d316ca16d41bd87e681df0c2401a40d387ea03e407786011186034c4c489d301f60d245e840fb80d60c5c0e0866921761f8c3f2879f0e92141403e833d0842069c14c809d0da6229c2ad40f981f22f8423384af1cd103e607784671cd2130413b86630fb61e94348900118e22f72077c467027a2f8407c80ef01a62baa07ccbdf027a2f842d780f916ca05a44c48317229103e65ef89d3055204f45f085af01f60dec13d80bb01f238dc3aa831517ae2f742e8911d14ad05a609e80d317c104f6233813d17ba3a4c4c480ef062e05a40a4c4b1165904f609e8e93131104f629781630612241203bc5b30382460c03b406193a60b5c0308be10ae604f41058bd680f30c1401a406180c20b5c70c807880c30b5c2368bd503f607dc02689d304162f5c2b68c4f16ca01845e8844117be1a4c2e28777005a1fdc4b7888280c3013432582d708da2f544e9820b17ae313c1008c83176e12945cb8aeb08a6018209ec3070ae600d208dc13d1aad041e3ff8007180d01de3a182e080e3190c7ba406f863206ea036c4c5112901ae0bc8c4700d601b424c825480d701c40368729043605ac035806f09ae0ee403b811b10b501de0b5806b00de214c75b89e880e3086c11e919300da07e47e581f5020e0b5403884df112e218c010829302920792038c06d020e0b5410d8fcb03f608f42e186fb0f4a074c013807104a605e410d81f903ea143c31e852511ca191c289807680e3086c31b82e900e207120e9c21b047a464c0b08fe6820f086c08b86a080ef07e40bc821b03ea14d403b850f03ca) (ReplayFast.packedGroup 6 0x79a035cc9d0cc61f943a487e30f3e1f8438d89fd10ae29a44d4892314be16ec70e88b100fa141414c806a801f02ec0fd804d001604940a580f9001e001c41e86690fca1d240a9816b0b7210f452f414b824a02ec0fd804d0016052c0078569000e37dc790874502a605a41b9896d02d72db44e08c7b146905a602680bb03f637dc4e3804f1481054e56a843d15f9052e09280bb03ee07f409081fb009a1984005858501a62a9c0a58ad5087e2c3a0a5c6630fb61de40a9814b175d054e05a874c829729cc5c0831508b1049605d81fd024216fc28f81fb009a221c0188ffb1f360b1407c80451006191461885d10eaa2c3c5398abf08be40fa05dc6610292018c01e8153024a161c045887d02960e940b481d502123eb46d3853705221ea46f587e10666198c05d864b1a6505a6261800a82b316bc3ad41578c962a0a0a9c00b0292013401f814b15c644543bf87e319b5052e0a484a7007905260268b03009a051455b864b0cc61f6c394814902960c6c1868a67045a007c3e28bfa8297192c33187e50e92299c6e389dc82930134002883f028b005c55b414182ee002a09dc23d0b860c346ad8383052619fa08ec2bd17ea08f469c81850625040e21f800a81df0dec298815881d715dc2e285fd189e0e4c5b0851f14b6040c4af40d585fe2412067c5c90ae220ac08e85ed0db5016e349805a81973f2c11e80b9867202e452a4065804a09046508e06802f0b5c0318b0301aa0b5c0318db51326005c0328a6701962772032cb7509aa0b5c03282d7000a192c2ae8fd70382033c5f24065800a2fec670874500c9005e16b80631b6a0014325801701d62fec33187e50e9201962ae806481d7005c16b8063132636d432580050aba03ac7eb401785ae018c4c98db50c96299c00b86670fca1d244ee8e8f01d707041a48be4802f18fc5fd85b30cc61f6c08d801681ab192c16b80630cc61f943a487e10d5e1f6c3c580050b12035446d8db513262fc419a833d06360c742ae81c1061e299c5f2815101de2fec61d842321c203aa077c5bd10f6401c1ea80171f6e2e8a06ac2d700c600144ee8bf105520a745fd82ed14cd01e61058078819310741fb83590dd1025e2e48313057a09a48c980971dd1021606a81de80ef057419c83830ece06ba005c0c9095e013456580ef0192194c1be800b00ee2cc407780c90ca62d0c042857b03f23ddc220880f163502164dd800b166e2d0c154864100ee032419d8a23062a15ec7348894801701dc19780c90676002c2bd81fb168639a45928a230326190c18a889480ef2cc419780ef01920cec4ac8085166e002c0fd81811686288c0c98077061230b2042c1c1010a133c4dd80c90ca60cec09d813da1921d2412e413b86fa2d0a077c0ef1671021618b808481df152401789bb1516082c01780ef019102160268aca80ff01fc0428fcb116e3f9c6b6813582ba06fa06fc02f01be04d45a28b3707fe00f42de8c108193037c09a80c9009a00bc5658315107e288a06fc0c9168a0134017849100c6037a09acb45024301340178004819300bc5a2864d168a04d4064802f07fd032609a8b450b7a00bc090409584e2032404a410b82162d2a09cc5d5037a1c4209ac04d15962d144dd81fb005e04d45a18007007600c42b4804f144500c60fd802f009a0d44018413583f600bc5118a8b0c9602d2090cb37024200f2099c1451f762e22097c6730f7d046e33984c90f81036e75682ae813b306c0a58c208063001c005803b00621e6c04e80db023600c452f8a6913fa248c84f820b0382052c6c8411b862a013a06dc9df137600c4002888706d6147c0038e9d0fb61de44eb843d13822ccc750409d80621e6c01889b5142a2c1c5658a831d3a427c10586e10e261f841698d3107661c6c08d814b044e036c6c882970139013e64e829d025e3a7406587e5126a013c55a412f97d233744ca40cb918a3bdc74e400b81961d940058d6f08660a1c005c67b019615d434581330b8a07ec3b2893f095615d434584a3096204cc72881fb0e8e147c30a88871d0e04d473b812f0612002a09ac57516c20c248a68202826715d42e2868b0c3904c6026857705d504b611882aa82531ecc01e4125805e01642de802f0243304403140f983ae16e407c4119805e0bfc04941118cd21f6c31f87c101f719cc01f40f98b662e02074cbe500f6297a035c06b01d103ae035916881c301ac17140d980d63b0a04ec06b0d3d0256035809c8127024c28e856d027641747008095117615b42a280d91c0a10c43c340d9878215248b087591cd615b486a87ab05ae036407580ed1aca3b1c6bf40958ada147409d865b110e1eac63182d4812715b430240459d563c643048a14805f0bfc8a28045006203e4100802f13760134049858303f62d1416087e10e36089c511829d1595024e018804503d2024c32d85530c7a143c6cc804501f200c40498b29040200bc4dd804d012a3d342b48193044e2d1438e864920d1025601880450272024c01780f903f60da459b8b29168a19244748b3e812701140178031012607ec2c181f503f2154c41c409385aa0114141804703d2034c39c404584b201a40268031005e044407d8dad0a92011407c82d50f66043407f813302620384205809303ee001c41a82c50326378404a8ca71bbe37746bb84250cca3eaa049c0310b0e)) (q (ReplayFast.packedGroup 6 0x22e0fd803c809f03ac0074023801a2774011808b000a07ec4eb8007009d022e48789d6807b00344ee4023801a2774011914301e23a3433487db0ef20bfc07081f7012604ac48789c91cd2030a011c9b5001a27744eb800713d207ec011811913bd008e32386690fc21abc4d480d90046279200ec4a91cd1003608681530cd21f6c3d28779001a055c09680cf007a170c00e800d0cd21f6c3c5808b10fa05647f381510512226c4b6810f10b200fa0acc0cf001a022c587838b15a9055e459819c825b022c00686690fb61e9463886690fb61e941f98b7c801b022c5a98069019e022c0ac86690fb61e94299851318e21f7401e863f007e244436f800d12ee0c5c56f40cf8cd21f6c3d287dd007a18fc34c828900d204b40ab85b5201e033c73489150e15033e07080cf043d055e096808b16a504b603486690fb61e94638869901160fcc07083c10c0219a43ed877915aa22645be8d2b12da02545b6883121623f54078900d16b1025618b87e50e921f8c3cf81c10a0a0cdc19e8421034e0252094c4dd0011031e063807d02370f942f484348117022c33487db0f4a31c485880f10236038425487db0ef200fc66f8bac8237038401e81a3011503f644f80ef89b20f9c7a7407b8cb6149431e84a922860fa472e405189ba3e3201ec05101de00f403d8a6f0b7a11b4070914305fa3f7407884c10c1629342f184a9148101ee089807a81df19a475987da80a319a43ed87a518e2046c2d780ef007a11b433487db0f4a0b5c297915705fa45640ff84fd209214dc00081e1025a03f438b875d00a2375207ec6690fb61e9482487e10d5e1c6c16b8215042e0a6c07e8606823703bc01e846d228603c417e8069123e3a3451e84d30c16178c52440ef823603bc01e846d0cd21f6c3d282d70a5e455c17e915903fe4124638800103c209f410b87170e82108c2f2411b81de00f423686690fb61f8438d87a505ae14bc8ab89e905fa45640ff8c710f9203f400081e1042e1c5c3a085dc81df00f423686690fb601ec2db87790f4a046c8a180f118e2302484c8b811d1a03bc5d7411b807a01ec33487e10d5e21bc30340bb823600fa031c1ed022100f601e80bb00c614bc17f88f8807b02ec03186690fca1d243ed87a5007a1ecc5718c7112ee28ec0b989c4817700f4297810d025201a425680ba825301ec520410d894e04a202cc15102ba0c2c4098fb6807b055c297810d00d2016401e808b09b60ee401f81ed098a4522086c52f00c60bfc16a810d09fa202a0abc52f02a619a43ed87a500d223c463886ed00ca251a0a9c03d022712b407040778712147c2df81f70406044c0e280770735052e250802e827b018c0a2405d85ae0174602413983de0c32092c3151e020486073834919e1043e0ae823d0492067c2cf80490a4a44aa068c5a518220d12064c30501a102f6320872a813f07ec2e78269052a0c3418d806117fa2c4448588cd0c822674017831709520cd45d8874309a61e9403590ab1986302a030c04d00c2138443181f510210186182806080d72c444ce89eb0c8200fc1db84c900d613641dc8c0d0b5e1574398406b96222fbc046899d007e13241db89eb062e04f460685890b9e08f47e586a11fce0bb469a831b02a230143c98781066e3bf428a85350e862f241b586fb1a4a2e3c5d88fb7222a02f4064406180c2013468b8385006605842e78fe7062617dc13084190822027c1f1806a80c3063c19381a903f60c1403089e681fb09cc13e822681e712a4070c02f001d036e11f8882818b31c4605407d8b863f2c11e80c70d5a097a035c1db039e20141884031953e24a44a489f0801f02ec090851f0cc2003c01880c503fa07dc28784990cbe18f2018c0bb001e00c409081fb009a002c03e806b142a055c33187e10d5e1f6c39481fb0a86256c4da80d39bee04e2035c00b01760134090800f006201f403580b50886192c5538495156901ae00580bb009a00c403e81fb135207ec16282a900d61c743f2866713f901f60fd82c50f7227a433187e10e360114035c543080608aa018c00f017604843308031110e16fc02684a70d2e2212027c1fd03ee26d403e80d8801f003c02780bb0a86003c087800a809f036c005403b93de249c63d8a92801f02ec0fd812103fa07dc03e804d05a6002c007803b008a013c33187db0fc21f643f287290ef21c6c35787830e9201ac6fb833501b208ac11380f301662ebc55f88c505b6300c0698bc701c22112079ca4113fa248c10582db14d2034c52686b101c30f1424440d993d202d44d4406b8cc207ec0fe81f700fa198c3f287490fb61ca402282d30b7e1384109819103aa01cc040818b01b202d403589a881b329cc18a91772036094203ecc9d01a62a9a035c51f05de02d44fe820b14d203f40ad8874809f336c4da8157142a2c3c3ed87e10d921ca435785d1088604e41b68afd0ac237da01dc3f50176048402686610016180401d80c5000e327433187db0fc21f643f1803f0ef21e2c38d87b10e6a1e7c02789b515062b8c4a68b0715fa05bc66f80f3041605941bc836f04520f142a786310a360382027ce690016013405d81fb1bee19cc6408c9d0cc61f943a487db0ef204842c4852f02d205bc66f837906de01ac027890713ae277c41b89ab01e622c403e81c1063a0c7c21c8c7501b2092c167851b041e) (ReplayFast.packedGroup 6 0x319c61887c0807700240008033000a170c01d404f8066005c0008009000a16940f6803b9f9608f41948365002100de00b800d0d4d00ce0008033044a0012019c113002e00d403b80010066038201ac699000100ce0fb86ed005b009c07b88f0802f005c1a480e1002e0004002802d216207e407f81f5056217fc40f8261105d00b600b860101c212a41fa80010cd21f6c3c583c10012001400680eb11b6264c074809516063f548ab803300b613f42ff401da2861a4c471401781c2000400281a30226001407084a9000219a43ed878b0fba18fc734803f0ce6005c28f838d101a0f5400e802d0e760884099402d94be057c526401d931e057c4c04017801a18fc5fd8a670e76264a007c0b101b5000600781fb0012327407080050046005c0008ab9126a2a0c4fe8e9d053a02d43ed87e5157e1ca43a4800701d614ec01d4001802e003c0fd8009193a00140118001000e01140018b0714d202d4601400384163be474e4001801e07ec00b8df7001200143cd851f193a03841e085890046003400e802d04163a7400087e105a61c6c1138229008a03043008ff101d615dc8508c2b1a12000c83d86b7049e0ff4354402d9bee00240118b07132a29a43f48be8802f243c00781f703fa07ec00280e10012008c31f801d00660c1401580f7006a029c07c803f0cd219cc3ed87dd002e082c49a8ab5230627f200bc08b1805003e0048023001a2adc5f88079002d0026004800d001e0524256804f005a003c004800500c600dc0744063801a219c3e1801703d62a5202dce6907aa00fc140861a809f0024002802d009e016c03181ef0625018e2bc884680b70024002804f064e04e2027c005009e0024007802d1ab6016c09e84e103a1016e0078009000a00340a4804f065a05142e0839508c2095a027c525014602b411f8416805b003c0028525223a17cc016823d03ba356a016c005223a17cc11e8525001e3f2c6ad82471221003e00780090296013c01681ed00b61a64162800d0686018a01bc00d006d01de00681eb16e9018e006806905fe07ac6338f33185e2b9c5aa405b921e0024016800f009e01a40068c670d4e018a016c04f02960024002802d10620382016c65b0a4a18f443d83d508a219a43ed878b001a00fc6cb802c809f052c00285250cb618f422886690fb61e2c004800d01c212a402d887b10620f54734804e80b7038425480050b82003c0a585250cb618f4004805b01de0e7c232405b81c212a473480050b82052c292865b0c7a114433487db0f1600240068661007e0a0425c81511a8a223406a404f805a00fa007c005001e013c2e180fd01c1013e00285250cb600c631e8d6d093a067a007c0050296149432d863d08a219a4004800f006239a43ed878b001a00fc14084b707aa21ec5f2803796ea11045fd40318a4a196c434863c805b0a0425b400f800a052c00485c30a4a196c31e84510cd21f8c3cf87db0f16003433080e110d201ec734803f050212dc1ea887b111a2f9458185051325002600480050b7e198407081fb189e322c84b81190226003c03b8dce801f07dc00281fd0b7e03840558c4c8013001401680e0800b0024746800503f6001401880370012044c0078fe50cc61f6c3bc80e1043a013c168890900b60dac0b7803e80b70b444848c4f1aee07dc2b68e69212e1a0c1828ee91a3606ac0788dd70bc60934523404f800a00dc0188113001e3f940708c4f0cc61f6c7348009009e2de407a810d1759003e027811305a219c4070805b001e29cc18c899a80b7013c7f5811305a219c400280311cd2313c640805b0632263c220896c80b728d42208a5e801f00dc0898e69001e1ee402d400f800a00c428e80370226003c2fe908b1cd2320202dcfeb20f500c600281fb0062002401b81131cd2008c168804f0cd21f6c3ee80c30cf2016c067899680b70b4433c86690fb618fc06c86690fba0b4402d40c39cd218fc061810d8ef239a4774862d212903664cd8bed129229ca067ca6f0c7e1cec4cc405b993a18fc02d808b94d21cec4ca405b81161e72027c11305a2002401b804f000900c60048037022639a400280230c7e2e7433487db0fc21ec402d82d10062033c027c5c5009e12d2067ca45085e18cc3e0820719ca242201bc699001319a43ed8113000a18fc0fd81fd03ee00dc2d286870b8a15142a08267021a01146f28c3105a61f040048e68806f00140fd8113006e1304067908b01b20442086c00503f6044c06cc2d11bed033e26081fb01c219a43ed863f09c203ac82c8feb1bee1f02061cfeb0f8100de0028113006e198478340af9e420442049c2ff185d022e2e986c880b707ec002403d899200fa002c195001a2e8c33487db0ef200fc66f80f121623ba400240238116008c280803d05a218fc4f289a9120e2524623403d81c200f40458661015e024c4f4809900b5024e05780931356192c04589a9007a008c31f85b3019e198c3ed80c30952271c3c585bf071a0f541f2803f121a3edc8c18151120e3a7c0d040cf807a008c1c980c388822702057c0931356192c045803d136a03644da808b135200f428f85bf0046198431f80991fe217f46bb890706d627040e080af00ea0272049c08b135200f428f85bf0cc218fc33486990fb61f844da87290d5e02cc4f480991fe215dc2fe8d77120e0dac4e081f3015d))) (q (q (ReplayFast.packedGroup 6 0x2fc01b40e783f602d406940e180ba073402e84db0366063206ec155005d01760fd80d300ba242c01b80dd00260bb40e180090a2e00fc187815d03f20c34223822d099602fc066878f0069032e01b801f016a032a02ec05d007d037e009830e80bb0174004805701bb242c06e80368093012427b405d80ba242c01b405d806607ec06980dd0026037c26f886302aa017206fc0c1003e11541fa80b50b520c3c0a88cf30e29037601c80db888200ca06cc0030b6600e2066c03309ce00d2065c455086d002e1e1800a81930f1c00540c789be042a05cc5b5032d02a6295811e813f1a4c46e408981460a2a033c2b901bd017e263861e80b71a4c02680670192386448b8804807b00f4007405780263f2a02ac04d0119005e1ba800a8027004c004809f03f6034c2d486410ce2015418d8097002e051c04d4017813e1ecc044809f002607ec0698009002e015404b85c9017211e4189836b007e015c0a8880909761e8c02d8c1300bd022624c809e8027027c00b80970b92032c15a80cd018e086448580130152356a009c0650112101c015812901ca004a066c5c9057e3b32065c09f0f66025c2e4883f0195027e04f80551cd2005c04b85c903f6034c01f80cd1ab604ec054800900e6145c06c40cd80d2033206cc037016a1fea066c017013e025c2e480b91dba42c204fc0550636025c01f867303f6034c723890b013e0334004409f802e172404f82690106464c189809703f6034c4858e291896054402a803f10ca040417286370b3e0f542498057012a12fc035c78d0f4e01aa04fc265013d005e06c823d001219c41858055002e0c6c04b81fb01a619042d4809b111e026206cc23d00120c2c1168055002e03640fd888f01a600fc03d8517006600dc1eb80bf0f6e1eec3bd87911c4200d424c801f016a05b206cc055047a0c6c0fd84a9012e002433880d31c8e03362d4809b806600ec410800e80ab172400380d300aa3ae42e8809b045a08f42c680088137172460886910246025c76e90b11ab5015604d832b057e025c02a409b8b9230443488123000e025c04d832c810b17b46c24017812e06b400b9033002e172404280071822026e17f90b1030e389a042c1ad002e025c0348084802f352c04b8017035a172417f832d1fda05f405440178136352c0d680970b92077c066813f04d20c2c00b409b8d22143462b4097857a1a4c04b8009013608dc06c81ad1fa1036604b8009013608dc0e7913e8137025c00485fb057a1a4c2e48619014a026a04bc8a30ba204c40698097045a163202ec43d00150006000805c81af000409240d580020482069c00117f9034600080d0813f000404f406b800201aa062c0010189033e0008106818700040da408d80020232060c001180902d60008622816300041db40af80020d3a056c00103e1015e00080568157000407340a780021faa050c0010ded026600081ca812b00041d04093800242aa045c001204d01ee0008bce80f3000447b407780022d42031c0011465017e0008b5680b700045b5404f800225aa025c00113d501160008a3e8077000458840398002303201bc001170500d60008bc8806700045f7402380022b0200fc0011761003e000899c801b00044bd40098002302a002c00103b2416c5fe400394ea000607084ad007e00243308001000a003c0fd80990cd21f6c3bc80230ce6003466f80f31cd22e9c5208baf0542000c32390eb062a2a8c34c8ae2801b03c4019800f00121984000800503f6026433487db0ef216fc070851f07821624006801f02de0f5401c828f0836430a019c033006a0b541878341002d00d601a800080670004019803582ba19840008005001e07ec04c80e101e6080c5ce80a71e1900ce002800f0cc200040fd80990316138426f8f0d1739007e07886610002001400781fb0132147c2df80090cd21f6c3c58fb702a200cc34b860f002e062402180910142029416a830f051e400c17488ce802f0b5417f8fec801f0004007801f002e15e41624017802e00ce2bc8000802f003400f80090cc219a43f0871b0afe003c00b80e1078200040b180050b12008c1a186111b6e0e7c478822b00660c346ad8dd307060a4c13581e30466168c39181bf0d72010c4b88d10806713f4504804b1a22205c6f5401f801e005c0008005006600d42de839f003e0c346ad838306720a4c145805f0cfe14b40258204806b00142de8001226617ec1cf88f1003e32b40e283130c7618dc0bf818510e2035c17284148067003c0008005006617ec00f830d06260cfc0c182d48067003c000801f002e2332007c01700020014007811d107d003e002823d0b8600040b18009004619842bf86690fc21c6c01982bb006a01247f3800f026a21aa01ac23d048a162414a8265044e08ac7e5833f10a2375a019c005002e20fc000401780d200060028035002e038401d84a503f6013c06e803700660024000851f101a1a641628bbf1aee19a43ed87791bee011451a8a4d148241ec73c83fb183d013e0278001000a00d40fd86990cd21f8435787db0e52034c011404f806e00cc01a81fb0002005c01d8699058a038425286690fba18fc3e389690e160114049403b80021a6401a81fb002e00dc6fb80ae806f00cc01a801703f603e201ac03500660024330857f001a19a43ed863f006e013c01d82c50686) (ReplayFast.packedGroup 6 0x160348029000a005c03b8021003607f427c810903aa028c0488fac805700c400f4027802600ac1a480030066024c01d802b004e171c7348025003e012c32187c10e863a3c014808c806739a401d802b004e0094001801f0096190c14e80330a7200fc11686731c6900ce0258003007600ac01385c7018200cc069875f00ba0232019c01f0c86000c012869b0066003c05d874280671a6c029804b00aa3a3a018c4c5007d009e05784e1004d00ae01580af0096009401b803b0006007c00780751aee00c4003808d1d1e1d0c04e8d28806300dc03a803b053a007c01280d3016a232488b872f0c5601c2015c06d004f017400d86832111009601380250b72000a012c025006d009e01280370b6a07ec0694025804e034c2db8003004a025c0094027804e07ec0064027804e00242d68058804b009401c4027804a00e40038053096500962d780d303f6180406c402180ee005c1684019819232ea009c03f0042054400c80090022004c0fd80d3061a08b4012805b006e16a402f4025802e0114008834903f6034c320802102a2005c01e8019001216a4009830d045a145c449802507b2024c1a383f5048a00cc01e812f0d021bfc274800f007601e4046809b171e1bf4829827f18f1009622b8455009e00d2010c0df0021006602b8011802e00940158fe70032039402380108033009400c8d39047a00ac7ae8fcb0b860b5417488eb0d66185c44f4019804a005c00c86a105a900467f3823d1eba32c42e181bf002238a44564019804a00ac11e8f5d0b86005c0188019004e008404780a500e50086012802b0062009c7f380ed003200fc7e582e702a207ec0698017007a020c45b807d07ca3fbc01084dd09b20254066806b097100860108f570d2e010c25383aa808712b434b4031847a005c0188065056a11aa018cfcb05d200c402181be805701bc0318339002e07ec012823d0b8601ec52a804300ca0ad40158fe70876239c07282930b3e1024203802105aa1a5c0a684ad00cd01ee012823d119901be0318339004a210469c40639f96009600b81fb01a6024c01287a70189016e00b8045801e0c5c01d4025807a00e400780bd0075003600680770f690036012800d0d32012c0118041860a0002006c00d007200f40068025015e029c1628041009e190c05880d90089013e24c801e808b030401e80af0f7a1abc396800300de00ec05980d28083024c04580a1041a30cc3de86af0072000c2ea804a804b23b4006803d0932034c72380ab008200240498025015e1ef43d48c70804b010489c8659004a18f4294881f1dd1009623180248083003405584991c8e149460a803f0ce601ec1169185060a029c001803d015e38d2006c041001a196443d85f50a7200bc8ad8198801b0104022800d009a02042fd400d80060104022851f001a2034060804b00760234011829d02f63a3a022c0d3018200fc339806e801b030401e8499000e0d2406a80d31c8e00fc28a8673001a31bc05782c6801b19cc01e800d20221ef2006c515001a115407180630632013a006c00d06320112020c49900b6001c1a480cf0936034c01e804d015a02bc02040259ce60094121816080b7016c24c84a10012012c04285ad00050216057809300aa007c0078003007634a41d1405b81260134349808701a6016c03780c080b70134349808704da02146bb805a810b01342b886930b8e2074042809f090e220a043c499000e422407584e281031264003805309c5010600480930081009601281a480ff438c004406f807a000c037800e80f7464c6674077803616fc014406d8d0e00a202cc1fb0005012600d8017005216fc25682d0805315e402480290076012402e8039054600fc02c801f098a190c339889480bb005c0b3801a80b3137c00d81fd12b61ecc2548117071e07dc026884c803700fc339806d003601ec2bc804901a616dc320803b062a3c040254029862a00ea00dc01700520164060801b03fd016603685790fa21a5c00b87c305a100a6036813709d5006e036805d003e00fc2bc87d10d2e005c168804901a6006c0148e0704ae01643c687a70f9101762bc806d026e005c168807708b6045402e854d1066009431c40778af201b43e88697002e0b4427a811b00da15e43e88697002e0b4403b801b0a5a381c120815b02e23d740808081018d01de00b806d05a202a42bc87d10d2e18e4082863b010e16c404480c680db15e40368005006e00fc2638673009601240698641002e035c01d406d982200e40248b0900760a8c18a803f0ce6034c32084a700da007a002c683002e1704002407387d61aca02ecf910a9a041442481711c0d0126001801780ba0c842bc84db00e6056c0ae80770616005c00485c300920ca403f8d3905962d7c0df80110cb60dfc01840498b8640cc70f8048802f01cc02e857900ee0c2c01f815b02a207ec06980bf206642a406880cb092a00dc01a8457086e129400b40d180ba0c8401c40bf83f6034c039815d007e054402e832106fe0374065803880ef01742538073007e054402e81fb01a63f2c1868009045a145c03b837f017e1eec3c88e2b006d01de22a801e80e70174253805d06fe01740ea80e100ba15e426d818d031603c4073900300e601740fd80d1007e034c03f8313001208b428b80bf0f6e1eec3bd876b024e01dc2638400817f)) (q (ReplayFast.packedGroup 4 0x1400680af002200240018005000212a4069803b00720a8c19a800b0e920052004c00d0006003400b800901f6034c28b8005015e00f40dc4017800a02bc01e80d3003a000c00b87c90181005e06985b70c82000424c887b06920f5401f80cd029e115c01a4011801a004400b401d8f4e03ec00280af007a034c32088f30005005e00084a90016001400680af007a034c32080ab002e1ea407d87bc802f02ac29b80d280230c6c2e38001061a13f45048050801b004c002ce8d000300440068017003e012c008800300560004002803508a6175473f87ca802f0004002804d003a005c6278037121e036a00bc0170046012c0208004803b005c011804b0022000c00080d3003a1f7c060401d8022034c001802b000a0134024800f063201fc0088003000a0134024800f0632034c2e8804b00020a842928021205a007401b862b06b900860f78004803b034c2e8802b004a40b405a8e66802f1a640024011803e004401b81fb01a6001463780b908aa00fa008c0610009000602580390022005c00e8023000a1a4c00b85d7009a000448b8c16803b005c00e8001004500760028693002e175c02689170fe5005e002804d012e450c016894f06460072008c305000b009c01c801f000a003c01d83170c86001401e80270022029c07d88950005) (ReplayFast.packedGroup 3 0x84b100020014026802f06120b5407f800303923d22001c0010612000c00c8e00800b3a4c0004003800219b416a81430cd6050423b819a8003000c00084a9000a001c04c800302ea0002002c001000605d400084a9006e040c01c4003800a002400980028013091400d800b000a004c00084a9005e006c00280d3015e000c2db80010932030c006803f019a19cc00d803d0012034c32087c1006a1e14242400d800a004c00084a90692002400280a70b0e02da004c01b000a004c004800b801e000c01b80050076034c32080fb0dae0a740254009807a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29767 : (runProg 6 (evenMask 217) (s29767,get4 s29767 0) p29767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h82 h84 h90 h93 h94 h99 h104 h108 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29767 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3927,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5236,Z917,Z917⟩,⟨Z1949,(R (R Z5865 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2878,(R (R (R Z7752 u28 28) u52 52) u99 99),Z2878,Z2878⟩⟩,⟨⟨Z288,Z4490,Z288,Z288⟩,⟨(R u71 Z1158 71),Z5438,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2208,Z6782,Z2208,Z2208⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u76 Z470 76),(R (R Z4913 u84 84) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 Z1424 90),Z5640,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,Z3469⟩,⟨⟨Z683,(R (R Z5028 u63 63) u127 127),Z683,Z683⟩,⟨Z1735,(R (R Z5751 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2715 u84 84),(R Z7370 u99 99),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4118 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z5256,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6063 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z320 71),Z4562,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,Z5470,Z1195,Z1195⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6821,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3322⟩,⟨⟨(R Z515 u12 12),Z4935,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1574 u29 29),Z5668,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2541 121),(R Z7025 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3519⟩,⟨⟨(R u7 Z720 7),(R Z5060 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5777,Z1757,Z1757⟩,⟨(R Z2770 u125 125),(R (R Z7451 u28 28) u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1067 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u40 Z2044 40),Z6723,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z340 7),(R Z4627 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,(R (R Z5508 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2348,(R Z6849 u99 99),Z2348,Z2348⟩,Z3372⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4984,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1638,Z5705,Z1638,Z1638⟩,⟨(R u82 Z2599 82),(R Z7157 u99 99),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3613⟩,⟨⟨Z774,(R (R (R Z5147 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨Z1818,Z5811,Z1818,Z1818⟩,⟨(R u126 Z2806 126),(R Z7594 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3818⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4342,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u82 Z1108 82),Z5299,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2123 121),(R Z6746 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3071⟩,⟨⟨(R u1 Z398 1),Z4698,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5614,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2394 126),Z6884,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3420⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5005,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5729 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),(R (R Z7250 u28 28) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3663⟩,⟨⟨Z811,(R Z5187 u84 84),Z811,Z811⟩,⟨Z1897,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1897,Z1897⟩,⟨(R Z2849 u63 63),(R Z7691 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3947,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,Z5240,Z924,Z924⟩,⟨Z1959,(R (R Z5870 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2905,(R Z7767 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z292,(R (R Z4510 u63 63) u127 127),Z292,Z292⟩,⟨(R u71 Z1167 71),Z5452,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u44 44),Z6787,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4922,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5648,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u108 Z2486 108),(R Z6969 u52 52),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3475⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1741,Z5758,Z1741,Z1741⟩,⟨Z2719,Z7412,Z2719,Z2719⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4146 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5261,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z6411 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z328 71),Z4578,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,(R Z5481 u109 109),Z1200,Z1200⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6831,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3327⟩,⟨⟨(R u76 Z525 76),Z4956,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1590 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2548 121),(R Z7075 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3528⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,Z5783,Z1761,Z1761⟩,⟨(R u62 Z2777 62),(R Z7468 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4221 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5282,Z1079,Z1079⟩,⟨(R u40 Z2052 40),Z6730,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4650,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1232,Z5596,Z1232,Z1232⟩,⟨(R u62 Z2358 62),Z6857,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3378⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4988,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1650,Z5710,Z1650,Z1650⟩,⟨Z2613,Z7191,Z2613,Z2613⟩,Z3619⟩,⟨⟨(R Z783 u12 12),(R Z5158 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 Z1831 40),(R (R Z5816 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2813 126),(R Z7605 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3825⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4366 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z5306 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u44 44),(R Z6754 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4714,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z5621,Z1374,Z1374⟩,⟨Z2405,Z6889,Z2405,Z2405⟩,Z3427⟩,⟨⟨Z657,Z5009,Z657,Z657⟩,⟨(R Z1706 u99 99),Z5734,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2693,(R Z7265 u99 99),Z2693,Z2693⟩,Z3675⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1909,(R (R Z5846 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2854,(R Z7705 u99 99),Z2854,Z2854⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,Z5244,Z938,Z938⟩,⟨(R Z1972 u104 104),(R Z6003 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2922,(R Z7800 u99 99),Z2922,Z2922⟩⟩,⟨⟨(R Z296 u69 69),Z4530,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1174 71),(R Z5456 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2234,Z6807,Z2234,Z2234⟩,(R u126 Z3304 126)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4927,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5652 u63 63) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2504 u104 104),(R Z6990 u52 52),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3501⟩,⟨⟨(R Z704 u94 94),Z5043,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,(R Z5764 u109 109),Z1749,Z1749⟩,⟨Z2744,(R Z7421 u52 52),Z2744,Z2744⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4166 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5265,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z6527 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z332 71),Z4594,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,Z5489,Z1206,Z1206⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6839 u28 28),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3337⟩,⟨⟨(R u76 Z573 76),Z4960,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1614,(R (R Z5692 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2581 u52 52),(R Z7105 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5121 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R (R Z5788 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u62 Z2786 62),(R Z7568 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4242,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u18 18),(R Z5288 u109 109),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z365 71),Z4666,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),Z5604,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2365 62),(R Z6863 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3385⟩,⟨⟨Z599,Z4992,Z599,Z599⟩,⟨(R Z1656 u94 94),Z5715,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2640,Z7216,Z2640,Z2640⟩,Z3635⟩,⟨⟨(R u76 Z795 76),(R (R Z5170 u84 84) u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u108 Z1864 108),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2825,(R Z7633 u28 28),Z2825,Z2825⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4442,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5310,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u44 44),(R Z6762 u52 52),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨Z1385,(R Z5626 u109 109),Z1385,Z1385⟩,⟨(R Z2426 u63 63),Z6893,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3443⟩,⟨⟨Z666,Z5014,Z666,Z666⟩,⟨Z1720,Z5740,Z1720,Z1720⟩,⟨Z2698,(R Z7300 u99 99),Z2698,Z2698⟩,Z3691⟩,⟨⟨(R u65 Z853 65),Z5212,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5856 u63 63) u127 127),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2863,(R Z7721 u52 52),Z2863,Z2863⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5248,Z958,Z958⟩,⟨(R Z1976 u104 104),Z6031,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2928 u104 104),(R Z7822 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4549 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R Z5465 u109 109),Z1187,Z1187⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6811 u99 99),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3317⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨(R u62 Z1520 62),Z5661,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2518 57),(R Z6998 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3510⟩,⟨⟨(R u7 Z713 7),(R (R Z5053 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z5768,Z1753,Z1753⟩,⟨Z2764,(R Z7442 u52 52),Z2764,Z2764⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),Z5272,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u40 Z2035 40),Z6716,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),Z4614,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R (R Z5502 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2318,(R Z6845 u28 28),Z2318,Z2318⟩,Z3353⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4980,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1630 u64 64),(R (R Z5701 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2589,(R Z7145 u99 99),Z2589,Z2589⟩,Z3579⟩,⟨⟨(R u71 Z749 71),(R Z5136 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z5798,Z1787,Z1787⟩,⟨(R u62 Z2792 62),(R Z7588 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4250 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u18 18),Z5293,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u57 Z2099 57),Z6740,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z387,Z4682,Z387,Z387⟩,⟨Z1355,Z5610,Z1355,Z1355⟩,⟨(R u126 Z2388 126),Z6871,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3412⟩,⟨⟨Z626,(R (R Z5001 u63 63) u127 127),Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z7240,Z2652,Z2652⟩,Z3647⟩,⟨⟨Z800,(R Z5179 u84 84),Z800,Z800⟩,⟨Z1885,(R Z5832 u109 109),Z1885,Z1885⟩,⟨Z2832,(R Z7672 u99 99),Z2832,Z2832⟩,Z3858⟩⟩,⟨⟨⟨Z269,Z4470,Z269,Z269⟩,⟨(R u7 Z1145 7),Z5433,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u122 122),Z6771,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z462 u12 12),(R (R Z4730 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1390 u89 89),Z5633,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6899 u52 52),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3451⟩,⟨⟨Z677,Z5018,Z677,Z677⟩,⟨Z1727,Z5747,Z1727,Z1727⟩,⟨Z2706,(R Z7346 u99 99),Z2706,Z2706⟩,Z3708⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5216,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u40 Z1928 40),Z5860,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2874,(R (R Z7746 u28 28) u52 52),Z2874,Z2874⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z5237,Z919,Z919⟩,⟨Z1955,(R (R Z5867 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u40 Z2888 40),(R (R Z7753 u28 28) u99 99),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z289,Z4494,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,(R Z6783 u28 28),Z2209,Z2209⟩,(R u126 Z3201 126)⟩,⟨⟨(R u90 Z472 90),(R Z4914 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u76 Z1426 76),(R (R Z5642 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u40 Z2463 40),(R Z6936 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3470⟩,⟨⟨Z685,(R Z5029 u109 109),Z685,Z685⟩,⟨Z1736,(R (R Z5752 u63 63) u127 127),Z1736,Z1736⟩,⟨(R Z2716 u84 84),(R Z7377 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4119 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z5257 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6095 u52 52),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z321 71),Z4566,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R (R Z5472 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6822 u99 99),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3323⟩,⟨⟨(R Z518 u12 12),(R (R Z4936 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1580 93),Z5670,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2542 121),Z7042,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3521⟩,⟨⟨(R u7 Z722 7),(R Z5066 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z5778 u63 63) u127 127),Z1758,Z1758⟩,⟨(R Z2771 u125 125),(R Z7454 u99 99),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3775⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4209,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1072 u69 69),Z5278,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u40 Z2047 40),(R Z6724 u99 99),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1229 u84 84),Z5588,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2351 62),Z6853,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3373⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4985,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1639,(R (R Z5706 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u82 Z2602 82),(R Z7178 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3615⟩,⟨⟨Z778,(R Z5151 u84 84),Z778,Z778⟩,⟨(R u40 Z1819 40),Z5812,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2807 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3821⟩⟩,⟨⟨⟨Z164,Z4350,Z164,Z164⟩,⟨(R u82 Z1109 82),Z5300,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2125 121),Z6747,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4706 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5616 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2396 u109 109),Z6885,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3422⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5730 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),(R Z7254 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3665⟩,⟨⟨(R u1 Z823 1),(R Z5188 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5839,Z1898,Z1898⟩,⟨(R Z2850 u63 63),(R Z7694 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3963,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,Z5241,Z926,Z926⟩,⟨Z1968,(R (R Z5871 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2909,(R (R Z7768 u28 28) u52 52),Z2909,Z2909⟩⟩,⟨⟨Z293,Z4514,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5453 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2216 108),Z6790,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z479 76),Z4924,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u93 Z1487 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2487 108),(R Z6975 u99 99),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3479⟩,⟨⟨(R Z701 u94 94),Z5036,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,Z5759,Z1743,Z1743⟩,⟨Z2735,(R Z7413 u28 28),Z2735,Z2735⟩,Z3735⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4150 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5262,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z6443 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1201,(R Z5482 u109 109),Z1201,Z1201⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6832 u99 99),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3328⟩,⟨⟨(R u76 Z529 76),Z4957,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1591 93),(R Z5685 u109 109),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2550 121),Z7096,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3530⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,Z5784,Z1762,Z1762⟩,⟨(R u62 Z2780 62),(R Z7471 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3782⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4223 u109 109),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1080,Z5283,Z1080,Z1080⟩,⟨(R u40 Z2053 40),Z6731,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z361 71),Z4651,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1233 u84 84),(R (R Z5597 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u62 Z2360 62),Z6860,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3380⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4989,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1653 u94 94),Z5711,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2632,(R Z7192 u28 28),Z2632,Z2632⟩,Z3620⟩,⟨⟨(R u76 Z785 76),(R (R Z5165 u84 84) u109 109),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u108 Z1858 108),(R Z5817 u109 109),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2815 126),(R Z7612 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4422,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5307,Z1129,Z1129⟩,⟨(R Z2159 u44 44),Z6756,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z428 65),(R (R Z4717 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z5623,Z1375,Z1375⟩,⟨Z2406,Z6890,Z2406,Z2406⟩,Z3428⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨Z2694,(R Z7270 u52 52),Z2694,Z2694⟩,Z3677⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5849 u63 63) u127 127),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2855,(R Z7710 u52 52),Z2855,Z2855⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4086,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z5245,Z940,Z940⟩,⟨(R Z1973 u104 104),Z6005,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2925 u104 104),(R (R Z7801 u52 52) u99 99),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z298 u69 69),Z4534,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1175 71),Z5457,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2241 u99 99),(R Z6808 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u90 Z483 90),Z4928,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5655 u109 109),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2507,(R Z6993 u28 28),Z2507,Z2507⟩,Z3503⟩,⟨⟨Z705,(R (R Z5046 u63 63) u127 127),Z705,Z705⟩,⟨Z1750,(R Z5765 u109 109),Z1750,Z1750⟩,⟨Z2745,(R Z7427 u99 99),Z2745,Z2745⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4178 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u29 29),Z5266,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2023 71),Z6529,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4598,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1207,Z5490,Z1207,Z1207⟩,⟨(R u108 Z2289 108),(R Z6840 u28 28),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3339⟩,⟨⟨(R u76 Z574 76),Z4961,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1620,Z5694,Z1620,Z1620⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z7121 u99 99),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),(R Z5125 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5790 u109 109),Z1771,Z1771⟩,⟨(R u62 Z2787 62),(R Z7578 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4243,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u18 18),(R Z5289 u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2086 57),Z6737,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4670 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5605,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2367 62),(R Z6866 u99 99),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3386⟩,⟨⟨(R Z620 u29 29),(R Z4994 u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1658 u94 94),(R (R Z5716 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2643,(R Z7217 u28 28),Z2643,Z2643⟩,Z3642⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5824 u109 109),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2826,(R Z7641 u52 52),Z2826,Z2826⟩,Z3835⟩⟩,⟨⟨⟨Z247,Z4462,Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2164 108),Z6764,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z447,(R (R Z4726 u63 63) u127 127),Z447,Z447⟩,⟨Z1386,(R Z5628 u109 109),Z1386,Z1386⟩,⟨(R Z2427 u63 63),(R Z6894 u99 99),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3445⟩,⟨⟨Z667,Z5015,Z667,Z667⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨Z2700,Z7304,Z2700,Z2700⟩,Z3694⟩,⟨⟨(R u65 Z856 65),Z5213,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5857,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2864,(R (R Z7734 u28 28) u99 99),Z2864,Z2864⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z5251,Z961,Z961⟩,⟨Z1977,Z6043,Z1977,Z1977⟩,⟨(R Z2929 u104 104),(R (R Z7830 u52 52) u99 99),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4550 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1189,Z5466,Z1189,Z1189⟩,⟨(R u108 Z2273 108),Z6812,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3318⟩,⟨⟨Z509,Z4932,Z509,Z509⟩,⟨Z1553,(R (R Z5662 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2522 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3512⟩,⟨⟨(R u7 Z714 7),(R (R Z5055 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,Z5770,Z1754,Z1754⟩,⟨(R Z2766 u125 125),(R Z7445 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,Z5273,Z1056,Z1056⟩,⟨(R u40 Z2038 40),Z6718,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4618 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z5503,Z1222,Z1222⟩,⟨Z2319,(R (R Z6846 u28 28) u52 52),Z2319,Z2319⟩,Z3355⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4981,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5702,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u82 Z2590 82),(R Z7152 u99 99),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3606⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R (R Z5801 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2795,(R Z7589 u28 28),Z2795,Z2795⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4251 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u18 18),Z5294,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2112 121),(R Z6741 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4689 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5611,Z1358,Z1358⟩,⟨(R u126 Z2390 126),(R Z6872 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3413⟩,⟨⟨(R u93 Z628 93),Z5002,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1672 1),(R Z5725 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R Z7241 u99 99),Z2657,Z2657⟩,Z3649⟩,⟨⟨(R u76 Z801 76),(R Z5180 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1888,(R Z5833 u109 109),Z1888,Z1888⟩,⟨Z2838,(R Z7676 u52 52),Z2838,Z2838⟩,Z3859⟩⟩,⟨⟨⟨Z270,Z4474,Z270,Z270⟩,⟨(R u7 Z1146 7),Z5434,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z6772 u99 99),Z2189,Z2189⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4731 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1391 u89 89),Z5634,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6900,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3452⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨Z1729,Z5748,Z1729,Z1729⟩,⟨Z2709,(R (R Z7355 u28 28) u99 99),Z2709,Z2709⟩,Z3710⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5219,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u40 Z1937 40),(R (R Z5861 u63 63) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2875 u127 127),(R Z7747 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3935,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,Z5238,Z921,Z921⟩,⟨Z1956,(R (R Z5868 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u40 Z2894 40),(R (R Z7757 u28 28) u52 52),(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨Z290,Z4502,Z290,Z290⟩,⟨(R u71 Z1163 71),Z5444,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),Z6785,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 Z3202 126)⟩,⟨⟨Z473,(R Z4917 u84 84),Z473,Z473⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5643,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6939 u99 99),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3471⟩,⟨⟨Z687,(R Z5030 u109 109),Z687,Z687⟩,⟨Z1739,Z5755,Z1739,Z1739⟩,⟨(R Z2717 u84 84),(R Z7380 u99 99),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4122 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z5258,Z976,Z976⟩,⟨(R u7 Z1990 7),Z6407,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z322 71),Z4567,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,Z5477,Z1198,Z1198⟩,⟨(R u108 Z2279 108),Z6826,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3324⟩,⟨⟨Z519,Z4953,Z519,Z519⟩,⟨(R u93 Z1581 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2544 121),(R Z7046 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩,⟨⟨(R u7 Z723 7),(R Z5067 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,Z5779,Z1759,Z1759⟩,⟨Z2772,(R Z7461 u99 99),Z2772,Z2772⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4217,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5279,Z1076,Z1076⟩,⟨(R u40 Z2048 40),Z6725,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3018⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1230 u84 84),(R Z5590 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u62 Z2354 62),(R Z6854 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3375⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4986,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1640,(R (R Z5707 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u82 Z2605 82),(R Z7181 u99 99),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3616⟩,⟨⟨(R Z779 u12 12),(R Z5153 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1822,(R (R Z5813 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u126 Z2809 126),(R Z7596 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3823⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4358,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u82 Z1114 82),Z5301,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2131 u109 109),Z6749,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4707 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5618,Z1372,Z1372⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,Z3424⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨(R u65 Z1703 65),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),(R (R Z7255 u28 28) u52 52),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3670⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1900,(R (R Z5842 u63 63) u127 127),Z1900,Z1900⟩,⟨(R Z2851 u63 63),(R (R Z7695 u28 28) u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3967,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z928,Z5242,Z928,Z928⟩,⟨Z1969,(R (R Z5872 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2911,(R Z7769 u99 99),Z2911,Z2911⟩⟩,⟨⟨(R Z294 u69 69),Z4518,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1171 71),Z5454,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2221 108),(R Z6791 u52 52),(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4925,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5650,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u108 Z2493 108),Z6976,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3498⟩,⟨⟨(R Z702 u94 94),Z5038,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,(R Z5761 u109 109),Z1744,Z1744⟩,⟨Z2741,(R Z7416 u99 99),Z2741,Z2741⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4154 u84 84),Z35,Z35⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z6493 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4586 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1203,Z1203⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6833,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3333⟩,⟨⟨Z535,(R Z4958 u109 109),Z535,Z535⟩,⟨(R Z1604 u127 127),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2551 121),(R Z7097 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3531⟩,⟨⟨(R u71 Z739 71),(R Z5117 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,(R (R Z5785 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u62 Z2781 62),(R (R Z7472 u52 52) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3783⟩⟩,⟨⟨⟨Z88,Z4234,Z88,Z88⟩,⟨Z1084,(R (R Z5284 u63 63) u127 127),Z1084,Z1084⟩,⟨(R u40 Z2054 40),Z6732,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1234 u84 84),(R Z5600 u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u62 Z2362 62),(R Z6861 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3382⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z4990 u63 63) u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1654 u94 94),Z5713,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2635 u52 52),(R Z7195 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3632⟩,⟨⟨Z788,(R (R Z5166 u84 84) u109 109),Z788,Z788⟩,⟨(R u108 Z1859 108),(R Z5819 u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2816 126),(R Z7615 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4423,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5308,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u44 44),(R Z6757 u99 99),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z431 65),(R (R Z4718 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R (R Z5624 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2408,(R Z6891 u28 28),Z2408,Z2408⟩,Z3430⟩,⟨⟨Z664,(R (R Z5011 u63 63) u127 127),Z664,Z664⟩,⟨Z1713,(R (R Z5737 u63 63) u127 127),Z1713,Z1713⟩,⟨Z2695,(R Z7275 u99 99),Z2695,Z2695⟩,Z3689⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5209,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1920 u69 69),(R (R Z5851 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2857,(R Z7715 u99 99),Z2857,Z2857⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4090 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z5246 u63 63) u127 127),Z941,Z941⟩,⟨(R Z1974 u104 104),Z6007,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2926,(R Z7802 u99 99),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z304 7),Z4542,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5458,Z1182,Z1182⟩,⟨(R u108 Z2269 108),Z6809,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u126 Z3306 126)⟩,⟨⟨Z484,(R Z4929 u109 109),Z484,Z484⟩,⟨(R u62 Z1515 62),Z5657,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2509 57),(R (R Z6994 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3505⟩,⟨⟨(R u7 Z707 7),(R (R Z5050 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z5766 u109 109),Z1751,Z1751⟩,⟨Z2758,(R Z7437 u99 99),Z2758,Z2758⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4182 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1051 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6713,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u57 Z2948 57)⟩,⟨⟨Z334,Z4602,Z334,Z334⟩,⟨Z1210,(R (R Z5493 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2310,(R (R Z6841 u28 28) u99 99),Z2310,Z2310⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z4965 u63 63) u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5696,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z7130 u28 28) u99 99),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5794 u109 109),Z1773,Z1773⟩,⟨(R u62 Z2789 62),(R Z7581 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4246,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1099 u18 18),(R Z5290 u109 109),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u57 Z2089 57),(R Z6738 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4671 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5607 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 Z2368 62),(R (R Z6867 u52 52) u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3388⟩,⟨⟨Z621,Z4998,Z621,Z621⟩,⟨Z1659,Z5719,Z1659,Z1659⟩,⟨Z2644,(R Z7220 u99 99),Z2644,Z2644⟩,Z3644⟩,⟨⟨(R u76 Z797 76),(R Z5174 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1871,Z1871⟩,⟨Z2828,(R (R Z7645 u28 28) u99 99),Z2828,Z2828⟩,Z3839⟩⟩,⟨⟨⟨Z267,(R (R Z4466 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2173 108),Z6766,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u62 Z3181 62)⟩,⟨⟨Z458,(R (R Z4727 u63 63) u127 127),Z458,Z458⟩,⟨(R Z1388 u89 89),(R Z5630 u109 109),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6895,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3446⟩,⟨⟨Z675,Z5016,Z675,Z675⟩,⟨Z1724,(R (R Z5742 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2703,(R Z7322 u28 28),Z2703,Z2703⟩,Z3696⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5214 u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨(R Z2872 u127 127),(R (R Z7741 u28 28) u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5254,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6057,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R Z2930 u104 104)⟩,⟨⟨(R u7 Z317 7),(R (R Z4551 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z5467,Z1193,Z1193⟩,⟨(R u108 Z2274 108),Z6815,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3319⟩,⟨⟨Z512,Z4933,Z512,Z512⟩,⟨Z1558,Z5666,Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R Z7009 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3515⟩,⟨⟨(R u7 Z716 7),(R (R Z5056 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R (R Z5773 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2767 u125 125),(R (R Z7446 u28 28) u99 99),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4193,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u93 Z1058 93),Z5274,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u40 Z2041 40),Z6720,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4619 u63 63) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1223,(R (R Z5505 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2320,(R Z6847 u28 28),Z2320,Z2320⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4982,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5703,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u82 Z2596 82),(R Z7155 u99 99),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3609⟩,⟨⟨Z758,(R Z5144 u84 84),Z758,Z758⟩,⟨Z1790,(R (R Z5806 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u126 Z2800 126),(R (R Z7590 u28 28) u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3810⟩⟩,⟨⟨⟨Z160,Z4322,Z160,Z160⟩,⟨(R u82 Z1103 82),Z5295,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2117 121),Z6742,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4690 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,Z5612,Z1361,Z1361⟩,⟨(R u126 Z2391 126),(R Z6881 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3415⟩,⟨⟨(R u93 Z631 93),Z5003,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1675 1),(R Z5726 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2660 u99 99),(R Z7246 u52 52),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3651⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1893,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1893,Z1893⟩,⟨(R Z2847 u63 63),(R Z7689 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩,Z3860⟩⟩,⟨⟨⟨Z271,Z4478,Z271,Z271⟩,⟨(R u7 Z1148 7),Z5436,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z6776,Z2204,Z2204⟩,(R u62 Z3192 62)⟩,⟨⟨(R u76 Z467 76),(R Z4904 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 Z1421 90),(R (R Z5637 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2452 u127 127),(R Z6907 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3456⟩,⟨⟨Z680,(R (R Z5020 u63 63) u127 127),Z680,Z680⟩,⟨Z1732,(R (R Z5749 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2713,(R Z7359 u28 28),Z2713,Z2713⟩,Z3712⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5221 u63 63) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u40 Z1940 40),(R (R Z5862 u63 63) u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2876 u127 127),(R (R Z7748 u28 28) u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3939,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R Z5239 u109 109),Z922,Z922⟩,⟨Z1957,Z5869,Z1957,Z1957⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7766 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z291,Z4506,Z291,Z291⟩,⟨(R u71 Z1165 71),Z5445,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),(R Z6786 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1433 90),(R (R Z5646 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2481 108),(R Z6961 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3472⟩,⟨⟨Z689,(R Z5032 u109 109),Z689,Z689⟩,⟨Z1740,Z5757,Z1740,Z1740⟩,⟨(R Z2718 u84 84),(R (R Z7381 u52 52) u99 99),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5259,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z6409 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),Z4570,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,(R (R Z5480 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6829 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3326⟩,⟨⟨(R u76 Z523 76),Z4955,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1582 93),Z5676,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2547 121),(R Z7061 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3525⟩,⟨⟨(R u7 Z725 7),(R Z5071 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R (R Z5782 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u62 Z2774 62),(R Z7466 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3778⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4218,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1078,Z5281,Z1078,Z1078⟩,⟨(R u40 Z2049 40),(R Z6729 u52 52),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1231 u84 84),Z5594,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u62 Z2356 62),(R Z6856 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3376⟩,⟨⟨(R u76 Z589 76),Z4987,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1649,(R Z5709 u109 109),Z1649,Z1649⟩,⟨(R Z2607 u122 122),Z7189,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3618⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z1825 40),(R (R Z5815 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u126 Z2812 126),(R Z7603 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4365 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u82 Z1115 82),(R (R Z5302 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2136,Z6753,Z2136,Z2136⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4710,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5619,Z1373,Z1373⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,Z3425⟩,⟨⟨Z654,Z5008,Z654,Z654⟩,⟨(R u65 Z1704 65),Z5732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),(R Z7256 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3671⟩,⟨⟨(R Z833 u18 18),(R Z5190 u84 84),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1903,Z5843,Z1903,Z1903⟩,⟨Z2852,(R Z7703 u52 52),Z2852,Z2852⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5243,Z932,Z932⟩,⟨(R Z1971 u104 104),(R Z6001 u99 99),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2917,(R Z7797 u99 99),Z2917,Z2917⟩⟩,⟨⟨(R Z295 u69 69),(R Z4522 u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1172 71),Z5455,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2222 108),Z6806,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z481 76),Z4926,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5651 u63 63) u127 127),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u108 Z2499 108),(R Z6980 u52 52),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3500⟩,⟨⟨(R Z703 u94 94),(R (R Z5041 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5762 u109 109),Z1746,Z1746⟩,⟨Z2743,Z7420,Z2743,Z2743⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),Z5264,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2018 71),(R Z6495 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4587 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,Z5488,Z1205,Z1205⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6836,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3335⟩,⟨⟨Z545,Z4959,Z545,Z545⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2560,(R Z7100 u99 99),Z2560,Z2560⟩,Z3534⟩,⟨⟨(R u71 Z740 71),(R Z5120 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1767,(R (R Z5787 u63 63) u127 127),Z1767,Z1767⟩,⟨(R u62 Z2783 62),(R Z7473 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4237,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R Z5286 u109 109),Z1092,Z1092⟩,⟨(R u40 Z2055 40),Z6733,(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z363 71),Z4662,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),Z5601,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2364 62),Z6862,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3384⟩,⟨⟨(R u76 Z593 76),Z4991,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1655 u94 94),Z5714,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2637 u52 52),Z7199,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3633⟩,⟨⟨(R u76 Z790 76),(R (R Z5168 u84 84) u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1860,(R Z5821 u109 109),Z1860,Z1860⟩,⟨(R u126 Z2818 126),(R (R Z7616 u52 52) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4430,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,Z6761,Z2161,Z2161⟩,(R Z3119 u122 122)⟩,⟨⟨(R Z436 u89 89),(R (R Z4719 u63 63) u127 127),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1384,(R Z5625 u109 109),Z1384,Z1384⟩,⟨(R Z2425 u63 63),Z6892,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3441⟩,⟨⟨Z665,(R Z5013 u109 109),Z665,Z665⟩,⟨Z1714,Z5739,Z1714,Z1714⟩,⟨Z2697,(R (R Z7276 u52 52) u99 99),Z2697,Z2697⟩,Z3690⟩,⟨⟨(R u65 Z849 65),Z5211,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u69 69) u109 109),(R (R Z5852 u63 63) u127 127),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2858,(R (R Z7716 u52 52) u99 99),Z2858,Z2858⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z5247,Z943,Z943⟩,⟨Z1975,Z6029,Z1975,Z1975⟩,⟨(R Z2927 u104 104),(R Z7820 u99 99),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z309 7),Z4546,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1183,(R (R Z5463 u63 63) u127 127),Z1183,Z1183⟩,⟨(R u108 Z2270 108),Z6810,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u90 Z485 90),Z4930,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1516 62),Z5659,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2512 57),(R Z6995 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3506⟩,⟨⟨(R u7 Z710 7),Z5051,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1752,Z1752⟩,⟨Z2761,Z7441,Z2761,Z2761⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,Z5271,Z1053,Z1053⟩,⟨(R u40 Z2031 40),Z6715,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z335 7),Z4610,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R (R Z5498 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2316,(R Z6842 u28 28),Z2316,Z2316⟩,Z3352⟩,⟨⟨(R u76 Z578 76),Z4979,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5697 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7138 u99 99),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3574⟩,⟨⟨(R u71 Z748 71),(R Z5134 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1779,Z1779⟩,⟨(R u62 Z2790 62),(R Z7586 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4249 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1100,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1100,Z1100⟩,⟨(R u57 Z2095 57),Z6739,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z386 u104 104),Z4674,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1341,Z5608,Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R Z6868 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨(R Z625 u29 29),Z5000,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R Z7225 u52 52),Z2646,Z2646⟩,Z3645⟩,⟨⟨Z799,(R (R (R Z5177 u63 63) u84 84) u127 127),Z799,Z799⟩,⟨Z1879,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1879,Z1879⟩,⟨Z2829,(R (R Z7650 u28 28) u52 52),Z2829,Z2829⟩,Z3854⟩⟩,⟨⟨⟨Z268,(R (R Z4467 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1143 7),Z5432,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2177 108),Z6768,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u62 Z3182 62)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4729 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1389 u89 89),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2449 u109 109),Z6898,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3449⟩,⟨⟨Z676,Z5017,Z676,Z676⟩,⟨Z1726,(R (R Z5746 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2704,(R Z7325 u99 99),Z2704,Z2704⟩,Z3707⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5215,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u40 Z1925 40),(R (R Z5859 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2873 u127 127),(R Z7742 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4117 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5255,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6059,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z319 71),Z4554,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1194,Z5469,Z1194,Z1194⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6816 u52 52),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3321⟩,⟨⟨(R Z514 u12 12),Z4934,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1559,Z5667,Z1559,Z1559⟩,⟨(R u121 Z2538 121),(R Z7019 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3517⟩,⟨⟨(R u7 Z719 7),(R Z5058 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨(R Z2769 u125 125),(R Z7450 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4195,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1064 93),Z5275,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u40 Z2042 40),(R Z6721 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z339 7),(R Z4626 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,(R (R Z5507 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2321,Z6848,Z2321,Z2321⟩,Z3359⟩,⟨⟨(R u76 Z584 76),(R Z4983 u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1637,(R (R Z5704 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2598,(R (R Z7156 u52 52) u99 99),Z2598,Z2598⟩,Z3611⟩,⟨⟨Z768,(R Z5146 u84 84),Z768,Z768⟩,⟨Z1791,(R (R Z5810 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u126 Z2803 126),(R Z7591 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3811⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4334,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,(R (R Z5297 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6745,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z395 1),(R (R Z4691 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1363 u28 28),Z5613,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),Z6882,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3417⟩,⟨⟨(R u93 Z637 93),(R Z5004 u109 109),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1692 65),(R Z5728 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z7249 u28 28),Z2661,Z2661⟩,Z3661⟩,⟨⟨Z808,(R (R (R Z5186 u63 63) u84 84) u127 127),Z808,Z808⟩,⟨Z1894,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1894,Z1894⟩,⟨Z2848,(R (R Z7690 u28 28) u99 99),Z2848,Z2848⟩,Z3861⟩⟩,⟨⟨⟨Z287,Z4486,Z287,Z287⟩,⟨(R u7 Z1149 7),Z5437,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6780,Z2207,Z2207⟩,(R u62 Z3193 62)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4908 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5639,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6925 u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3458⟩,⟨⟨Z682,Z5025,Z682,Z682⟩,⟨Z1734,Z5750,Z1734,Z1734⟩,⟨(R Z2714 u84 84),(R (R Z7360 u28 28) u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3713⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5235,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1943,Z5863,Z1943,Z1943⟩,⟨(R Z2877 u127 127),(R (R Z7751 u28 28) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29767 ok29767)
