import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 936842186887659562) (lf 57349)) (node (lf 15235113123) (lf 1116998268757737496) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 9150666024534118629430) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 134703329247300) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 8486403079600620503068) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964745) (lf 8855464081656258527296) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900334251) (lf 8781559980984648679432) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 11879456905) (lf 109960223260744) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 8855392013067104190508) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 1117009263874277460) (lf 5436465227) (lf 5436465227)) (node (lf 141303419117745) (lf 7453277321781414592534) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1286173) (lf 1117019160485757030) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 9150566944242804670516) (lf 136902151184565) (lf 136902151184565)) (node (lf 1744981) (lf 1103492968776024076) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 8781559994178788212768) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335429) (lf 3219847) (lf 909835988728627270) (lf 1335429)) (node (lf 15369347237) (lf 1026937269984591896) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 8412670162993851039802) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1103496271471706186) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 1053941278180196404) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309604) (lf 8634112140179386712092) (lf 26391299309604) (lf 26391299309604)) (node (lf 936859236700815496) (lf 8412670170690432434248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177933) (lf 7453205258689818394636) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 7822239241346715402292) (lf 3557187603) (lf 3557187603)) (node (lf 16040714443) (lf 8855464095949909688410) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 7453205266386399789082) (lf 2040053) (lf 2040053))) (node (node (lf 2080595991) (lf 810742494416699416) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 9150422830154240180278) (lf 104466155389082) (lf 104466155389082)) (node (lf 122059885166742) (lf 1103472079396962336) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244315) (lf 7453340379872779288612) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 9328918552) (lf 936853182003937342) (lf 2483134469)) (node (lf 127005875298467) (lf 1117018059967332376) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111478853765) (lf 9150666026733141884986) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 7453178234893030866952) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590002182) (lf 1026920779659116598) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 819749696624312364) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 8486529204579442917448) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090855) (lf 7674638245168773726220) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10256524826167014998022) (lf 1080980467862077524) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 434226) (lf 8043645206227906461748) (lf 434226) (lf 434226)) (node (lf 53331750363153) (lf 9150621013826612281444) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007277) (lf 7674701303260138422298) (lf 2007277) (lf 2007277))) (node (node (lf 1318945) (lf 981883680853491736) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 8855337975369133785142) (lf 12953575611) (lf 12953575611)) (node (lf 51683154083914) (lf 1103486373316771876) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326247) (lf 7453277330577507614758) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 1053928084040663068) (lf 581639) (lf 581639)) (node (lf 1450121) (lf 8855247889082935050268) (lf 1450121) (lf 1450121)) (node (lf 12027736542807803314182) (lf 8043735284817523802176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16711983305) (lf 792708307113869320) (lf 16711983305) (lf 16711983305))) (node (node (lf 1187857) (lf 954868683179196480) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 7527172396562072010796) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082885) (lf 1053954470105055308) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 7453178242589612261398) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 125353654517856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957911) (lf 8412634130898297126964) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080978823360086160) (lf 1103490769484300296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3162371) (lf 792721501253402656) (lf 3162371) (lf 3162371))) (node (node (lf 88521290514576) (lf 918836583665713176) (lf 88521290514576) (lf 88521290514576)) (node (lf 4362469408) (lf 8486484158687564480566) (lf 4362469408) (lf 4362469408)) (node (lf 12913153249393756454942) (lf 1103503965637296166) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195205) (lf 8191264187117543702566) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 882802289893998640) (lf 548869)) (node (lf 55528894341157) (lf 109957605818392) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 16443179096) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 918833285130780683) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 8486457122796149047324) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852041) (lf 9150639008433912496192) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 6051207673089068548108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 1026930672914726923) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 8855419034664868462636) (lf 16174686381) (lf 16174686381)) (node (lf 5302214727) (lf 9150611997831264501844) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 101165136805910) (lf 974899) (lf 974899))) (node (node (lf 1946370060) (lf 1117021359509012586) (lf 1946370060) (lf 1946370060)) (node (lf 1531963) (lf 1080962874132398132) (lf 1531963) (lf 1531963)) (node (lf 5704925252) (lf 1103469879702585366) (lf 5704925252) (lf 5704925252)) (node (lf 3211535) (lf 7453232293481722200100) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 94567060045848) (lf 111063023157322) (lf 1597575)) (node (lf 125906229502117) (lf 1117009263874179096) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150469) (lf 8634058113476532584506) (lf 55530505150469) (lf 55530505150469)) (node (lf 55531914428452) (lf 134706147213400) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112710479093893) (lf 1116991672695062580) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 9150666010240467468316) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 9150539933640156676168) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 7453223273088327909388) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147990661) (lf 1080976069815566412) (lf 12147990661) (lf 12147990661)) (node (lf 12282405043) (lf 8633895980591412068404) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 8855491117547673960538) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 828752501724708890) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 954857684640038936) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 8043645207327418089526) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426865737) (lf 134702523744288) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 891802892078989348) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122437) (lf 128651921014808) (lf 891820484265033796) (lf 1122437)) (node (lf 1368229) (lf 1117024657037197336) (lf 1368229) (lf 1368229)) (node (lf 125908377182341) (lf 900825485033406528) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 720650713075810312) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 1116992771199516683) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478226456714) (lf 8634112164368642523208) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194343) (lf 936849886958714892) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282224791) (lf 1117009265149542484) (lf 12282224791) (lf 12282224791)) (node (lf 12148170917) (lf 9150449850652492824628) (lf 12148170917) (lf 12148170917)) (node (lf 101553901350691461298454544) (lf 9150666050922397696102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248805055) (lf 909811793030365210) (lf 17248805055) (lf 17248805055))) (node (node (lf 53328528777241) (lf 1053941275965161496) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309471) (lf 8486421108292781178934) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066955) (lf 1103496268921569316) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 891813892429758502) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 810742500255236140) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 9150404801462079504412) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 8634031095177303195712) (lf 13893181639) (lf 13893181639)) (node (lf 2040049) (lf 936849886690279432) (lf 2040049) (lf 2040049))) (node (node (lf 5435957261) (lf 1026926274868150283) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 8412616112101741101100) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871693) (lf 9150621000632472748108) (lf 130305886871693) (lf 130305886871693)) (node (lf 7583957040) (lf 8191075027137100775446) (lf 7583957040) (lf 7583957040))) (node (node (lf 120407194837147) (lf 128649974775819) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 8043735278220454035508) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704933395) (lf 1103503963624030216) (lf 5704933395) (lf 5704933395)) (node (lf 3252619) (lf 7453340377673756033056) (lf 3252619) (lf 3252619))) (node (node (lf 105563922071696) (lf 1026922976333217816) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115691323553) (lf 1026920777310273590) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070879) (lf 1103489672254357546) (lf 14967070879) (lf 14967070879)) (node (lf 3211591) (lf 792726998811541546) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 936845485422542896) (lf 548875)) (node (lf 10773348923200854310916) (lf 1080973869248479256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 900822186498523194) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1103490773108179006) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217674757) (lf 98965106982964) (lf 42334217674757) (lf 42334217674757)) (node (lf 8633913991695816810634) (lf 8412697168098940895260) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 110514274869385) (lf 918844281589432392) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458493610) (lf 675616915825278988) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5570256915) (lf 1117002666804314119) (lf 5570256915) (lf 5570256915)) (node (lf 12953460881) (lf 1080958476085887020) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 9150639019429028773972) (lf 7449731143) (lf 7449731143)) (node (lf 64877763379250) (lf 7453376400973216923670) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10537361549) (lf 1117024658312331376) (lf 10537361549) (lf 10537361549)) (node (lf 34088820293658) (lf 8855464075059188760628) (lf 34088820293658) (lf 34088820293658)) (node (lf 14967005383) (lf 134702523662358) (lf 14967005383) (lf 14967005383)) (node (lf 3326223) (lf 7453250307880231714852) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 999913478834339920) (lf 1335443)) (node (lf 1368103) (lf 125351037239320) (lf 1368103) (lf 1368103)) (node (lf 117111478853827) (lf 1053944574500405306) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676901) (lf 7453115184498247565320) (lf 15906676901) (lf 15906676901))) (node (node (lf 7526974222789667537028) (lf 900819990092513334) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 810742497369554988) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291233317385855918090) (lf 8634058121173113978952) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 7453232280287582666764) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 98966516678788) (lf 981901276328181844) (lf 98966516678788) (lf 98966516678788)) (node (lf 12550856883) (lf 7822257255745224917044) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 1053967664244621408) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121139288) (lf 828755800259641370) (lf 8121139288) (lf 8121139288))) (node (node (lf 12819112095) (lf 1035922479140667416) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148511) (lf 9150449851752004452406) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287234073) (lf 1103496268653133856) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326241) (lf 936838888352776228) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 136348770959384) (lf 936857580050448454) (lf 11074117765)) (node (lf 12416589989) (lf 9150359765465805717532) (lf 12416589989) (lf 12416589989)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081639) (lf 7453223270889304653832) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695883) (lf 102263910301754) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 8043735291414593568844) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 882782498684698636) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48929945346057) (lf 1035947767908483083) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307680279) (lf 900818887963639860) (lf 34638307680279) (lf 34638307680279)) (node (lf 132505178579145) (lf 1103469878763061256) (lf 132505178579145) (lf 132505178579145)) (node (lf 17181687998) (lf 7453223284083444187168) (lf 17181687998) (lf 17181687998))) (node (node (lf 53330676293649) (lf 954863182198259736) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819292335) (lf 954863183003811894) (lf 12819292335) (lf 12819292335)) (node (lf 122060489244874) (lf 1103478676869480486) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205143287027277830) (lf 981879285827190828) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827831861283) (lf 9150422815860589019164) (lf 58827831861283) (lf 58827831861283)) (node (lf 15503843527) (lf 8412697187890150195264) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 7674728314962298044424) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 1116998270033264704) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 7822338316140471222316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886822541) (lf 981901273442500692) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952559) (lf 7453223278585886048278) (lf 17248952559) (lf 17248952559))) (node (node (lf 102815008776339) (lf 136348770959456) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552431766) (lf 8634031088580233429044) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698586323) (lf 1103472078054785036) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 7453367399271520305184) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 1116994970222805016) (lf 2886000675) (lf 2886000675)) (node (lf 869299194036617376) (lf 1116992771199860790) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690018385) (lf 1103486374122078256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7453340383171314171946) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 891820490707484740) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1026932871938015256) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336097181763) (lf 8855337977568157040698) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 1103496271069052996) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 1035926879402246196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1116978477548699676) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 8855355999663247949896) (lf 14027399365) (lf 14027399365)) (node (lf 15906726117) (lf 6493947545257412608012) (lf 15906726117) (lf 15906726117))) (node (node (lf 1728659) (lf 954875280248963148) (lf 1728659) (lf 1728659)) (node (lf 8855301943827497320592) (lf 9150638997438796218412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966989007) (lf 1053962166686449754) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 8191264178321450680342) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 954848888546885656) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 8855491096656953032756) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899888326) (lf 1103503964563554326) (lf 14899888326) (lf 14899888326)) (node (lf 3277079) (lf 792723700276658212) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 109960491499544) (lf 7453376422963449479230) (lf 1089541)) (node (lf 12282290339) (lf 136347495694360) (lf 12282290339) (lf 12282290339)) (node (lf 117111747322053) (lf 8855464078357723643962) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 6493929528659879837704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 981884783385329718) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 7379517379178834346028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120410282221763) (lf 1035937872303882312) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833839) (lf 7453250294686092181516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954862087519223940) (lf 1026937272601968724) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12550824083) (lf 8855274923874838855732) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 1117019159478976608) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018041) (lf 909828290133966874) (lf 17249018041) (lf 17249018041))) (node (node (lf 14966579355) (lf 864790088797028376) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 900819987475267638) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12691900407449987383320) (lf 1103473179177041956) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211559) (lf 7231889380094826070054) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 954848892238331932) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 810733701276532764) (lf 1515685) (lf 1515685)) (node (lf 43435608825923) (lf 8486421113790339317824) (lf 43435608825923) (lf 43435608825923)) (node (lf 1892553) (lf 747672310840082440) (lf 1892553) (lf 1892553))) (node (node (lf 1433759) (lf 1116994970222805003) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 43985633099844) (lf 9150539935839179931724) (lf 43985633099844) (lf 43985633099844)) (node (lf 16040911055) (lf 909804096448970764) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738724379) (lf 1117012562409111563) (lf 50031738724379) (lf 50031738724379)) (node (lf 279253416822489110) (lf 8855337974269622157364) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 1080978823360118984) (lf 1103478674856214536) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2105537) (lf 7674593220167616217120) (lf 2105537) (lf 2105537))) (node (node (lf 87046201075363972919787536) (lf 1035927976698888216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356162593) (lf 8855392018564662329398) (lf 35738356162593) (lf 35738356162593)) (node (lf 999919527894007962) (lf 1103490771497566246) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277119) (lf 7453367402570055188518) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138699) (lf 1026915279751708683) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 7527172387765978988572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964805) (lf 1026926274868412480) (lf 48933166964805) (lf 48933166964805)) (node (lf 60480320782378) (lf 891787498916200456) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 10805715085) (lf 954873077803057163) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697804) (lf 1026937269984690260) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177937) (lf 747680007421476886) (lf 16175177937) (lf 16175177937))) (node (node (lf 6862900449933387776138) (lf 1117018060974129252) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526455) (lf 8412697181293080428596) (lf 12953526455) (lf 12953526455)) (node (lf 1728707) (lf 134702523580428) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 891800693055733792) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 105559559241752) (lf 11476983971) (lf 11476983971)) (node (lf 1153027619828400288) (lf 9150611981338590085174) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332622901328) (lf 1103496269726875696) (lf 53332622901328) (lf 53332622901328)) (node (lf 3293515) (lf 8781532978078582079530) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 909828291610361904) (lf 90117)) (node (lf 8338730055520019054755) (lf 918844280247222296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 7379562422871689527354) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 134703463465030) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 8855337961075482624028) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852101) (lf 9150611986836148224064) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900137643) (lf 936823495189987336) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940553) (lf 109957605818379) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 9150539918246993887276) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465223) (lf 8486529211176512684116) (lf 5436465223) (lf 5436465223)) (node (lf 9445818464107209818288) (lf 792716003695263766) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236557) (lf 1117019159478976523) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 1026919677798645812) (lf 16711622837) (lf 16711622837)) (node (lf 48384216547396) (lf 1103496267310956556) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293453) (lf 936836689329520672) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597573) (lf 9059893259) (lf 936857586492899398) (lf 1597573)) (node (lf 12148056197) (lf 1035944469373550616) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 8634031091878768312378) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 134703731114058) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112710479126669) (lf 1080962875676033076) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 8855473069064303984668) (lf 26391299309580) (lf 26391299309580)) (node (lf 1663051) (lf 8486457146985404858440) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 720652912099065868) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147990675) (lf 1035940071326973963) (lf 12147990675) (lf 12147990675)) (node (lf 3959873587) (lf 8043600170231632674868) (lf 3959873587) (lf 3959873587)) (node (lf 14966972615) (lf 9150612001129799385178) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 8191075029336124031002) (lf 2007269) (lf 2007269))) (node (node (lf 4228112411) (lf 837764092583575576) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 7379562420672666271798) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332425) (lf 1103473178908606496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 7453367401470543560740) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 125353654517784) (lf 8191291221909447508030) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1117019159478976536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 7527172407557188288576) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 828750301493461000) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187979) (lf 1035927978913873974) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 8634103157169387765832) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194347) (lf 792710506137124876) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256632915856673923078) (lf 1117009263874179079) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557179428) (lf 864790090944610356) (lf 3557179428) (lf 3557179428)) (node (lf 101553310987325458780586000) (lf 9150639028225121796196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181868268) (lf 7305793443383040573466) (lf 17181868268) (lf 17181868268))) (node (node (lf 35736342749213) (lf 98962489376792) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575607) (lf 9150485880549023481910) (lf 12953575607) (lf 12953575607)) (node (lf 51683154083866) (lf 1103489671851704356) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162411) (lf 792724799788285990) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 1116978477548142603) (lf 1122439) (lf 1122439)) (node (lf 1515657) (lf 9150395794262824747036) (lf 1515657) (lf 1515657)) (node (lf 12027736546106405347334) (lf 954868680561950784) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040037) (lf 882806691161735176) (lf 2040037) (lf 2040037))) (node (node (lf 1140957193) (lf 981890281211904064) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 7822320301741961707564) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 1117004865827766348) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584202832) (lf 6051252714582900473878) (lf 7584202832) (lf 7584202832))) (node (node (lf 85232590957989897477251082) (lf 126452897726560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015777091735) (lf 8486421107193269551156) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080978823225868432) (lf 1103492968507588616) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3187075) (lf 909828290536620064) (lf 3187075) (lf 3187075))) (node (node (lf 105563922088092) (lf 954865381221548056) (lf 105563922088092) (lf 105563922088092)) (node (lf 106115691389105) (lf 8634058111277509328950) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312652513787934) (lf 1103512761730449446) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3227973) (lf 936839987864404006) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548871) (lf 3342681) (lf 891809489148756016) (lf 548871)) (node (lf 55528357404677) (lf 1026930672914726936) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624729795) (lf 7527172404258653405242) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 134705074077790) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155085) (lf 954862082686615559) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8634031075386093895708) (lf 129205167022243) (lf 129205167022243)) (node (lf 396360752573235268) (lf 9150666030031676768320) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 129207851638955) (lf 6272568601973985820684) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 1026930675532202056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 9150566939844758159404) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 8855473099850629562452) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7453340372176197894166) (lf 811091) (lf 811091))) (node (node (lf 2147721228) (lf 1117021359777448042) (lf 2147721228) (lf 2147721228)) (node (lf 34638576050203) (lf 1116991671688233012) (lf 34638576050203) (lf 34638576050203)) (node (lf 5906276420) (lf 1103472078725873686) (lf 5906276420) (lf 5906276420)) (node (lf 3244303) (lf 747687704002871332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 94567328481304) (lf 999910180299456586) (lf 1204363)) (node (lf 125905692565637) (lf 119853210615832) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 9150566947541339553850) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778552356) (lf 6051162634893771505672) (lf 6778552356) (lf 6778552356))) (node (node (lf 112711552835717) (lf 1116991671687872523) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 6715425585324827770924) (lf 130303739125901) (lf 130303739125901)) (node (lf 58829979639883) (lf 981894676372734024) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855504637150434525356) (lf 738667310608580620) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295474309) (lf 1080976068271767563) (lf 14295474309) (lf 14295474309)) (node (lf 12550840499) (lf 8855256909476329340980) (lf 12550840499) (lf 12550840499)) (node (lf 44535523156041) (lf 9150639022727563657306) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147447) (lf 7453223280784909303834) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375858207) (lf 981879282806915096) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 864791190456238134) (lf 35738356211759) (lf 35738356211759)) (node (lf 48933972287513) (lf 1103489671583268896) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 7674755351953225105444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 128652189450264) (lf 7674755369545411149892) (lf 11074084997)) (node (lf 1450151) (lf 7379472334386467536924) (lf 1450151) (lf 1450151)) (node (lf 8412670172896167502018) (lf 8412616123096857378880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128805) (lf 6272631650169745866760) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695889) (lf 1116992772475125814) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 7379535393577343860780) (lf 7449468971) (lf 7449468971)) (node (lf 8634058123378647646346) (lf 9150620998433449492552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 101164465717260) (lf 16175194319) (lf 16175194319))) (node (node (lf 819742003734659206) (lf 119855827910746) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416622757) (lf 7527172400960118521908) (lf 12416622757) (lf 12416622757)) (node (lf 114912858317001) (lf 9150666053121420951658) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040845503) (lf 8191264180520473935898) (lf 16040845503) (lf 16040845503))) (node (node (lf 53330676293661) (lf 1080962874132037656) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325111) (lf 8855355989767643299894) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 134701180977188) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 819749699241558060) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438613270563) (lf 7379535384781250838556) (lf 32438613270563) (lf 32438613270563)) (node (lf 15503794375) (lf 8855392024062220468288) (lf 15503794375) (lf 15503794375)) (node (lf 1974473) (lf 101164197281800) (lf 1974473) (lf 1974473))) (node (node (lf 2214731785) (lf 1035933474257109003) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 8486403088396713525292) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 8855491109851092566092) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194349) (lf 6272631657866327261206) (lf 16175194349) (lf 16175194349))) (node (node (lf 102814874558611) (lf 128652189450336) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552530086) (lf 954862083492184116) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6107586627) (lf 1103512759717183496) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 7674701306558673305632) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1035930175722176536) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 1035927976699232310) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070927) (lf 1103490771766001706) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 909828291207708714) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 1071953475720118320) (lf 286739)) (node (lf 11611185315) (lf 1117002666804314136) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 8412616119798322495546) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1103492972131467326) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 98962489376779) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 9150566931048665137180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399367) (lf 8412634141893413404744) (lf 14027399367) (lf 14027399367)) (node (lf 1062978719843958954) (lf 6051225687487578062860) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237139) (lf 1117002667811340360) (lf 1237139) (lf 1237139)) (node (lf 16174817457) (lf 1116987273641721900) (lf 16174817457) (lf 16174817457)) (node (lf 7449862223) (lf 9150666041026793046100) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 891795195497594902) (lf 2007267) (lf 2007267))) (node (node (lf 10805813389) (lf 810733698323546136) (lf 10805813389) (lf 10805813389)) (node (lf 32438948806682) (lf 9150611980239078457396) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967005335) (lf 1103492969447112726) (lf 14967005335) (lf 14967005335)) (node (lf 3162391) (lf 765702102512386084) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 100064886702104) (lf 130854232637528) (lf 1597587)) (node (lf 10846928735012479320070) (lf 126450683084824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289283) (lf 1080966172667281466) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 630578720528236552) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 954863182198259719) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 8412526040109193527340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385788735498) (lf 8855419050058031251528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 747674509863337996) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 116558702723204) (lf 116557293027412) (lf 116558702723204) (lf 116558702723204)) (node (lf 12282388643) (lf 837768493180338228) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 1080989262411497568) (lf 62127843434569) (lf 62127843434569)) (node (lf 991350) (lf 7453250302382673575962) (lf 991350) (lf 991350))) (node (node (lf 14966595743) (lf 1053936877918584856) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 7527172402059630149686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769369) (lf 134700912541728) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195173) (lf 1071946878650351652) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 936859779073704010) (lf 13221601413)) (node (lf 11879620745) (lf 6715425576528734748700) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974503) (lf 738665111585325064) (lf 1974503) (lf 1974503))) (node (node (lf 1302663) (lf 1026922976333217803) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 7379562415175108132908) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 954875277631717452) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 7453376395475658784780) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48930482233353) (lf 1035947770391609434) (lf 48930482233353) (lf 48930482233353)) (node (lf 30239992635415) (lf 8412616116499787612212) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912724066449) (lf 1103472077786349576) (lf 114912724066449) (lf 114912724066449)) (node (lf 15973728446) (lf 738678305724858400) (lf 15973728446) (lf 15973728446))) (node (node (lf 87045020344130017658339344) (lf 981884780365135896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819292319) (lf 8412670160794827784246) (lf 12819292319) (lf 12819292319)) (node (lf 122060489244826) (lf 134702523793446) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260721) (lf 1071957877524906022) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13490004101) (lf 94567060471852) (lf 13490004101) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 7379562406379015110684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 8634058116775067467840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 882780299661443080) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 918844284206678088) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 918828888426643500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1062963875027697860) (lf 8412697198885266473044) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194321) (lf 738672808166719510) (lf 16175194321) (lf 16175194321))) (node (node (lf 120407194820755) (lf 1035953265466703883) (lf 120407194820755) (lf 120407194820755)) (node (lf 855784546461073558) (lf 8855392017465150701620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14295916739) (lf 1103473177566429196) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 882793493800976416) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 900825483422728216) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231119024) (lf 8486529194683838267446) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690018337) (lf 1103489672657010736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162443) (lf 7305793452179133595690) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 909834889216999492) (lf 1106053)) (node (lf 125906229436579) (lf 1117004865827602456) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 9150485882748046737466) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442819) (lf 134703328460868) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136398098442) (lf 1035926877187244043) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 8486529180390187106332) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9150503904843137646664) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726093) (lf 828747003226963980) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403111059) (lf 112159514951756) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9150666019036560490540) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 1080983764853325914) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 936831191771381782) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 85768349646872) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 9150639001836842729524) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899888278) (lf 1103512760656707606) (lf 14899888278) (lf 14899888278)) (node (lf 3293463) (lf 909828290805055524) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 116557292929048) (lf 7674755366246876266558) (lf 872488965)) (node (lf 15503515811) (lf 1035953265466703896) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 9150611983537613340730) (lf 125907840344261) (lf 125907840344261)) (node (lf 531485236082262086) (lf 828744803935240200) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 1062946280693858444) (lf 7527091331768779194412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129206375243971) (lf 1053952271081799752) (lf 129206375243971) (lf 129206375243971)) (node (lf 110620845065368920025317422) (lf 765688908372852748) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116560313417860) (lf 1035944471588290644) (lf 116560313417860) (lf 116560313417860)) (node (lf 6863008549520194945170) (lf 9150422829054728552500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192781) (lf 1080992560946430048) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754200461496) (lf 936849887898239002) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12819095703) (lf 900818886352863256) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 8412616117599299239990) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 1103475378200330276) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 7453250308979743342630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 1026906486007955484) (lf 73735) (lf 73735)) (node (lf 1351817) (lf 8412526031313100505116) (lf 1351817) (lf 1351817)) (node (lf 56630151028807) (lf 8633995066380284166208) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081637) (lf 6494019600652427411464) (lf 16712081637) (lf 16712081637))) (node (node (lf 1695903) (lf 1116994971498381370) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 8633941012189639344172) (lf 12819226795) (lf 12819226795)) (node (lf 43985633099788) (lf 981896875395989580) (lf 43985633099788) (lf 43985633099788)) (node (lf 16040911023) (lf 8781559983183671934988) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738740763) (lf 1117012563684425818) (lf 50031738740763) (lf 50031738740763)) (node (lf 531458844581576742) (lf 9150485879449511854132) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 941365585509941392) (lf 134702523547656) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018097) (lf 747685504979615776) (lf 17249018097) (lf 17249018097))) (node (node (lf 106113677910173) (lf 1116992771199516696) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362584112) (lf 9150539923744552026166) (lf 4362584112) (lf 4362584112)) (node (lf 1826911) (lf 1103492970520854566) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 7453376409769309945894) (lf 3309887) (lf 3309887)))) (node (node (node (lf 106507) (lf 1053936877918584843) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 7822320292945868685340) (lf 102816082665643) (lf 102816082665643)) (node (lf 40136939708425) (lf 1053947873035288640) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830449360938) (lf 7674755336560062316552) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 11879456909) (lf 954873081494143048) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 954857685445673004) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062962225558880396) (lf 1035944469373648980) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057660081) (lf 6494019608349008805910) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043492070650799079562) (lf 1117018061242564708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 8486484157588052852788) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728659) (lf 1103486371706159116) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 7674755349754201849888) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 1026926274868150296) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 9150620988537844842550) (lf 1597507) (lf 1597507)) (node (lf 53332622901280) (lf 134701986283568) (lf 53332622901280) (lf 53332622901280)) (node (lf 3178833) (lf 7674755355251759988778) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 101166881636400) (lf 155653)) (node (lf 1351717) (lf 954873077803057176) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8412580091001303466042) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 134703731900490) (lf 7181475939) (lf 7181475939))) (node (node (lf 1269899) (lf 819754097556504628) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 9150485866255372320796) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120437257) (lf 8855473088855513284672) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 5682272791614206427148) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 1026930672914726919) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 981879283209945132) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 8634103163766457532500) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 909828289865531414) (lf 974947) (lf 974947))) (node (node (lf 2147721242) (lf 1117019160754192486) (lf 2147721242) (lf 2147721242)) (node (lf 16711688377) (lf 1035926877187604532) (lf 16711688377) (lf 16711688377)) (node (lf 5906276434) (lf 134699570364428) (lf 5906276434) (lf 5906276434)) (node (lf 3326221) (lf 6272640672762163413028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 136348770959367) (lf 108863999901766) (lf 1204359)) (node (lf 15369412773) (lf 1053958868151468056) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 8855392020763685584954) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778798148) (lf 1103503968053215306) (lf 6778798148) (lf 6778798148))) (node (node (lf 112711552868493) (lf 1080962874132037643) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741830492172) (lf 9150620974244193681436) (lf 24741830492172) (lf 24741830492172)) (node (lf 50033081294923) (lf 8634031099575349706824) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 828752500785184780) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295474323) (lf 1053954470104891403) (lf 14295474323) (lf 14295474323)) (node (lf 3691405347) (lf 819754094670823476) (lf 3691405347) (lf 3691405347)) (node (lf 16040714439) (lf 8855473103149164445786) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 6272631660065350516762) (lf 2007253) (lf 2007253))) (node (node (lf 6375596059) (lf 900814488306286616) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 1103475377931894816) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 882795692824231972) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 126452897726488) (lf 999903577189843006) (lf 4630814725)) (node (lf 11879637157) (lf 1080992560946429976) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 7453205256490795139080) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 1035927976698888203) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8633895976193365557292) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 8855464086054305038408) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090831) (lf 882806691430170636) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256632915856606773254) (lf 1117009264881107028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434212) (lf 8412580087702768582708) (lf 434212) (lf 434212)) (node (lf 101553901283135817486237712) (lf 9150666049822886068324) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248936159) (lf 7453367395972985421850) (lf 17248936159) (lf 17248936159))) (node (node (lf 53330676293663) (lf 1026919677798285336) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 7822338321638029361206) (lf 12953575599) (lf 12953575599)) (node (lf 51683154018330) (lf 1103490771363348516) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 1116978478823964700) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 7379517370382741323804) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736546106338197510) (lf 8412670166292385923136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876169) (lf 891813890416492552) (lf 1876169) (lf 1876169))) (node (node (lf 2214731789) (lf 105559559241735) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8043681230626878980140) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 8855464088253328293964) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584202800) (lf 828750302432985110) (lf 7584202800) (lf 7584202800))) (node (node (lf 85232590957989897410068490) (lf 126450683084811) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 8633995059783214399540) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 1103496267042521096) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 936849888300892192) (lf 3195139) (lf 3195139))) (node (node (lf 864779649745649808) (lf 981886979388424216) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389089) (lf 8855419040162426601526) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070927) (lf 1103478677137915946) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 7010555475006696325162) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 909823887658270768) (lf 155659)) (node (lf 55528894275589) (lf 1035937872303685656) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161600707) (lf 7822320309438543102010) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 134706147819630) (lf 15504023779) (lf 15504023779))) (node (node (lf 24740957921293) (lf 954862082686615563) (lf 24740957921293) (lf 24740957921293)) (node (lf 6862972516324592599178) (lf 8855392004271011168284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 7822338331533634011208) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458690250) (lf 6493929530858903093260) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1026915279752134700) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7305793441184017317910) (lf 811059) (lf 811059))) (node (node (lf 10805813403) (lf 1117024658043895920) (lf 10805813403) (lf 10805813403)) (node (lf 32439015923739) (lf 8486529193584326639668) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295916741) (lf 1103473178237517846) (lf 14295916741) (lf 14295916741)) (node (lf 3260687) (lf 828755800930730020) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 98965106622488) (lf 1071967774337515594) (lf 1335435)) (node (lf 125906229436549) (lf 1026940568519524376) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 1026922976333529146) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 6272523563778688778248) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552966797) (lf 1116991672963498036) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 7379508371979579588652) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 8412697192288196706376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 6272640659568023879692) (lf 1957999) (lf 1957999))) (node (node (lf 14295670941) (lf 1117004866834595916) (lf 14295670941) (lf 14295670941)) (node (lf 12148170915) (lf 9150404814656219037748) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412365) (lf 9150666044325327929434) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829787) (lf 94564442800152) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211743) (lf 8412580088802280210486) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426865689) (lf 1103490771094913056) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 909817290588504100) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 131950455947288) (lf 936856480538820676) (lf 13221568645)) (node (lf 1515687) (lf 8043555121041219354652) (lf 1515687) (lf 1515687)) (node (lf 7822338331541218279556) (lf 8486403099391829803072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023753) (lf 6493992579054663139336) (lf 15504023753) (lf 15504023753))) (node (node (lf 1302667) (lf 900822189384204346) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 8043618180232095678508) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 9150639012831959007304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 7453340366678639755276) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143619768329) (lf 119856096346202) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098979476296319140) (lf 7822320306140008218676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178595533) (lf 1103458883646619656) (lf 132505178595533) (lf 132505178595533)) (node (lf 17181819102) (lf 8781559990880253329434) (lf 17181819102) (lf 17181819102))) (node (node (lf 35736342700049) (lf 1116991671687872536) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819325103) (lf 9150503894947532996662) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 1103503965503078436) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760533807327459983364) (lf 819749699509993516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 8412553052910864777244) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893165251) (lf 9150539929242110165056) (lf 13893165251) (lf 13893165251)) (node (lf 2040009) (lf 7453340364479616499720) (lf 2040009) (lf 2040009))) (node (node (lf 3288473609) (lf 1116998269764829248) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 8855337969871575646252) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 9150639015030982262860) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192107217) (lf 6493992586751244533782) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120407060603027) (lf 131950455947360) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552530070) (lf 8412670159695316156468) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6107586579) (lf 1103464381473275916) (lf 6107586579) (lf 6107586579)) (node (lf 3350935) (lf 855771896036704288) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1053944574500093976) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 1053942375477149750) (lf 106115288670369) (lf 106115288670369)) (node (lf 1827023) (lf 134701583630378) (lf 1827023) (lf 1827023)) (node (lf 3260743) (lf 936849888971980842) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 909831590682116158) (lf 548883)) (node (lf 12148056227) (lf 954875276826345496) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 8486403096093294919738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 134702925807678) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 98965375418420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 1026906483659112476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614601) (lf 8486421118188385828936) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071985919098699946) (lf 6125012663782550487052) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1269907) (lf 1117002666804314123) (lf 1269907) (lf 1269907)) (node (lf 16174686353) (lf 9150611975841031946284) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 1026940568519573594) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 7674755344256643710998) (lf 2007251) (lf 2007251))) (node (node (lf 87971467575436) (lf 837755296490422296) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276715) (lf 8634112153373526245428) (lf 105015911276715) (lf 105015911276715)) (node (lf 14161600663) (lf 1103496267982045206) (lf 14161600663) (lf 14161600663)) (node (lf 3211543) (lf 7010555471708161441828) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 102263909990424) (lf 7305793463174249873470) (lf 1597603)) (node (lf 10847144907794593103878) (lf 128649974775832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311491) (lf 1116994970223116346) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 5682272789415183171592) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980976582794) (lf 954863182198259723) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 8633886968994110799916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 120410416455883) (lf 9150566955237920948296) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897103) (lf 828755799320117260) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 116560313417874) (lf 116557561462868) (lf 116560313417874) (lf 116560313417874)) (node (lf 12282388627) (lf 8412553066105004310580) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 1117018059967332448) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121139288) (lf 7453277323980437848090) (lf 8121139288) (lf 8121139288))) (node (node (lf 10671579287) (lf 1080958476085461016) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893935505438) (lf 7822320307239519846454) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426767385) (lf 1103503965234642976) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227941) (lf 6494019617145101828134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 900805696441352220) (lf 1071971067906162768) (lf 1351813)) (node (lf 1450149) (lf 7379508363183486566428) (lf 1450149) (lf 1450149)) (node (lf 8412670172896167501956) (lf 8043699256020504772672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999689) (lf 828753600028393480) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433735) (lf 1035930175722176523) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 7822284272944942678060) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 8634031101774372962380) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 891789697939456012) (lf 16040943823) (lf 16040943823))) (node (node (lf 48380659310614) (lf 1053962168901124186) (lf 48380659310614) (lf 48380659310614)) (node (lf 34638307581975) (lf 8486403092794760036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579089) (lf 1103473177297993736) (lf 132505178579089) (lf 132505178579089)) (node (lf 2105593) (lf 828753601639006240) (lf 2105593) (lf 2105593))) (node (node (lf 87046200935750735069642768) (lf 100062001020952) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7084410014100092207262) (lf 8486457137089800208438) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122060489179290) (lf 1103486373450989606) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309873) (lf 7453340380972290916390) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490069641) (lf 94564442800139) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 8412580074508629049372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 8855419045659984740416) (lf 1646665) (lf 1646665)) (node (lf 60480320979018) (lf 7453376393276635529224) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 5436219409) (lf 954873077803057159) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 8855355984270085161004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 936861435992506508) (lf 8855419056655101018196) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363505) (lf 828753600967917590) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120409073901723) (lf 1053967664244621323) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 9150539922645040398388) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916691) (lf 1103475376589717516) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 7453376406470775062560) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 954868679756480536) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620231119008) (lf 8634103147273783115830) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332689952801) (lf 1103490772168654896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 7453367404769078444074) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 936856486981271620) (lf 1138821)) (node (lf 12148121765) (lf 981901273039798296) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021443) (lf 9150503897146556252218) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 1103496271203270726) (lf 15772442787) (lf 15772442787))) (node (node (lf 86321394720901) (lf 1053941277911760948) (lf 86321394720901) (lf 86321394720901)) (node (lf 24741897609229) (lf 8855464061865049227292) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 8043735289215570313288) (lf 13490495625) (lf 13490495625)) (node (lf 15906726061) (lf 7010456379322219577356) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 1026932874287022156) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 7379517383576880857140) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 1117012562409160794) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 6272613645666841002010) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454634) (lf 9150666023434607001652) (lf 104466155454634) (lf 104466155454634)) (node (lf 14094483606) (lf 1103473178505953306) (lf 14094483606) (lf 14094483606)) (node (lf 3162395) (lf 936849888569327652) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 116557561364504) (lf 909831584239665214) (lf 2483101701)) (node (lf 12282355879) (lf 1053967664244621336) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 9150620990736868098106) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911075) (lf 7453160220494521352200) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 100064618610742) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 7822239236948668891180) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 1080973869248675912) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143666798638) (lf 7010555458514021908492) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1237015) (lf 1035944469373550603) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 1117021358502264928) (lf 62127843418129) (lf 62127843418129)) (node (lf 2105589) (lf 101165405241370) (lf 2105589) (lf 2105589))) (node (node (lf 14966579351) (lf 918833285130780696) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405487) (lf 8486403093894271664182) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 1103478676735262756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 8781415882289246978086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 1035913683047514123) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 8486313007608072929308) (lf 12416589961) (lf 12416589961)) (node (lf 12027628456416746422278) (lf 8855355995265201438784) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175112393) (lf 7453250292487068925960) (lf 16175112393) (lf 16175112393))) (node (node (lf 1695919) (lf 900825487650652224) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 8855301941074556616748) (lf 16040452267) (lf 16040452267)) (node (lf 42336164282380) (lf 9150566957436944203852) (lf 42336164282380) (lf 42336164282380)) (node (lf 8855513644349823500462) (lf 936825694213242892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50031738707987) (lf 125353386082400) (lf 50031738707987) (lf 50031738707987)) (node (lf 531458844581576726) (lf 7822338320538517733428) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 8855378520966094717072) (lf 1103486371437723656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17249018049) (lf 7453250305681208459296) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677893777) (lf 864793387331960856) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362584096) (lf 981884780768084022) (lf 4362584096) (lf 4362584096)) (node (lf 53332690034767) (lf 1103496269055787046) (lf 53332690034767) (lf 53332690034767)) (node (lf 3350935) (lf 7674755353052736733222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 1080958476085461003) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 900805693824106524) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852103) (lf 1116998268757999680) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245323) (lf 909801897425715208) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940557) (lf 981894678989979720) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 8486457131592242069548) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062963875027648652) (lf 1053958868151566420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248952529) (lf 828755799991205910) (lf 17248952529) (lf 17248952529))) (node (node (lf 8043618172539944263818) (lf 1053968763756265483) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 8634058110177997701172) (lf 16711622839) (lf 16711622839)) (node (lf 14698569923) (lf 1103489670241091596) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 909815091565248544) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 1053947873035026456) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 8855491097756464660534) (lf 4765294659) (lf 4765294659)) (node (lf 53332622835744) (lf 1103512762401538096) (lf 53332622835744) (lf 53332622835744)) (node (lf 3211601) (lf 909820589123387434) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 7453340386469849055280) (lf 286725)) (node (lf 55528357404707) (lf 981894675969933336) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161584323) (lf 8633941019886220738618) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 134704134553680) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 900818890580885556) (lf 1400971) (lf 1400971)) (node (lf 129204361715875) (lf 9150503880653881835548) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933166948361) (lf 9150620994035402981440) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 5903633720499123699724) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 1026930675263766600) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 8486484153190006341676) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 8855464092651374805076) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 936849887629803542) (lf 974931) (lf 974931))) (node (node (lf 17594132414476) (lf 1080992560946429963) (lf 17594132414476) (lf 17594132414476)) (node (lf 1116998273120780468) (lf 1053941275965521972) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48384216547396) (lf 1103512759985618956) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 85771235328024) (lf 936859785516154954) (lf 1335431)) (node (lf 15369281669) (lf 1080980466318344216) (lf 15369281669) (lf 15369281669)) (node (lf 46734412128261) (lf 9150539925943575281722) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778798116) (lf 134704133767248) (lf 6778798116) (lf 6778798116))) (node (node (lf 95118293049477) (lf 1116991671687872519) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299260428) (lf 9150638988642703196188) (lf 26391299260428) (lf 26391299260428)) (node (lf 50032947060803) (lf 8855392028460266979400) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295670931) (lf 1053954472319729740) (lf 14295670931) (lf 14295670931)) (node (lf 3691405331) (lf 8412535051706494795828) (lf 3691405331) (lf 3691405331)) (node (lf 16040845519) (lf 9150621008329054142554) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 6493992588950267789338) (lf 2007221) (lf 2007221))) (node (node (lf 4228112407) (lf 918828887084204056) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332377) (lf 1103478676466827296) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 7453376408669798318116) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 126450682494987) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 12416508069) (lf 1117021358502264856) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311429) (lf 8043681241621995257920) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 7674566185375712411656) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8855256905078282829868) (lf 3154468903) (lf 3154468903)) (node (lf 8634004080183119200394) (lf 9150611991234194735176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 909828289194442764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 1117009263874179083) (lf 12282159251) (lf 12282159251)) (node (lf 12416622771) (lf 8633941016587685855284) (lf 12416622771) (lf 12416622771)) (node (lf 101553901350691461298487312) (lf 9150639029324633423974) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248936127) (lf 7674755346455666966554) (lf 17248936127) (lf 17248936127))) (node (node (lf 35736342732825) (lf 1035926877187244056) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 918834385984782390) (lf 12953575583) (lf 12953575583)) (node (lf 50033282596890) (lf 1103492970386636836) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 810742499986800684) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 13490512067) (lf 8486457142587358347328) (lf 13490512067) (lf 13490512067)) (node (lf 16712081609) (lf 909828288926007304) (lf 16712081609) (lf 16712081609))) (node (node (lf 3288473613) (lf 105562176749632) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 900814489917128748) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129789599792) (lf 7453205264187376533526) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 102815008792731) (lf 128651921014880) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841239) (lf 9150503893848021368884) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107603027) (lf 134699301928968) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 101165807894560) (lf 3227907) (lf 3227907))) (node (node (lf 105563922088080) (lf 102261024309272) (lf 105563922088080) (lf 105563922088080)) (node (lf 141300197744825) (lf 9150566945342316298294) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827035) (lf 134702523826218) (lf 1827035) (lf 1827035)) (node (lf 3162439) (lf 7453277332776530870314) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 8191264192615101841456) (lf 286731)) (node (lf 10773132750418740527108) (lf 1053952271081603096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235342531) (lf 8043681238323460374586) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 1103489673596534846) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217707533) (lf 981883683873701940) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 9150539909450900865052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 8043699260418551283784) (lf 13490512069) (lf 13490512069)) (node (lf 1071986469458690218) (lf 7453160222693544607756) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 1053952273296474184) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1053936877919010860) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 8855491114249139077204) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7453367393773962166294) (lf 679987) (lf 679987))) (node (node (lf 88521223397517) (lf 1117024657037197323) (lf 88521223397517) (lf 88521223397517)) (node (lf 34088820293674) (lf 8634103146174271488052) (lf 34088820293674) (lf 34088820293674)) (node (lf 134154714497220) (lf 1103478675795738646) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293455) (lf 7010528450110397169700) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 98965375057944) (lf 114361558040656) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1117012562409111576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342723) (lf 1035930175722487866) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676933) (lf 6493884492663606050824) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 837769595577647158) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 8043591158634331406380) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291179273090748661770) (lf 8486484168583169130568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 828753600296828940) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670917) (lf 1117004867103031372) (lf 14295670917) (lf 14295670917)) (node (lf 12148170899) (lf 7379535397975390371892) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1035953265466703968) (lf 62127843434573) (lf 62127843434573)) (node (lf 2039929) (lf 7453232287984164061210) (lf 2039929) (lf 2039929))) (node (node (lf 10805829783) (lf 1026915279751708696) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148527) (lf 8486367065097252634678) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769417) (lf 1103492970118201376) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 8191264186018032074788) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 136348502523928) (lf 1071964470836396100) (lf 1155205)) (node (lf 1368201) (lf 8486276978811053899804) (lf 1368201) (lf 1368201)) (node (lf 8412634141899923931268) (lf 8855337980866691924032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 828752500516749320) (lf 1892581) (lf 1892581))) (node (node (lf 1433739) (lf 918836583665713163) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 837764095133827116) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 9150666034429723279432) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 7453367388276404027404) (lf 16040943847) (lf 16040943847))) (node (node (lf 48930482233367) (lf 1026940571136852058) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 8043681235024925491252) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 1103464381204840456) (lf 132505178595529) (lf 132505178595529)) (node (lf 17181819070) (lf 828752502127362080) (lf 17181819070) (lf 17181819070))) (node (node (lf 53330676293657) (lf 900819985864507416) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 8043735279319965663286) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 1103512761596231716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 101166210547750) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 918828887084204043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 8633913981795782049820) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503777987) (lf 981890278326222912) (lf 15503777987) (lf 15503777987)) (node (lf 1117024664420122824) (lf 7305793433487435923464) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 5435957257) (lf 1116998268757737483) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 9150485875051465343020) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 9150666036628746534988) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107185) (lf 828752501456273430) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073885339) (lf 136348502524000) (lf 120409073885339) (lf 120409073885339)) (node (lf 828762948696850582) (lf 8486457135990288580660) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1745107) (lf 1103469879031496716) (lf 1745107) (lf 1745107)) (node (lf 3178761) (lf 8191210140623480274976) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 1080966172666970136) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 1080963973644025910) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 134702523875376) (lf 1826975) (lf 1826975)) (node (lf 3293511) (lf 101166478983210) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3162479) (lf 104465953390654) (lf 548899)) (node (lf 15369281699) (lf 112156629106712) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 8633977048683239768122) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1103490773510832196) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 1026919677798285323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1053928081825988636) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 8633995070778330677320) (lf 13490512009) (lf 13490512009)) (node (lf 16175177963) (lf 6272586616372495335436) (lf 16175177963) (lf 16175177963))) (node (node (lf 1466515) (lf 1117002668079775816) (lf 1466515) (lf 1466515)) (node (lf 132504104607889) (lf 9150620983040286703660) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448519) (lf 1035947767908532314) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 909809594007109654) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 900805692213133336) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 9150620987438333214772) (lf 105015911276699) (lf 105015911276699)) (node (lf 14966907031) (lf 134700241453078) (lf 14966907031) (lf 14966907031)) (node (lf 3227927) (lf 7453277329477995986980) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064088) (lf 7453367415764194721854) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 131948912312344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 8486529196882861523002) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 954863185889493046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 9150395803058917769260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129206509478091) (lf 1026930672914923592) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897071) (lf 7010528436916257636364) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 116560313335940) (lf 1026937272333533268) (lf 116560313335940) (lf 116560313335940)) (node (lf 12550824099) (lf 8633913994989921583156) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 1053968763756265568) (lf 53331750395977) (lf 53331750395977)) (node (lf 991320) (lf 7674638252865355120666) (lf 991320) (lf 991320))) (node (node (lf 12819095707) (lf 1116987273641295896) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 8043681236124437119030) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12691792317210304249880) (lf 1103512761327796256) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162407) (lf 828755801064947750) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 900805696709787676) (lf 1613957) (lf 1613957)) (node (lf 12416491657) (lf 7822230220953321111580) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 8412634137495366893632) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 7453232278088559411208) (lf 2040039) (lf 2040039))) (node (node (lf 1695879) (lf 1053944576715079738) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 8043645201829859950636) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 8855392030659290234956) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 7674755338759085572108) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 1117012563415990362) (lf 1269787) (lf 1269787)) (node (lf 65425170161687) (lf 8633977045384704884788) (lf 65425170161687) (lf 65425170161687)) (node (lf 132505178546321) (lf 1103475376321282056) (lf 132505178546321) (lf 132505178546321)) (node (lf 2105585) (lf 7453232291282698944544) (lf 2105585) (lf 2105585))) (node (node (lf 87046201075363972919820304) (lf 1026920777309929496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 8634031089679745056822) (lf 1581121) (lf 1581121)) (node (lf 120410617757850) (lf 1103489671985922086) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211583) (lf 7305793449980110340134) (lf 3211583) (lf 3211583)))) (node (node (node (lf 900799099506311300) (lf 94567328907308) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 9150449837458353291292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120453701) (lf 9150566950839874437184) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320978986) (lf 7674737322161552801800) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 9731940489) (lf 954873081225707592) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333661712) (lf 9150503889449974857772) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8707800064226900869260) (lf 9150566961834990714964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 7453232285785140805654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073868947) (lf 1080989262411497483) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 981883681256456244) (lf 12416639157) (lf 12416639157)) (node (lf 1794259) (lf 1103478675124649996) (lf 1794259) (lf 1794259)) (node (lf 3293449) (lf 7674737335355692335136) (lf 3293449) (lf 3293449))) (node (node (lf 15235063971) (lf 981890277923356696) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231053472) (lf 8855464076158700388406) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332287299617) (lf 1103492971191943216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244363) (lf 882798991359115306) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 107764488273988) (lf 1204357)) (node (lf 11611185285) (lf 116554675683352) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 954865382027067450) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 134703462678598) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112709673787525) (lf 1053941275965161483) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 954873078608461896) (lf 14027399305) (lf 14027399305)) (node (lf 16175177957) (lf 7453178237092054122508) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 1026932871938015243) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 7527091336166825705524) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 8486529214475047567450) (lf 14966972619) (lf 14966972619)) (node (lf 134155586912434) (lf 828750302701420570) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 6375612447) (lf 1116978477548142616) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454618) (lf 7379535399074901999670) (lf 104466155454618) (lf 104466155454618)) (node (lf 14899789974) (lf 1103492969715548186) (lf 14899789974) (lf 14899789974)) (node (lf 3195163) (lf 101166076330020) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 9060483096) (lf 8191264200311683235902) (lf 4630585349)) (node (lf 15503646887) (lf 1080989262411497496) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 9150639005135377612858) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007367) (lf 5903651732698609958920) (lf 15504007367) (lf 15504007367))) (node (node (lf 647215) (lf 100064887046198) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8043600165833586163756) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 1117002666804510792) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143398363182) (lf 7453277316283856453644) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84022336846697872777953286) (lf 1053958870366240852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557179428) (lf 7822284277342989189172) (lf 3557179428) (lf 3557179428)) (node (lf 62128917192777) (lf 1117024657037197408) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105581) (lf 7453340374375221149722) (lf 2105581) (lf 2105581))) (node (node (lf 14966841503) (lf 954862082686615576) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405471) (lf 8633977046484216512566) (lf 106115691405471) (lf 106115691405471)) (node (lf 50033349713947) (lf 134702523777060) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 1053928083772227612) (lf 319495) (lf 319495)) (node (lf 1515697) (lf 8633886960198017777692) (lf 1515697) (lf 1515697)) (node (lf 98531217785703672605851654) (lf 9150503900445091135552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974501) (lf 7453277314084833198088) (lf 1974501) (lf 1974501))) (node (node (lf 7600842271574581133446) (lf 918839882200645643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 43985633050636) (lf 1026932871938179148) (lf 43985633050636) (lf 43985633050636)) (node (lf 1974385) (lf 1071933684510818316) (lf 1974385) (lf 1974385))) (node (node (lf 85231410240267290920763402) (lf 125351037239307) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581478422) (lf 918833286473154612) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 1080978823360118928) (lf 1103489669972656136) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248952513) (lf 7453277327278972731424) (lf 17248952513) (lf 17248952513))) (node (node (lf 864779649745649808) (lf 900822184887795736) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738289045536) (lf 8412697182392592056374) (lf 35738289045536) (lf 35738289045536)) (node (lf 12913153249393756454942) (lf 134701315194918) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178821) (lf 909818390100131878) (lf 3178821) (lf 3178821)))) (node (node (node (lf 352267) (lf 1116987274648551468) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 8412616103305648078876) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453641) (lf 8486529200181396406336) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245291) (lf 8191264170624869285896) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715081) (lf 109957605818375) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 8634031084182186917932) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 1080980466318442580) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 7453250300183650320406) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043618172539877081226) (lf 1080990361923141643) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 8855419039062914973748) (lf 12953526453) (lf 12953526453)) (node (lf 14698569875) (lf 1103490769752735756) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 8191264183819008819232) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 1080969471201902616) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 53332220182560) (lf 134702926594110) (lf 53332220182560) (lf 53332220182560)) (node (lf 3244369) (lf 8191264189316566958122) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p39318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45be8b787a2a3d3068c03e805f059a0d547808e3d1dfe3a3c076838b03e200ec14d82790f8e1f143e5881d1042204c3b987890f9e1e0c035806f01820bcc17880950132071c23a84ff0dbe14cc2678ee71e2a041c2ae47db90261f6a8f3cfcb06aa3c128f2c55109e51e7640f879ca3c701ec073829f008202528f0c03308a5477e08a8036a3bb06bc06f51db88d616728a5d14b04f141c604390708937013424d51d980be08d28ebc0f50a0a03028eac78d0181474e0c0815ea307017c8c151d18212145c06f51cf8212473628c80de949f293c04c51cb83da08ca8e4c2ff01bd0c0618080dea38f097c1fa51c58dc215128e1c7e70edd47060c081dea37f1dbc03851bd858e43e28ddc7e90feb20843fa51b9810e0b4c06f44c981121322187c30f01bd46de08281e0899b022426651b5890a150a8d9c071236345040ec51af834601f408783550f1546b613c801302bd46868d084cca35700ec04c51a9a27e1f1a8d2c50100b610048d251a780b6469623f845ea3471fec2a251a18052037a8cfc55501bd1e463c880c0a33b1f1c40e87972331466e0608787103e1dbc037519980b605340a0507f8bea41fa1abd13f0ffd0d461ab83510e21465e1c68710a32b1e1c06050fda1fa08d23dfc7bf10261e6c0a2518b80b6462a884d1090f8d464e89f87d0a32305348c7c0eb231b016c038518b807a01aa8c4c14d01d60b04882518780b643d28c2c3d905e944b62fa8548a20b016c89688130f7e08cc0098007220944b602d87770f3644b23ecc8190fb1443e060910f03b1460e08781a100fe0e2c1aa815f027e460689287a0a227006406091130ec945fe40987caa2f3068c03e91788fc720743f1517d83e60ada8bdc11322a11fc63ee87f0a2f30ecc0af87db10261e92527ca4f018145de3c480c0a0ff03042a4907f0f0d45d68a081d2a2e744fc3bf413f821e04fa139c38b04e545c603f8272a2df20643e4516d900a1f743c2516b812a45a63e588130f05459e04180fb055a44ea3b5c76b100945962b391638b5a16123c7c78f0181458618f8340a15b14942d047c38f8642b4178513783e244dc87c515f86f20fca8aec24506d5456e12f83f6a2b316cc830515781f244828aac51b01bd454e07b87b6a1e3031c06690f0a2a301940dd83630295453e1f280ff03bd453618f833ea297030488987c4a293207c3e15147837e037a8a2c14d00d5450e40e87baa2831eb489fc81d0ee544f60a681d28f170174060878b0ed31da43cb8144a24f1f1489382f2a14f0124853477d90421df289dc051015d44e603f805f03e244bc89bc2750f7244d641087c4a247017c8974a4f8f0e207c3bd47ef81ce0a7c17947b78106011c057476d949e29741048a9a8ed703043b687908ec71edc3df87630ed61dbc3f79122a2671e2c0605123a24601ba3f5c81d0fd544c63df88130fdd44be0f88234a25b01ac002813ea257025417891298efa449e41087cea24b20743cb47d58ed61f52891c00908bd4486041819321e1447e40f8792a21b0174886511d80ba00f4075814d21eb01ac06090f50edd446e40c87a2a207440c3db5119834204fa88bc81f0f6d4456410879e8fcf207c3f3511390421e22888c7a903a9443e87a87a882fb02140be510d821e442e060878b22131da43cb8140a20f044c0a547998f3220643de5105827e01ac3c99103903e1dba87dc08721f542560449094a2031dac3df50ff8c0a19d287ec7bf01821dac3c750fb85b60a420bfc08502fd43e60f8823282ff046c0bf50f785e203043e690f5903e1e1a879c25507f143c602780aea1df089485850ed810a05fa875c7570d921d3a874c5af0e611cee39284390b1d07f6392873a83f707ec0fe871ea1cf14fc2fc50e5839217ea871c0a309f9438620b84fca1bf1ca439850dd82b2061286dc2e507b54366390875d06f61cea86bd097006d43562b385c2a1a7073c1ee50d183960f72867c46f082943363ae8721070a1cea865c5550e0543261cf83a1066e0a3a863d0c50e3d0c0e18b830301bd1bae3758742a18b00c4019861ea187080416e828ea1830b6c14641cd85de07341f050bf85b20a3a85ec6a5088613ca3b0c5670ada10ac00c87df103e1d822b1c69b097a13ca2acc5590196158a85dc01f00661132768ced1053e402285cc39f0746021c0f982db051d42de1e0839ea16b0d2408b8130a0fb102c83e50b38112147420584cca1631c9c1bf834ca15f044c09850ad903e1f32855c7590e8542a606580db03c1429e03180ff00ed429600480050002140c23e845d0282428e3f690a190321e6284fc473213b18fc38f509b86560d3284cc0d101ae00da84bc1f503ee1c7a84ac51f0999424e07f9091835e077a847c52701bd423638c859aa11703fc844c1af03c1203640f880c83d3044c09941e383d2031c0f150878e421cea842c5190ac1420e0828318a103150c3f3907f903e1fea83ec0890a3a131283dc51700d2123420184728937018c081849b00ed41e62bc857b0e3a1c541a6822d845a086c01b50778e561cd62d98734a0eb1c543a1507389521702838c2dd052141be0fc828ca0db12a433c506b8d521d0a834c4a90b8d419e090817aa0cb1cac39a50638ae615d401b50618e6a1c2419f505f85da1ba282ec323074e0e3a82dc1f905b2090a82cc2ed0541415e29c853f19c5) (ReplayFast.packedGroup 6 0x3dc4807818102c63d262ee81d502a640323c3c065035e052c08691fc80e31edc11a87871e663eec72e807d0346017c89080711eb9367e2fb848923651eee30d803680e3044c032814b00e21e360a98ffc80e306f47ff80db018e0f64076807103b217cc7fe407181da0b0c3d687af103a20643b9878d0fa601c403591d7230a11d401f8ffb0dbe3fd43cfc4ed0ab91e1e3db8235240601943cf805f03e21eec7208f210226052c79c81bd1e96031c089804f07b20674076807f0586020c7b88181225e20843e28275052e0a640598f2b069604dc6cf80c10f0e207c3d48f489b3f15bc6cf85051e8e13b42c7512f8f563d260e981531e913dc6063804f010604c487880b1069646fa3ddc1f100be01fc161806503460e2c13c87c70f8a207441087730f761e243eb8113029606f48e980ed018244bc31b91f507b23dfc8eb850f1ef63dd483d8f7d1ee247de01f848700dd47d60d191f6a3a7068c16191f51c891e7e03f82c300ca3cbc7ab81a307160f64089814b018e4814410879f0f8a09e43d1801323a548163eb83b4a407448411a520184b23caa8ffc3ef0e861a941bf822ea3fb03e48d6818103c1441e0329106a2d703e40f047b78f6e45aa8fdc065035e052a8b5c26320051ede11a916b0f6e422a8fcc2571f2146fe35482b4a117098c7f547b7858601fc0f8908b0f6e46fc74f8f21053647ce13a87c510421f3c8e551bf83e20b0c8df8ec71ec647c6073829b030647ba8f4d1e905363b1a8dfc1f1237e0a6c14c82571d5146fe161807f071609e43e288210f9e1f1c40e87b523963a8407391ef009246fa8f7c07f071609e43e588130f0646b40028094a3970b0c8e551bf83023a840898131067a0d2c7a88041041d1ede8df81f100fe017c16181a3071609e43e287cb1042204c3c487ab0f4a1edc8d68163021a098c16180651ec603c41ec81d7029603040de85dd20551ede07b81810f6e0a5c13191e98f8a20843e782c31ec6472e07883d905e1470613a87c50f96208440987cf0f060bc404a83d72381422e03281af029604340f882c3211606048d691bf84c63ce28d6c07f03460e2c8f8815ea2d73eec79791211eae0f64078838b058645ac7e5519d80fe1ebc3d5881910421f243cf91aca2d701fc12b8f8903de0a643e18278a24301940d791068f7f45ac13b4235846a1efc7f050f99f42095c80a4fe184c640523dfc7bf1e6a3f047f38f0100fa068c1c5810f00be0b340f8835523dd3f6e7c882571fd53c661618fbb1e5e3bdc758807f03460e2c02e810f01ce0a6c13b87c50f96208440987890f9e1e94060815f0302060c7ab80ff214e0bc41eb81df03663f848eb850f1fba12547ed47bf8586106478c8f331dfe068c1aa8feb021e017c3df805f04ae472c7c84f1985863c64770835503e201fc02f90f90f7620743e382750532442679582571e713c660f8807f05860e2c13c87c7103a1eec02f82c321f2098c8f3413f8346017c1aa813e8f2f0174884441984c63f2a11ac419046a3f548038f3f1fe239b4785879702a240f23cbc10f034203b40f8807d0582017c8ce87971e323da23cbc0f922420a5c3cb519d809e068407681f100fa0b0402f818103263da43c9918b00d601c48a28fa1007e11d407e80a3206e40ec23f9039080618cc2274793821e06843b7881f0f2646628a2c0ed00e211d489d82750f8a20843c487ab0f9e03040ea82f309fe14c436f8561207544ee076806b007e40dc0388083052e02cc276903b091240f278ccf19227209d431b87c70f8a207441087730f121f3c035807101820bcc01f845b23e53c660a680ed00be020c14b82991f42014405780fd2076050481e87930912207c8df479b806a00cc11790bd02711e5e8848274846b106411a8fc11f76395c7978ef700fe0e2c0d1810f0ed2479c3cd815f0f2e3d5c8ce807f058609e40f78f1184b23e223cbc18100b60b0c07c87a30f8e20743cb91e88f4701fc041827904ee07bc14b913b1f111e6e076805b071601fc16187a10f46207440c87730f9209e413b8007052e455c8a28f568ed3043c0d1805b07160b0c22cc1450f361f6c1dc42358832017c166845906aa3b847808e3d1dfe01f40d1838b03e209e43e387c5103a20843b987bb0f121f5c11a86370ed23c647888ee723eb0f641da4f11834603e40d98f11226f0f5c0c981de9e230b341da476981da03048eb850f1e2a3c4483d8f0f007e01bc2438f1688b30b3402f84591c823cd47998ee100fe07c40d3918921f23c843dd881d0f8e455c14b8274883310643b491371f823eec72b8f2f1dee3ac4161807f0716068c087829b04ee1f1c40e879723e947de16183b4a3eb016c8f4c14102a23f7a89bc35523d23b823b4c419226e106403e81a308b23f047dd8e571dee3ac4161838b00b6043c14d876904ed11660d1807d00be0b3422c8fe71e020e2c0f8810f23df09e43b4c7690f8d1166166805f00fa11641c581f104f21f1c40e87bb21f1116616681a323de3bfa20ccfd5200e3cfc7f88e6d1e163b3402f82c100fa07c407681a1021e00ec14d827522721f1c3e287cb0c6e207441088130ece1dcc3c487cf0f06006403780c105e6026420c845923e714cc81b903920f640ea89bcf2f1e6a3a7c799805f059a01ec14d9136a3e345bc13c51ef9cba03b488291ed82a23ff28f5c69d056d)) (q (ReplayFast.packedGroup 6 0xd3c7b88e5d1fd600ec07381a300fa0b0402f8fd50f7244043be87770f1e01bc27f8475201e3e443d18097099e14ac7fd908b820e156a807c03b01ce44043bb806f222e1f343dc87670efa0b040f6829f0422206c17984211fc314e426c4fd585820d3c7ea4fdb8ace3f0620f85828f4706043d14f719fb6039c160804103da0a7c11987b9222e1df43e6809505e206041eb90928f7b3fc41b88eff069e0b040d1810f1ee208cc0a2c7bd214205123d1c113201d1e2613b81f105820ecc038834f0f123a7c14d82750f8e450c81c478983e20b043d1827904ea0e2c14d8ecc876709dc038834f07663f021dbc14d206d0ece13b807107663ccc7f881a30f123d741a78ff105823fac1db8fd584663dc60f68f3f84b23e421dbc3d90f7a1f641db47898f1206bc3e2c19322d51e261b8819322d63dc419a8372876709dc16083b300be01c41a7807f03e23f547f08e6d1e7e3da4076881f033240e478587b90f7a440489a87af0eee1e3c13a82991f42013c3e281810f1203b4895918d03aa03f4298903a8faf09e489a87d69fc307c4160834f20721ee43de91350fb209e41c58f2107b206741db47c5822601443e2813106960daa7eac34f03e20b0481c87b9226a09d414b9156876709dc038834f07663f068038f351fce3e26164838b03e23c6613c87a38f8e450c11943b38766422a3cdc297099e02ca3b4d13108bd0ece13b82c100e20d3c0f890390f7244d413c827505323f841c5910884ef01c41a78f2f1faa3eec7e0838b0592068c1d98eb10536039c13b87c70f9244d48bf913f224a1f643e78783207e0f5c1ec8f571f961da472b803b103602540c0879b1dee06bc0ef81071fba0bcc29c806e8f37043c0a247699d62039c7dd829b1e5e3c6412b90931f1206040f7911887673cbc7ea81a31f760b241c58fc100e20d3c04184191cae1da477b8065225a3d5c1ec83b30fae44d4027811304f209dc0f5801303de0a5c01b91791f1206043d180b701fa1e6c1a58fcaa25b3cbc3b48ef7035e068c1c5819301f20b240ef87a307ae1f243ec83b2a257016c89d44598356116288ec1a52219367e02d8d9e8ee70afc3b95119859247ba3cdc0230f3543f603d912a949f01ec52750c380be43f23b0c56b0ec1427e034909e8ec701843b150c18336447285fc2c9235909ce03f8272a16b03bc8da509b8a0a44b2837c2c32309419e16691aea0b701a48e848218336466240fc19b2311207628191a6903701ec8d54819858e44e2037c05b00dd01ae02d806a80db016c036415f80fa057a119c05f0465026603d809884eb01fc13a416180fa05820b2c07d02c91186030846088bf018422f409580f60252257c081095d1176030845c88cb0184232446380c2118a0b1c07d02c508de02f8236828b01740a2414180ba05020a1c05d028512b604084ac89630204258409780f6025a04dc07b0135205e29d84d884f301fc13c44b3810212ca13bc07f04ed006640e8018900f207440347b5903a1ed240ac81f2329204e40f88168fe7207c3f947dd8fba2052405c7dd101520163ee88048fcb1f743f248119026206a404c81910211f8640c88088f5f20643d7476590421d923d9c8210fc11d9e41087b280331d9c00c47658eca00627fac0eb00b63fd281fc38b03460b241d9503980be46f281bc10f00ba4462807c34b00aa04c27ffc1b1229d3ff604390c29e93021c85f47cb810e43023e2c05521691f0e0839084898b022426240b7810602da059c0830165131e04484c689970224265424380ce090a14ac08705290a36043828c851f021c1474291810e0a423dfc08720dd0a4e043829288e701a4239414b80ca052a03bc06300ed02c604180b0815f020c05740b5810602d231ac7230c69163e392858e869b1c9c1a647b7810a419a0bdc08502f505e60428178846b1c9c84d40c180ce416a038c23500e23f548038f3f1fe20b0403e81f122423da407880c11d9a0a6c0c182750f96204c3c180950076010487c8e6c8183401c8908f691e7e06647f8807d1fc2030473647738f8609d2060c113009e03c40f882c100be01940a580c7037a40fc060829721e206043b9878982a640f23b9c0f1228a1dcc40e87ad03aa17cc81e40c183e20b0402f827522721f1c3e28637103a20843b987890182475c287903b207241ec81b91f720791eae39687108f0f1a943a14071846a01943db80710f0e3cd472f8fc11fce3afc03e81a300b60b341c581f101c609e43e287cb1042204c3c487ab0f4a030408991fb1ebe060c0b1814b037a3d24807478d82a607523c3c2c322421e1c7978e9f1e663c8403d829b03e247ca3c3c1a30f0e017c3df8e5d1d723d74076803b07b2060c3c68ff5a2ea01aa3dfc05f034601f41618065071607c4089827902961f1c3e287cb018e036c40e882110261dcc3c487cf0f063fd407680c123d23ff48d6800500d61efc7ff4ffd81da017c03e81811ffa3ffc01d829b030601bc8d582f308ea133c29586df0aba3dea7ffcea102a63b627fec05f231601ac01c803b02620d2c7544ff5858639148f88e308f7f0a6c8f7478780fa0b0c7dd8e571eae3ac41c580ed030600ec14d87be80e31edc11a80711e6a397c7e08fe700fa068c1c5805b059a07c413c87c50f96208440987890f561e9480187871ebe03ac060811301d601f4032814b037a) (q (ReplayFast.packedGroup 6 0x13b47a2803f00d61dbc8a4839104f13ac629980fd230245140388eb122f63c540a9814d1e2d3c568bd804f033203f47ef8f0f052e02cc27691d31fbe03c489c82591f453c3e07880fd03e2017c15f807f04ea449c3e391350dbe44fc892917700d6463427f8005007e11d42ae84ed10423c3a1f3c3e70e8514ce78a80f904c601c48f991e91e2a03e48f9914500e214cc7585139807e44e28fbcd9f09120f5c8c691f5a3de1dba299c19901c214ca8f9c7731e413c56131807123023c548f4ce4122f63b840a68fdf24013eb619183909e2b46048a280711d620664078853383e2017c8bd8fad029a3c5429991d384b23bc2299c2bf00fe0a6401e8275224e1f1c89a913f22ee14cc0374fad84b23f7c0788fab1de21e4c8c684891f59468e15f807f04ea449c3e39135227e45dc299918ca32b002422e518180e21dcc8ca8f20a28b10647975111902a44427fdc815234527f60238077033207c402f849f008e01dc23a806303823fec14b8299015e06044fe9145230127f605780b30106474c279873f07f227f28e9c42f087210ec8de813723a300c411751bd8246085401b51459f56140c24b8fa69ff703c415f807f04ea44d48bb90270a06125c8104eb18ee610640388eb10192031c07b80fd1cf603c40cc81f100be0afc03f8f110f1e2054880917f0faa1ea4119827504f20d3c14b8299071239441ea834b07ae451417a81810dc2075c74085f51ff546263a48742a26307c415f87969d6301c43b9917b04c638f4758814f1cf93ac603884190ee645ec1318e3d021e358c027808301e206640f8805f057e01fc76c91311d6239ec8c48181225a09d414b829901663944277834b23794626038841904c63b646b1804f23a144c66b1804f01e20afc03f878f102a45fc3d48275052e0a640578e5103020d2c0e9913107ae27f43a14eb189fe141428185071cfe39d474081bf00d23ac28c0c0f1057e01fc3c7881522fe1ea43fd827503a60a5c14c82ed01663eac2678544a2d717740a0918102c144b60cc87c70f9244d4892911b0f5e45dc0b081d50bba39fc3a58e810a22050473a85971c793fee3a58e7e9db30d3c1b187991c791dce20c81f100fe01c41d2877301da45ac8c4916b0ee6106403891d30192041c07681f1057e3b647fd90271d8e0a6c01d8275224e1f1c8bf913f0f0601bc29c881a9ff703b40f8807f074a45ec7fd91e89db303b40f882bf1db244b28f8c06b00763b1a76cc1b101da0afc1f291ef0ede01ac8c6803b1dae122476c51ef83e2445c8a4823304f20d3c1c483d4a3a745ac3b9841923a601c2896cec7053600ec89651d3836207c48e091d31d8e45ec8f4ce8f02a23b628e9c1f1036247047ef8ea904b23b1a8e0c0ed057e01fc14d803b238145ae8b58f6322d601c43b991d322f63b9c0a88f7ca3a302bc05891d1237d474e8b5877323a63d8a8ebc2772319474e7ef82591ea145be0af916f04f147461a59145056246f68988742a2d71dcc076841903e201fc8b58070a36b425c11751b380de440c81c51afa27e01ba8d6c5252353100c239517581f207927c8c0ed09123e427efc0ed057e0a648974f198e4e1c841c34773883201c43b98f1901ce38c41318ec69e3307c403f83a522ea3fec71847739fbe01c43b98f191cce03e48cac1b1235144de1ea82e30e993c6607c804700ee03d48ca477380e20e943b98f191ca209647334f1987ba3c623b9c0710832096c0d882630ee60a647cd477381f207c403f91370ee546ae1fe845ea3530f940f351a7832607828ccc74720594656131849f204d46267508ffb85363fea8c2c1bb220d45e60d0810f028145d61d2917504ae3b1c14d81f100fe3fea8bac3a503e20f7403f8f190ee60a6c754516b836203e48ab8193052e1dcc1eb81de9fbf3f7c7225127857e449c13a4fdf84c63d8a7eec403091e11427abc7fb0a853c4628285071cfe1d2c7404ef78d361d0a3ccd0390f3240da758c2e301bd395e1d283dc8f3f0e241eb83d488333c447ab80f100e2106472b879f1d620a6c0c1803b012a1dfc7e5913f00d605348bd8ef68f3f3f2c8bd879f1ded3f66201844e8f3f053402780f10f3e0a5c3c9806b231a00fc7ec8fdf1fba03f427680b29fbf12247ef514f880611428a2c04f027604c405780b7006203f485e822e8f3f053402d80f103320afc03f9145000e00fc13a8fd90f8e44d489f87cf22ee463417984ff08ea14cc36f8fdd01fa1e7a8a2c0f12277053489cc10f00d61dbc88f8820a2630f9c3aa8386a25f07bc01e912d84ea46a4035512b8bba170288cc04103de442604a916904e91e5e3cb8274a00f44940a04f1980fe0a640f787729e2301c478c8fcb074a3ac48038f10a01f46a4037500781ce0a6c0e0807f03de3fee1ee87729fcf1024203871e948b014415884f1016527f602882b1148a02cc34d89b305da27f27eac1a51029291602882b101661a8434d8a449f231b8428385449ee31d548434f1980e21e260d887c48a5706c40f343b380d609de3b7911f028101c6038827707663cd47f3900703e20b241c5834f1e310ece1d9827700e214ac3c48ff11fd63ae47ae83d91e66060c3de8f91069e3dc472e881f1dfe044c02a834b032a04c27b8ceb91eba0f64799818323f21ef616087a381ce010414f90fc8a5701c413b87891e660ecc75c87bd1fe2) (ReplayFast.packedGroup 6 0xa5c3cb416382c606040d881e486c706ec16a83e306c60f5224ac697076b1b0c348425d83320684773416383620fa416a82c703e20684087916f07120f541a7879882233d1416381f100fe017c0388111020203ec08281091c8239b47228e31226239ec1c58183233a45bc13c8f5d03aa001489a877b22ee14b404b411180e2044409fce4104ba3ce2088cf45058e07c403f805f00e20ed424a9131027e1f647368e45071642fc8ce8279022207543e49135223645dc89581628fb30b1c72e825304ba3e6a09fc2c703e206040c18e451ed201241c582790f8e44943da813f1dce044c12981311ea20cf4020829d041d125616381f10fb21254736838b230609e471e87c71db6448224ac2c71cba43e416381f1071642fc13c810d0f8e450c24a881f23f51f6616381f1030239d4736838b04f21f1c3e491250fb204fc81690911c7939d689c82c703e20e2c13c87c70f92450c3ec8495205a424a24ac25d23ce40e21dacf45058e07c403f805f00e20ed424a9131221239b47188e450716460c041919d04f238f40ea87c9226a019488d917702c613fc2ee8e7f037a165c06f8e7505ae1444740510984c201c224ac3b51e8a0b1c0f88071092a39b4718838b230609e471e87c9035e1f640c9902d03bd12561da8f45058e07c424a8ecd071642fc8c18279021a3a3c3e391fb1db7450c40f4495892a064c76d4495832644221dac0711e8a0b1c0f88495226209847368e45071609e43e483a10fb20ed40e589e6a273097480a5119860a454a24ac49503023d1416381f100fe017c76d8e6d1c620e2c0d1808304f21f1c89a912522ee04fc27f8e3d220301948ee4edb9e8a0b1c0f8807f00be01c40318edb1d9a0e2c0d182790f8e44d48929177027e13fc74781af01be0e8441a4edb858e07c48a9829704ea1f1c89283052126097480a813f1e093b5e0d181a11e1512560c08f4500e20b5c88484951cda38c41c59127055e0e8434889ec892b44c416b82c703e201fc02f8ed722323b3476d838b009209e489a91770a223b4c24a80769daf0b5c16381f100be44648808ed6a233060488c5131834606647b451278302013c057510980e2036488481e4a2330be48a9510985f60fb476391531ccd440603f8ecd1db60e2c0d1850722951bee38086fb0e85423e3018628a07f038c01d806aa05b0f5c1f6903f069e44848f350218eb21d3a801c1bf07a93ffe7ae876f00d6001400390be9ebb0e2c164879d22923d7400982789fbf0fa416a80fb00a20ab405983191f2f1a847afc7570e853d761c581a302bd3d167e58f3f84be01c279ac33107453cce1df80de9e5f0b540df91ce9e1f1a843a14f01837e14ba770c1330276045c1a64ebf8ade1cea73ec5f70a85397e1fe845c84af1b1406f407184ae01c4801481f869e40e2038c25700e23faa3c9cfe708a11dce01d81831fe91ad61b3871e8a5f0b8c84744198c1e1a4a1a9c6970d2501c612b8f39083207c41608071053609d48bf878301ce01fc02f82570ee606640c18f0f0f1e207c04d80431cce406c24d90270a5e449a038c25700e23ce2158d18d06ae150a038c2571d8e1dcc20c825700e20d4c73382b10767054c81442b183320ecc07882c11e0a06ec15880c90f250ac60dd8fdf1f36381402780f103e201fc160805f1cbe409c15880af01660604276901b007e3fd403583d70ede20548f784ff05c640b475885110ac2124c81042b19c0a07c403f82c100be0a5c1588275224e206489a91770d6a466272fc04f01e2468c14b80af030240a44fec4890bee46348a081d48767066407882c107660324063879381fa409c8fb9028876740a4087804f033203c4898829701661e4c035918d007e122480d84ed204d0d4e0418773033203c420c82c104ae01c407b804706a601dc1d9806300fe017c78281bb0226052c1a7903922021e3c27f80df05c640b42838511204e125481043b3829e40a21a9c7730832095c07b89fc84af01c41a982570765397614e911887673cd475f82631cbe038c01d917b1e0206841d981512019207e01d80e32211095e1a9807108320b0412b80f1103e3ccc74f81f1053609d43e3913f22f63b841318e4100760534035481f9cba39f475c881f029a3cba40fc03b030606640788ff500d61dbc3ce917b1dfe043c40f905d02bd39f616081f11cfa00ec7874e7da2f63a3c0a68fdf04b23aa272ece7d04c63972790c4d7012d39f67908f3f029e098c73e4f219e423cfe131917b1c793c860f882c100be098c087807d01e238c414d8183225a09d2787c0f103060a6c884425788320b041a980711e1e3ccc74f8f2103e20a6c07381b104ea1f1c8bf913f0f06095c720803b00de206c89385392382041c7a3425784ae3ffc795818122313c3e1a980710ee63ae41318e5d1e1e47b47974f0f84c639740738f0f1e5f45ec77f4f0f807601ac3c4c76f223e45e220ccf2f08323eea1a9c07104c60d4c79a8e5f0f123d7c79f8f0e8767043c1d94f3f829a3cfa787c0eb03323c3c79fd17b1e013c562fb81d49e1f043c1d9803d04b23e5a758c6fd0df21d0a1a9c26300e20d4c7998e5d01da45ec77f81a1021e1e247ae8f3f029a09de13b918a8a670c7c1c742b185621d0a1a9c53301fa45140f882bf04c601c41d2918101e23ac4720804f22f63b840a6881f03360d4c78782970166)))) (q (q (ReplayFast.packedGroup 6 0x3d46040807f0cf10c3e17e830e9e9b1b3406f489b913625927a5c2ed05453d1e112834c85c70b8c3a84f4585061a3a4b9c39311a924f63918742913725cc49e89511e8a23ac44d88d50e861c54778885d02de179c2e94f4592e63d1446a889b8e8601f403f87271dce226a7a2c93d12a20f0479fc5e70ea124f64b9807d01023b6449e8f398e4a1d0a797c28307393b9e18f839292e725cc773897e9e5707cc14749739e2e248c34d86a512fa3c444b94f17810201ec7824f11810201fc76d4f0b860a0fca782c53b09b53bc603e807b030f072c0c34ee7810201fc34f869712e625f476dc6050cf53b662b385c69daf020428688149da7020c07c80de9d9f014c0584ecd8efa1fa2760c0ef01c603b47604ea988be3a868e1806e9d3f06cc08391cc9d1f447c3bd4e818c2a1a3273fd1c300d939ee02380b08bcb179473ac5770ba1399e0da811b02f1397635484fa9ca3172c3db4e41823e0cac0bc4e25836a052a3ebc3d9033a3fd23ddc115035a06340bc479981d2010c26b809888331a6420c40b982f205f409085d080e301c405c8798876706bc720438d815a0652156c03d00dd02e61c6807101720ecc15644598c3a1eea1d9c25f07663d8a1c6c071071a01c40828f450fae14ac03880b91e8a0ab43eb825f1c4a06bc0d99015058e017c1c591e7205611647824e25820a07c40ef81811c4a3c14890834f1f124052712c10f02a238923ebc2c703e20fa43eb4e458c3e1c7a3ebc3ed0fae4052720c3e903cd116608784589c7b03640f34e25a17e40f23ebc38b0fae40b2206c40f081a1c7a05cc07101721e6612f8fea8223440c8ec40b982220ab407180710172097c76340b982220ab4075807101721e641f481b11b27064c8ba40b982220ab40758f45017201c43cc81f122ae064c14b82750f8e450c81c834f2242364c8f390149b270fb40f1479984be3d8a3cbcfe7089914be28b847287c715bc2c742ad80e2098412f8e6684ef1b2c3a6425d8ace1702088c1111e7e3faa128c1ed2316440c119413f86520d32088cf4500e2044409f825d04a23a7c01d82c703e201ac3b791491c79094612e8f3901f60b5416383e304a23cac8c582770ede065c8f7427785aa0b1c03f805f225e462c14b876f063220548f78797037e3d2a12ec277034a0664163852f055a09747508f7f007601ac3b7911722461d2c7c086390b2e3dd2156c52f04be09dc0cb82d5058e0fa4156452f84be09dc0d081a5032e0b5416380830f3214bc1f491ef0ede46346c980651c4a3cbc7228e409c4b3ebc7128fde9b273e6c6c98fde9c8b03ec04182d508fe122478b8e6d04aa3ebc2918fa69c833eac7108fde8a5f03ec04181a5033202f40cb82d5058e09747bf80651cda14bc79785231f023dec7ba863908fe1d8c89147998332065c16a82c723161dbc8f783e91ec50d8e247847284ef39041b182768ee7141440a427784ee0e941728ec71ec60f6c3b943639c8209dc16a82c707d206c4156d1ef0ede47c213bc1f1058e0ab413c838905aa0f8c1b1879904a207c416382ad04ea397403f805f1c8a1dbc3ba881523de1ebc0df8f5104ee3bc47288fae9cbb00f414e8e8f22763a82722d18b00d600ec754479986c60f8c16a82c7036247bc1ea82510ede0d3c8c587991de1390672082c700be01fc722876f102a07c48a48275052e09e41c487750f5e445c81c834f04be3d8c16a808301f613fc736804f015e06040e983d706320f540df87571cb939b603281bb01bd397602790f10166060435087431b5e364c7128e5183aa043c8b54e45a316097c12a8f9a9c830b5416383e9036247d48c5825f1f36064c8b3413f827e0e340384e3d84ea0a7479582511e710e3612f8f38827f04447a28071027e03ec082838d1d9a3da40c182c71cba3e8412890149c6300ec24284d7103f01b4296d173012d0e3689882c703e20e2c156827884ef3aa40c18f5082c706f40a5413f82223d14038816304ee068c898813f1d9a00ec035876f222e40e41a79120827f068c89882c7027e455a13bc0711e8a04440b182c703e201fc02f8277055a09e41c58ecd007601ac3b787710eea445c40a877d0f5e40e427f834f22423da40c1809703aa133c296903b0dfe157a156c2c700fe017c3e39135227e450c8bb806b231a448c27f803f007611d422d86371d9e46a4769427780e23d14088816304ee405413b813d071a0ab23ecc69b0d250e3616381f123161dbc88b91492072448c13c872d071a0d7213bc2c703e201fc02f838b1ffe09e40c087c7226a459c89f914322ee462c035918d224613fc01f847508b618dc7d191a91f4d058e16381f104ee3c2c1c58fff04f206043e3913f231601ac778803b02c509de1638ed7220a0d5480a810f04ee0ab61288fa082c7459c747413f852e0ab48978fa082233d14038811102c604fa3e4c6d50e991e5e28985051e9a1bdc7a3416382c6031c08080fb020a04247188e451cf6060c3cb819905aa0b1c0f8807f00be043c8b783890f920f541a7903721423c448ea47c987c6399a0b1c26102c61e5e71e917b1ccd058e73382c70f2e38c40b18e45030639741288e5082c70f8c0b1479787c6043c0d082d5058e07c403f805f02c639143cb916f071244b413a829706323b641ea81bf1cfe447428985051d021bdc73d4797821e068416381f1224e) (q (ReplayFast.packedGroup 6 0x1cac04480870a160e440ac863b0ade166c3a586950c02218644d858e8c773fc42b787590c75142e7f8922f048e21a449a83af011a1cac1d2850b02b2238c2b7863b8b3a1d3c22b86ad0d9e254c301863a8a170e947f8922f048e21a449a83af011a0c8c0678083005a02141c9850b11c615bc2ce874f1dae1b3c7428953053a40ea285d22f048e21a449a83af011a0ec61d2886906460e4c91780cf010600b404287590e9e1d4436785db0486170c742870b053a189a1d7c08d06461cac0c083af1fe20ec443083911e7a16bc43643b1864609b430291f1072619dc1d281590d5a238c3a743af8112021449f826d0c0a0e4c38881590aca175c498408d8e5602240418079010e021483b87310b5e023443684191272242c7f8856f129e1cec0ac892101263a6a046c32304da47c47988efd1d6a3fac1d883af011a060c88685010a1617f2436c18101060214904890f1fe215bc430873b124e3a6a434c86d10d220aa442c1e103923c7a434d07710ed091e1c28fbb048e2344442886d06fe4834434491b8e4a10e43a1875f0ac122161828083010e0acc102837f0e661cac8a6888491a30e1441a8fba915f020c043830d244d228618e8340848f0e147dd8247106b22bc41a907711a1091e1c28fbb245e0dfc918921306fe48141f683e51142020c0438247123609344a6829f1d160d54756494d9df60d547da491b8106021c7f2829f1d6d091e1bf920507da0f944508087048e09347c24247848e453483b882e848f02240438297003a00b411784190e46091c90283e5005647fc48d81371fe22532450c2970112020c00e8087005a09b44b5838b1d3222844aa496b84da0a5c044801d010e00b44b58e93114308bc20c914d1141249e0498926894f08248a644a5894a129c8894e859d0a3a541aa8e9c9d330a7414c8ebc92d7020c042829d05323a624aacea705363e52430c95510c125360448087117e253477f896a926b16944b2483d907a22dc83b89349f1f12a433a4f859f1e3bac1aa8f849fe3022404292329f773eec46d4eff84da12a477f8ff09f77232c19192349dff3bfc1aa8fbaa46b0dfc1a088ac9e4f181413684a90cf53c962b385a70b093a4e0418087010a3a4c792829b1e4d48ce2b885d6a46300ac00e837f026148be066802b029548b63ac8750a457176c2e152298c7a1c7a913c6a3056d3c761368f1ca44b170c911c7070e654886306871ea43f1cac399521d864647c24aac15912a90ed604480870769486e3028626a433087415c4f3d874a3cf290bc323242d21662d28859242f05641c852158ac213e2909d1611109238e1d388e2a423022404291f491c71d64471520f807601b48b9881aa41b0c8c1a0520b926216944a65209927e16944b550178e4e1d0a7f7c8b70b4a22fa79ec087010a3cf47f7838b202d481e1d383dca40b020c0428194a4071694832520185ca1b9a8fec5a523f7159c2c251f98d861c0a8fbc75d210d47d62bb85e70bb147ce06680c303c947c6136838ea3df1cf48f6c1ff04021c7a8f4c71f04020e8a259c509080211948dd84b286c7100c1b151e78a1a100431c8464a3bb3d7426651d38102142c40a51cf83da083a0a1c151028547360db839902f1470608281b101bd468e082919d8366037a8ccd01f090a40ba8c5c1f30519460e0d882d507d20f528b8c06522e146063028628923b44e406f8085074523ce8c088f3084624728c0c425083e241a8bac2ed07b539fe73f845c90171a5434d84c48b7316e44058778a2e301a42cf435f8a4a1d321acc3590e120d7a8b7c29922e145ae01d84d3012d452e14d914a9f7b0b147de516780aa04da8a5c09522d245c276bc64704850b2e08281e684f30b541ea400b8a1a19cc16580e909a6025c3bd91490fe612bc258800b002e3b5c0ad8278a28b159c839513ba2e6025289cc08705b6037a898d0b320fa44be34d868ea25b047c1cb85e721d913be27780b30d46157a895c11f21d9442e3b28770a00f017488547a18342401c3d0815ea24f016401b511d8c2e1c7a884c0a5056d441631a86a50d4e02da881c2bf03de0a6413a50f98dc20bd27fac51d1fe942fe0db839905b60f52849c3990f95424615780fb016540f61dd8331073940ee3018626a07308741a650378e6630f2816c75d0e8504ee08a8178826b04ec00f8134a05715c42c750158d2e1d0a7ffc0fd0abd3fd620584729fbf1a9c3a144558eb61d0a225c44b004611527d7c2ed0a7e1ba27d5c0fd01653e9e02984e7080a11327d1c31d067d3e8638d86349f130cac1d14f8180f601fc7a54f7f8b4a1cc27bdc4430c693dd614183a29ed3183c3464f51897a1742778c4170b1d260e03e80811db125fe3af831307f125f6391878692e71d7c3a149658b0a2546383873091ab073c2ff48c58e0a189244dc4170c4921763098611006d211e423885d0bce254242ec8470bb601f404085c4908f226c3aa898312ca21742d9884690bb21744a8897f11361d544c1873d20ca23144b9871f1de223541e58753073a1ab43438f5112f93bc603e807f07261c24398497380fa01fc18d833112e525fe03e80810aca171a491c5a50b09217642e897d0aee226c3ab897f12ca020403d85d1097a3c1449148eb8ae2174242ec89b12ca1d64475807d010201fc778867b10ba1c341c988d51ec705bc7aec5770ba5) (ReplayFast.packedGroup 6 0x251237ec47b2039150637e87428a6301a403192310a62399424490248a6324b42428489246214c429b85410a7e11d49208f1308b6034c062806900ce0194014801b03c2079c0c683ef07ca24a492287250e8648e42278f0d1fae40d48338f4292531c8c3a186a50d3e24a2923c62f0e8548e63509238a48b01a4014801b08a24122921c4bd0d194906496848908b61cdc427523fa41220ea496c45b125a48f62d785b1109d24b69188537247a116c91f8737125948fe03180691ac23e5a91ec45b0a7e48e291dc6a9015a13f2918c53f246211f422d92398e6e2632918c7572461479e20091e7237612b2918c47708fe11f403192311ce548de20084aca46300a400d84752462197c228523188ea48c479c5235841218aa918c02900361a84317844e9d53464c7324007802e001c7545213863a249a906c42d0f661dc2905c30d07f147fe0e085faa32711fc24290189df31dbc3f3845c9d9b3b3404b484d8d4e42aa22dcef908b6464c7b8838501a603140f3866d00d2018c014801b0cd2198c4268f131cf211dc73991e1a4121142789c06900ca11fc789814d1ef1213641f853f1099464e3368025003620dc8f08383221b482409b4ef98cda3be2860d19305e5208e03480651e3641441aa863920821d2c82a445ba19a3dc406b80d3018a01a4033806500c6079c336825f04b2195c33485611df23a0c78d8fe320a23ec47c19011029a44341608823108a116c8604ef99df248248ff4ef9907e20dc90485a310753bce7798e53029a3d4a72cc06700ca018c72c8ef9029a3d6a904c06900ca15bc2ce51ffa3fe16ac2d38900a3ff24cc2d888f6a3c3034c062806523c248240a8815323fe3b92904d1e101a603140328f09029a47fc7b351e181a603148f091ffa3ee079a8f0d1e100ca018c71dce6b029e38ea8f0c0631c8505160a282368df3035c06286f8a35f031406b914b9d621582886c901106e073c46e4ff987820fda7f9c06700ca0f2c19883729fdf1a9c1148fa19f420d327f6c06700ca0ca41b7486981ae03144344feb8eea1fb423f845d001201b27f2c2c121851d8e3b191d89f771c6438e82029f730a547dac331073d3e6e1fe847908b93e560f68f8d859e47627c2c58f026d3cf622f80bf23b13cc62a191af0ffd3ca602380f700ed3c7e28084d1095a10ac3f187f69dff42642394efd8a4a11ca76bc6150d2909de3ab82768ff3139c3d2c40509891aee16280e72265172e2e590ec871712bc35d88110ff1057e1c5829b0f4a057c00280131dad1e963d2911b22fe1e04139800701293b5e15f914a9d7b01740d4878e9d6f15e4209871e9d6b173483e4ead896a1792753c44900aa18d2752ce950e3d3a760e083dc9d3702b435484f89d33071c1ee4e958a421a1420984c69d2702840ca4e85894619d24b8c6c90e9925ae2b7871e92ab0df484349538846161c3858628929f108c4a6c6050c4924fe1e1922c927315dc2e88ff50b4124c621086249237189c471c7050e65232e0d89138917f065402780b290a712f427d483d8c06189241ac09309bd20ce35788258c1219d2285c6a9015a0ada27bc01f23c1129617286e484d73edc7e586731fa50446088807884d3020c04386a704520ae2088c083010e0c14048c21d056501e603c8833106a236a047c11100dd02362ed85fc80f320f4191808d048e02240438833110613dc7f8895b10a624bc03c850b131501e60468833048e20f419184f710a624bc7f8895b11062094044808300f20074043802d010a10644bd88bf10ca04b4456822f04123ca47528f9b1f1a056c0ae8091011e09a413584a4917f24bc04180850126056474d485381a2030c044808310a6262c34d84fb123613e2429c88304da3fc44ad872523e20e4c1d2875902b221943a183f3025a1a9417288ad12f618ee10482a089ef02344198883107a0c8c123894910a6232c31d88e3131609b48f883a50eb2249c4c2874f0d5a19dc302897b0d4a26444b880d1018613dc326856089ef0224041808709ee22fc21d853f122d249e39686090e21238e04480870d361a4c30086150e221cb44c2463b811a20cc429808901061a8427c86a10aa218ea468c3a50e9d232e04480850aca159c2eb895a8c77220c0678089010e00b43798691131609b431d891712920344017801d010e194c32f898508e625ec22884231ff23fcc31c8fb890a70234419824701a2030c42988cb0cd6157a465c247011a20cc441885312e2232c3358990919724bc4a48089005e0074043853b117e262c20c897b08a6109480e48bf84da3fb2429c92f129225c406880c3005e0074429891691771d740fe48b78a721b8a44dc6030e21221604480850ba921b629f86e290d31bcc2b048598a7617e237cc6f90ac1214e2ad844d0a6e107c80e483d811a232c419c75d048e421a046c08d243e22fa1dac6970769209e21286248c77194c121450b84da12a47f543b18d3e1d0a046c08d0762142c31d9077104d18ee096907722c220ba285c3b1240620f21d8c85307623fbc45b88330106021428581c10329142e2fd85db011202142ea8f2511750ec60969212811b091c49a808d116e3fc445d8159030203340618085110a20ca1d7c0930311023649a818110d2091c9178323011a0ebc28590652422482c0ac83b110b1142e917824710d224d41d7808d0646))) (q (ReplayFast.packedGroup 6 0x4a2a953cee7187d4a5603588f6913b1cf41cd85cf0e3e09fc0bb84fd096a12e40449295254e111c44e52a78112114400d805925264a3a952c53f0bfd4a8e0e58184a52b1cf41cd85cf0e3e09fc0bb84fd0972022421e889ca5134a5494f92889327073c4c941f983f20b6414a52a19dce301a94fc0c9018e0a540188178a53b045409c529b8396322a944c4b525114a660d681e4a52b05cc2e784b5097202240bb827f235e4a3c01b9295252f042410f82baa52b13f402c9293860e0aea0b9c4b50972139c05580a502e54a465c18edb170d4a3e13d817501bd4a26044875124c30b6c8e681b7004a037a80ccee71845216e5b68edb16e105ce154885b02e618d244ed019006d05ce100871b0e46173c0449019006e05dc0b9926122724a2242dc08b10b62272946c58514db1c3c1a0485f9dce29ba42dc15704ce128c42d81891dce29bc76d8a6c90b7055c1338089094609ec0ba80df10be062476d885a90bf062442f489d8b9e2274018802502ee05cc89c928b852a4a2616e8752a50719ec386860507262cd244ed1cd0ea647343a886ad04ce022425191ef006e19e444e526d8b4616945ad52598b4a169c4e65231839617fa798c0ef1e610e2e286838a82bf0b0c0af520b8b661cda8dec223237927f607789fc9b3f03bc6cf50fd81ce43f27f5c0ef1fd53c7e1ff8f1e8d7701ec35d51c1884220f287cc0f521f11e36075878ca13706fc896506f8d3a49621d9c10507653ff6020923083e3017c0f84f698e4a25aa277c0fd09dd3c860748f208f430b548e0410f821e1e82718c0e91c6109ce16482729e2f03cc84d4e5181e241ba256c501095938960dc924a92ef1d7c90549718236389240dc0e3103523a63ac928291a70cac1ce48898d323da2090c1b9024121f63ab897090f706e472848758d0e3ff2437c7550e9d1efe16c87be854b21bc34b88750d3225dc444869d10fa082403d807f054a21f243cc6530cd611ca437c88910ea21e443784cf10f6234c444887511d1001e31c800691d323a443c49878e16171a4bac16f0ba925a62e9871d074521ee43d887980f601fc4c388790d3e4a1c4ba495f80fa01fc773492b8d5a19e2492c527123f0b7406f48e9810201fc329884711bf182433d48d38d56020403f867b0c122296327884690f71a9c3518f1112ed21e64c386a310f521d64448879114a21d2467c73f0e99229678b886e90eb01ec03f89690d3a1a6443a928712bd227e0b7926c90f321bc43c8f11113e3c5c4af489f8d4e3c5c43a4879810201fc33c808100f601fc15186e109b521be39f808100f601fc43c86990d4e1a7c3528925125621bc33c867b0d5a1c343a782a3074a0bb446f91f1113d21e6452873f00f601fc48f86a90d421a6c43c897712ea0a8c17688e900fa020403f86790cf61ab4386874f07260f0446948a5a512233c34e86a911494a2603f807b250f082415248cf90de1a6c467528586620daa467cf1110f522967888924913f0f0446748978d5a224e2f3874c9113224c44f88a51e2e2224352869b112d227e34b869f112f227c7888896a5070f0c3a7528180221172405c80b0d1d49fe0768006a4fb1c741b7527b86560e7a230c3fd08c102d607e80b4a4f30a648e547638a420b7434486dc800f001c3b152778aee179c2cc52758bce3d72939c055027149c621291808b9734342128ce8824304842e5526f83da0b341194e7b81ee39ea936c5710ba549ae0dc813aa4d31c7c7f392678c3200da932c75f0e0512b61ff84d10959498e3208efc9e9307e47a45261a3da1c7c34582949b2706bc6c951518236454292fc69b0c3612ec346525d8046101475b83291f09496e08983610295496614182b48fd3120c26b804301d2140c1fe8f9b0fd21fac3d987ff0856169c2a152578fd6117292ac04d093a01da929c7290e65494618e8710a49f035c062806900c600a400d86650cd6114c2af84a0907f20fc2d2845b109d3e3631c8f8c8f6b1dfc3da8210a49b159c2c1524b8b9a05ea803c19b200d492636192458eae1d32803c0f1200d49061f58742a39f0a7c0f682c10f4649041eb877f0f6a450c8e78233067a0d3c1c35241853e025291ec2ed07c148e60e182f083e301fc0f887648df311d437c5231853e02628f0c5650e3d46be034914b80ca1682891c76b0a8d419e3c887dd0bbd413e0f68232a06b09b482e501980d2019438c85a09fc73f8c732848720313f8e24084791cc53f5e2ed91709e8711fc8174f138912408a496c20906890b1e163912292331a8c3a1486982de3ed237cc8f31232108449b406ba41201ac22d896f126616a439b45318e120d02035c06b08b614c491e847501ae03140318e831ace1be2411c7190b39150639291ae80d73c4c240873700d509463fa87b880d73c4c240892d0a6211d406b80c500ce15048b885611fc609647d8803d03da097c80880ed058221a403582510ede208c88b91d890d3019c7f182c100ca3c6c06980c5029a3e0c0f081e70302064c1eb87a31db91506789848108f614c423a845b0052006c32989810a8221a432f91e090d34134434904e8a83120423a80670c72377c2a08fe29e27116c91e8f12918f22844634f138a6211d406b80c500d2414470f914a9e1b194c2b0492d8a6211d406b80c5125a382481786f98ac2150637c8540925b116c91e4929a412) (q (ReplayFast.packedGroup 6 0x216e014885a94df29bc33c4a9b8af200da537d2b114be2a249644a6186120aea52fc521099a296e0198023026d248e20b894c90b7035c266467990b61c8c3a1826709464ac43ab8a5b14be4b3454487230e861d5c5378a610ace2a6c33c86af1246193c5c24a9b9712480c5954a8987961d4a537cb9d0cf21abc95f4a619702301c5bb4a5f96e22e6c5c385a50c9e437c5ca4a5b8e461d0c3ab80ad0a421d8c266860d0c9a1044202871f24760e6c2b081070329216e13384a310b6128c1338a5f1db6296c2b392b11726248c5c14a5f8946099c52d856725622e6c4918b8694b72df476d8b7894af1d643a6492b82e62a244958a5b14be298452b81f92166099c25192af14de2a6c5988a9d0cf219ec35787050e662a9254ecaa924a62a8a54dca9b130e19e433d81590d5e18043828649206d2a6e59a8c41184a24d46194a6f9db629bc4c386790cf61abc3008649186e056454d4a6f9a0e2a7495e8c3894c3295c0fc90b304ce128c9578a6114de308c9608cf698470c7c33d86010e164b42537d2c11855298676d8d210cf219ec35786010c92347a52fc173151224ac52f8a5714c2099c5378b37874a1d4a530d2af04ce298459ac1591dcd29866118c3f0ace29842c24b318c1a1922530c5a51861297e0b98a89125645846144a5ba48a295e29082dd152d24ae544817304ce128c4958b3116d2295c5b88159130f261c33d492b82e62a2452d92af0cbe07e485982670946297c59a8b3714c219e433d892b0d5e18043248a5c966f099c59b867b0e0a3b6439881590b4a2cca59bd2bd16752cd613384a316fe19e433d892b0d5e18043248b7a94b7099c251885b14be3b6c9418b3516f2056452d4a5f966e2df452f92bd82b23b62957c7550ea21d3416d8521152f0a5401a84cc95134abc0b992bd15122a5a960c8e30cf543862d285a919792a361b68a8b836a046c0bd4a89951648b413384a321c22a3433c86af0c9e33ec54492c118cd2a369168cff151a4b0463550e18946099c54590e10cf61804385870d25a30d0c2c492cf840a105c31a52c7820e1582870ca8b04ce128c96390e1259b2dcc33c86af0c9e2dba870c267094643846038a58a1c3128c133922d259a24ac3a983cb21c2441690f8b24a1c3099c25185a50396419459185670cf6438430082a909ce02ac88252cd980e2d0a963c67b0c124afe3278b96951748b495f8cfd151631a4960d2c721664b3295fd2c125a24b3c1e592bf11422fb295fd1fd257d4b4696092d1259f4b3c3a952d187964b22967c64f0ec54b068598b8717362dc42d292c1259b1d4c29092cb899a10442cc52c187964a468328b28a45b0f049164a97a57a05cc13f827b04ce128c96087592522259c54b52c7874a434254bca9719fa344439b8c738b66289254bcc73154e24d454b4c7398e634f47dcc5310e6531ce63992c70ace3ee42c285a5259322845ff52c7a57e3ee61e58fb9258b055c95152bf9a56480c5f14c73991247f463952918e7a128c948885b257e3b6c33d8b930e0a3dfa95fc4a3257e0f2c19887532587148475b84cca5831d3429084cd0066008c09c52bf97364a4442d920316514af60b992b0a577105c2c452b982ae0e7a95ac1cb03154a2e182928aa5631c843aa874d0a421334208841325694abe95892aea56f00dc19c92b38af61c7a958c5210a9a0c243ab8702a55f0c240b984cd080a104401490b301124ac415492af2566155427e52b58e3e0e543a852b384f64acc06f52af85521334014827b01124abc2aa825b02154ace0d785a0a56305cc26680290576022413d80a5255f037c953c3cf25113fee07a8ffaa333466473544558e421152944c7570ea105ce9448172986f3b6c33c8c390d5e30da94fc46b24ed4a2604484b9015a3d8c94f85d30afe4a9c15d81f300aa4a22953c2d3052a008409b529f9ec612d425c816d02d202b494f92a705754a7e044929ea54f4a9c18391b8a54f009c06a8294a53f07cc94f52a186160aea94fc21f251140b6390902c82e705cc7ae492b84ce128c495529783e618d2947c30505754a2614a80d5006d29be2998a6ea1c317fc29490e10b0549862a9843d887a13f28f7c8a117f14066223885f845618d2380c25f057505ce0ab8267094605cc380928910be47bc4b39018a3df128c1338b33170e19ec3868392a0333b9c618485f896a12e4044885f203222447f988a11179406613f817723de00dc44ec44709f9217e25a82670112128c3aa885f251e4a4444e89678cf625763868340913b34c469e891b040a4a4a42fc9671db62572380c173096a4a2444e90191cce4a7c42f87010ac2124c2cf4c21844218d242fd019011212d494f9261113a128c0ab8267184207e4733852902ae099c94b885f02ae099c76d87551dce30ec603c5a52552161242fc15710be4a8495385a524623b9c3ac8c06a543055c42f875d25464a8294bd283166e0e4c18d832306e62ca2380c7012515221e0358886a3df09fc0bb928f006e042411582baa03309fc0bb889d096a12e404491ef252e15840629018a55b168c2d28cc6a557168c2d28ccca52f227425a80890aa64a3c00d929ca3df173c25a80890aaa46bc9475019a52e00da610c85b20323b6c7738c20913b227425a91eea5531c2c33d528b84420aea8f7c5cf23dd27ee0e489faa3df4a7c044926123de) (ReplayFast.packedGroup 6 0x30c0689214906f01ac41b5371a6b20e729a1d34320854dbe3748cfea6db0214016930ea3cb041c871485b818a216a0b9c17323c9216e06b885b0ac213ca9b5c613042e18d244ac8951122410a9b4c5af13754d9e29d853f16954d962da8b50a6c7147c29092e0a6c318243578676a68703541475247a6860f8c224843f086e15bc9a292472086021482283c126bd491e39188dd0eb2491a9afc39f0742021c9ac535d8bb648b29adc085010e0e829a1c3d707c6112421b90450ade4d149049042a08b030c06681e72409410e9ac8037208305ac9874f6fa68634727b5cf6b208617dc7b74f6b8be617c47b54f6d9eda41042fa9044a6b30cdc19c8036a38f471c1fb50c98742021c8644679a166132433c85a0a6af0f041fa4c37986e13ea9aac4fb26a703f42b050c98eb20f0486483a126a30b743a7534f86620f2c9898372a69b1cfc3a7534b86622a241e59349873a21d438f53478e3a2a241e5839d05ba1c743a8839d0e7e4a5a7afc7230d3e3d7a9a2c723066e184c38f53439a7e338c65f84a91fc14d062d888d4a67f16cc2d78a0ea67b095431a533b8a761b8a99cc1dd07ed4cde10290b906360cfa900d20107ed4cd60ab8267130d3416682833ea5ef0eec97b903ca667055c998c33107960e7a997c267265b0cc41e5839ca65716bc8325329874a3ed2993d2d10ea5335657f8c6919aa4c9617693238a761ba2990c6ad0dc94c7e17686e4a63b00dc19b9268a6130a7c1a252e18eaa1d3296ec18d02f534de859859898b7052c2d04aa18412294e7d18bec8edb4b743b692e0913f07240c2476d8cd205cc5298173113e1db496e87250eae24642b885d302ae2a846768aa7191234f442a8b18954321f469b8c5b24a62a8262dc5710ba6055c62d4d37a4a634da62dd2a30312316c0498ada8edb19a43b6434384120d0a3b6c76d25ba4c2298dd2ef17cd4c665f392ef16154c5e30c871ea62b013c07d80aea6273d241ce5311888a13f2987c3a3073e0b6c147530d8e4a4c0e3508972a5c34b840b953018a6e17e2970c4cb080a10442c752dd82e630a63508c28a5971c6c1ce4b8d8a6e13623b6c1730eda294e3928a5312e5297602b844e94a70f045c645318a621cc20aac1cf02a91db632f8173113e4b2c2b885d30eda294c52e9303260215c42e98157254624b45894a5d82e61db4641889f153e15c42e98157254634d2529c15714c62d249518b8a90ab024c0c3476da59605cc52992e125ba05cc44f85710ba61cec251885514ba3b6c92982670b1e105c2229181184608143b68337047618641014a5d94fe29742d78a94a5bb15c439d92dd261a128c988530d989631e42d790df10fa31fa96ec57109464c3c2b885d302ae0624951834506822c34386829d0cf5297639890610e5221f43b64a5382e6227c9868a5310fa2972529d2dd14a61d5c958530d82e6128c986931116894c36251930d17064c4687f86ad24894c3e491858ea61b15c496285d290ab01ac39d8854a6171a8c61452cb8d4630a40b95297a52e0a3a5e9cbd325e22af20b9c173216609dc965530984ee1322983c4250846325a94bc613252d4c162128582a60729449788a9ea6034bc456f52f980b2114297ac20920c1341618d839c9a07055c1d0495380620a3a0b9c1730e7e1d043508952971b1cfc3a849538ea209dc3a684c71d2a10442e983970e3d24f62d58952904b0cc481e83bb06f63d241b541738eae24f43ab92f5171a4ac40b98d05248a1ab443e84a321fe20946814afda4a62bf297acb8d248a1ab443e84a316e220945b74b8d8eae24f40b98b8d09464bd49808455125a4be458c53018eae4ac44508bf4a5eb491435687572562115497a47ab863a1eaa97ad0ff25ea47ba5c6c87d171a2e54334925317352e363ab887d09461d3435690ff1719436e1d290daa5ff2cfc6348c6525e22b5297ec31307e5173e2e7871ea5f72fc49778b12a5ef3d2497b52f9926a2c3a97bc37925094bd64b285a511422fa218ac66917350c0618a8300a5e7072c0e389c29a0b2bfc5eb92ef1a094b763968732a11f08248474b8d971a182496e52f18412486a977c2091f454bb62128edb09ba0a7493852eb82ae174a974c7430e2a174a973c33107760e7a972c05101614b8e18e92cca5c34a9c93b52df85ca0ad296ec67525b71ab43a652d98c0a209a96bc1cb07460e740ab83a5030e0f7c04582e5056d4b561a0870f0b114b4e209861ea5a30e941ed52cd840a0cfa960c5150a421c0a95fc57f02ee174a95ec08b057505ce0b992a70aee1662958c3cb0ea14abe29b85fea54f102c28e84c6a513088415a4c21880a30828d7c1ad03620e82884c6ad21fd05ce25a817301124a9c3ab9289079a1d0c38a91af061e442406f528380fa01ec0c451df8a2a158281bc1cb038e28c261cc56f0b3130de266851509f930ce0e485fe93f727ec53a4c318b5e16cc5054c298e4a3d7a612c1130b35308e044858f080a477a603c11502612cc63aa8750925701ac48948dd80d6237233cc0db029505ce0b9892b015a19e454b9167026e0aec01082d305292a5e0188033052a03742664a6f81b2036c54b4a5f82ae3b9a4b3c03121d919e6495817314be19e413384a312cd297e5378b310e661cac52f8a8917ad2df621d923a966329bc52f8a89126a487c5f64aa38aa6037a54ec39b0e3d))))) (q (q (q (ReplayFast.packedGroup 6 0x2be62d58b5092831ab42ed92e08c630cac87789410c62491c57c8d1919fa33849d6872b1fb62fb257cc941248e2be43328c6295f325043188af9044a08d41bb8bdd145616b48324af9928218c42b38af922c6285a57cc63112822be46688c5322ca26b2668d16513f1314e17693a2963f15e41164af9a2ca28da4a0c32b21de2502578c2dd20412506318924712822bc449a8cd495e3491c6948d0f0b4a41949098bfc928318c4923894115e224d457c8cd1264a3182578c9410c62491c7a38f4915e2314c1768b1e9e93491c2548225046a0ddc7a4932527232af483b89a89e9320cc3278c66928318c41959247128233d42d2906517ca4cb41e58f4906ee0daa4a0c631065604a49b692470e463d1c66b894122961c7c2b2906902ae4cc45ec9077144d3d1e49a8631a48e4ea47a390c90c62055c9c84f47a7520cac9238f471a7e2c4c63e82ed2722055c968927aa7530cac87793b1275233745858d2d264a31da9ddc5a711a94ede17693b6a7630cac87793b0a767041c0f380db0abd4ec69d9924727624ea451453b9a5a2234a9dbd39d07b61ab41d2886ea7634ecc9d8832b248e3d1c6368cd90a7619949a08ca8a7674ecc9db89b7134e3dbc33089a4a76f4ecc9d893a914364c9450053b58d5a4e729d9d3b1275219942d393b519364ecc62f53b58b4e3dbc29d88d518a14ece29f88d4a7630cac92393b11e8e344a9d8d3a919de3dbc9d7c665199d4eb63988a358b5a28d29d1c3db074a4e8c9c653ab865643ba9d4c32b1e8d4e9e28f84c89e8f0e0c7a353a58af21c7a9d1c15724f54e861d2927aa73f42e41a646318eba0cac1c0834d0c62405a9cec2ed0dcd4e6e0e785faa733287455d8cf505da2be29cbc53b0dcd4e5618d92cca7271abc98f537b8bb62cc2958c75506620f2c9a7932d25624dec43753738aca175a9b7c6631ec6216a9b5c4170b0d43261e090c8a6bb15dc38f53478a3e131a631cc9f15f6334c6318cff0a720bb49b752978c9a349a4b2c5ad12c9216e332885aa4271c8c9988157249a105c86a85db268e4d2a7edcb0f0ace1c8c998934f265a055c9c182671db2170c9b98d3b0bb631ec1768a8905461ab426986e6963f285455dc1cf07c1216e42d8abb248e49b458f8b6716b62dd47ed8b80963f2aec42d9247252e49b49098b1f265741945914b1f963e3f6c8328b1c963f419458f52139576491c94b926d20ca2c8255dd29710b62aea7b7c5670b463f0255dd24726563dbc55d9213196a3374955c5a3083e162a909c567242647ec9bf92ab0b460c748398aef124e176c2f98ccb245a21f4628923d199d484e2b38af719da326c5e685a3063a249c674864b19de415c2fc85db245a417c62f4abb8b4a2aec8fe90650b4a2edc20f8ba592a2160a55dc5a520ca2aec5d990df1792192c5e5853f20be17e49ae8ba49edf4dac6718cbf26f2347469e9213083e41cc7b785db10f94dae9b588a126e94cae9239393265622845ed532ba6564e542d7921f17694aa625484d909ba17c414e92a90b814e568328bb5157a14dc86f85f917aa176c325922d17b2417c5d3532b978a4cac64653939a024e3e90f8bd0a6d741945e38bb91fb62f7294bc85b26d6491c9c79331265a055c9c892970bb6435466e8cb50a6e168c2fc5297a5622a2439f82dd252d4e4667193791a3a41a469e538f99ee344466c84a9266b4cc499a932ca71b159c8345297a52e0a3c9c5c021006a11329b9d03d06621c8c9a7893f11d24e0c2f6859305ba488436e536b90b64e3c996933104ce055c923937326d54e0e1e583310eae4ac43a7937b90ea164c38f53738e6e16bc9b98a04a6d7334c6788cfd130f12a44c353378e0e160a910c7232441452e309861120853d8e2f38f6290b719944be87591ebe216c8a58b49173a2d6c5c58faf156d452e923885b24da1cda42dd14b10b649d49c2933126f61a947af921526d64dec35293370c694dae21a9382a2973d7c923897d0eb24e34327924710b64cc49c8488f886a18d242dc6a51ebe48544be92470e4605bc9c2885b082e10d48a5936b27264e0c93685830aca159c38f888f26b14e0e3278417248e1c8c9c59213270615942b3871f12ae4d629c5c64f27154e4e7af924726d625f43ac864f271a4e469c38732a6d725f43528f5f242a05bc9c2885b086a452c20b8759248e1c8c198871f0aca193c9b5938d0b064e069c09344a6d74dac9c7c737271316942d485ad14114dae39b9253194616bc67d514b8e321c6c309860d22964d0c3a4839c90b705bc9c281570d4a3d7c90a897d0eb2491c391885b26d6410c30885790c6a1c7c18d8331271e128c102864f27124e349c88b9717022e6c5968567124d4e4676c8fa317cd4e3e2bc84fb09e61054051846d0ac14e366368ca91a2634047d78b02a71308149c4938b8e6e16942d4925319714e269c3833f24da1cc29c3c72b0e522f5244ec6a5015222729c2c6a5004602a42238c36a707160c9bf85a325560c744938ccaa4272fc469c9379242634f29c0c5a70b5632fa9bfcbf10b462f0a9bed1210b354dee38d8613261d4dde9bb8c62a6f334742b38d00a4db49b45ad8b8b0b462dd2936d37924da16bc5a6537996a216a45b553778b5e31129bacbd10b522ee29b9c5b30b4e32a29a2ca391426168c514514b82d602149a28eff2296410a90ac0830112) (q (ReplayFast.packedGroup 6 0x20945f48d311a2a159c529883f10e31c84958865509d200a45f4887119f204b449e48718caa13a401488b919be34c47b18d15271a055c438893d91422e0a45cc4e90052195439088b925622fa245cc4e90052195463c8b0d1a62115469982ed1ec6345449e88b919f124f62b3893d14a72e0c18e89270cae34ba49ec3db074a49ec0ab875510b748ac3a8465589d21954587893d170e082442d882514a5252e0b790c8927b20fc42dc02910b611544a5485b8caa13a463d8b0f268634ea32acaff1686209442d8f6309d24324916815702d6059c2ed814b0caa26d449e8b0515ce2bec21185670b1124f649e85c30e1e159c1a18b6a927b2ddc5158cab19e2082449e51a186624c4c9424b4390b613a422a872125622d0c5588ac191422b0245cc721256215bc1f192091d7e4114095843311724d644b8859b0b3a17b484f485b90b6486a820c03120812d0e9788b4326862e22879c089234120fe3ae832b070220fc1a6818d21e5474602a91d09ebf12a49764e9d8a7617fa4b6c5a712d934a62d3928c99ab0e8c578c26722c52b5625182ed054e022c82c91810ce6105c923939c91731c842b783e3241204ac45c89b29567022c7a5485b840a216a22ac6a108a926ce8f4930e89d31c84014875525622bfc3a186a109d243241e0922d010a055c0b7816b02ce21bc2ed8d290d5a116c0a58655136a26cc5788ab31a4228fc7928d0695672acc56a8b0921aa2c0256ac20915aa33d45fec5a3176f108c2c54af195e22edc29f85fd038248025dbca0b195a3c946504af190da2ace5598ae521aa2b8a559c20915662b562e1870f067d2ace4508bb693671c843a186a113662dfc86a8b72936b1d541c281fc93671ab44368b4f0e4243542e18b4d0aca0f8c9a4812b117310cc9ac46558782452c437816f0eaa1c843a186a10caa1b7457882d7073a0fdc38e818f0b3a124c24790b309e913a63368aff0eaa1c843a186a1256200a45598ad509d222e44da89b3198a335451f49b58eaa2bb466a89b4936708247d192f117f922e645c89b315d247844d749b385da26cc29f93b693672aec50548b991724d0c74e853f26824dac4d94e9da6862b6e4508ab891734d0c45c853f268226a44a789b291732b8c5728f25134913a619e87550e421d0c0b78f5f0e3a22e42eb83a109d20e9474e819495ab2acc3368721256200a456a88a117592b564968adb26d62b6c9198ad4967f0cfc3868626956719b457f87550e421d0c3508029167e484c9b78ab316b2272c66ac5b1156b073c66a85fa95674dbc55a8ab3138a4e7e1768aba956b4dbc9a1936b15694dbe5a38b4526d7343c4a65213825a2cfe7b1866d15fe1d5439087430d4200a495d8b3f24264dac5c88b5918d22dfa9b5d343156a2ab44a78ab2a6870bb48ba83a5264221ba95dc755252f0e0c84352478a5213d2919cad3129e2b6245cc337072a22e2909cb4d137e2dcc8f0c53f26812cfe59e8b47168a253c59f51638c0a19da8a5c75510de3f6e29387509e8f059c0428aa31e8e24727afd30f0746008401891ed0ae204da7a4c5eb096a17527a3c0a309e9395e2f684690b3d2a8e2a58aa29a530f04195838111a6314c0f9834c9a1f105c1f14ce182de48ca66ac5db1cae1d42668c4a909b131a62d184232499318e2d389a495ff00a44a5c755129525b6212924c92971c8433489338d561d0a45cc86f05ba0a3a438c32b2172216e1c18234907f0cac1c0939e8c63065410dc04f026d00a67b192470c6225f47af87590052086c67e8c6915fe343c17686e90a7e1994652421b805218c44be8755107e346449a8d2a805300a410d863112fa1d5442d832b26da1a949c29247126634048a588b910e218d421d8a1f0b6a327a45cc63112fa1d54923821b0e6e3402014c21b0c6225f43aa885b06564db43529385248e22e401489452296089431a843b1452239e2d88ca8805318c44be875510b60cac9b693850b6616bc47380270052019403493430b3e1d2446948e7843618c44be875510b60cac9b69385248e452c11286a50c6a10ec50248b992fa1d643aa8f5f0e6e344c5818c6d05da2aec514421b8c6225f43aa885b06564db435293850e4620fc10d894b1a3a452c45c85a918c632aa45cc7230c6225f43aa885b06564db49c2894b229647843528cd110e318c44be8755044a216a10dc32b26da25f43aa86a5270a1c8c10d88711616452c2d288e6843725f43aa821b12ae3fcc90188b884373d7c4be8755043624d469682ed20be1b9429f86af252e32d210dc32b26da4e148a586a50e46086c473c22523c2334241fc63112fa1d5442d832b26da1a949c28723107e239c4398b13229625b42d48ae718c710ec38f93a50c6a15ec116496d8ace1a9466a48e78c6225f43aa885b06564db43ac8f5f270a318c013802912da239c9a182ed277133561128cd1a6d618d241fc83f0c6225f43aa8c63126a21fa631c63112fa1d5442d832b26da4e148a586a5044a334241fc5670c6225f43aa885b270a20fc2c2821b86564db44be87590eaa1a9439185a30b4a3144476843b229618d438f821b0af2410a41fc63112fa1d5442d832b26da3d7c352938523f6169c6318cd1107e452a631c5a50b460cac85c815718c64352668c567257618d2631c5f120be4eba318cf5f0c61314e1e088d315e20a3a318c63126dd) (ReplayFast.packedGroup 6 0x73c1ee83a507c24d24176874f0eae2e72459c3c126924082454c3cb2341222e096810e90b708541118036875b081485842eb8d4213f2105c5792239043e087802905d6082c67c8f631a2a459451842eb841600a4087893505d50d6620685a085d7482c510420b821e13a40148d09005213a469a8f6314823c946914155839e2902087cf63021e0eb40aa90c9078248b4810808502ae059c2ed85ed10b64bdc10590d51609082e45486ad0eb215ac1ac887111224bbc45e415582aa043c10582eb1f722ac2175c10f04160eb40aa8f6311160bac5c38209146a4182175c605125a2ddc2b382eb220922a65508b869117043c0aa820b079624b4882435997de4bbc5c4420b875a0554087820b12ca26b2105c3ad02aa3d8c087888b24f6055c454820b1a32159c2e185db0ea21d4c3ab86ad263e34ea105c60511a6099c0c086770d5a1d3c3ab820b1a36159c1ac420b9db6181433b850d129e0bb482c8f4b129a1ba410580e91e4210948b68542915325944fc488b87963d8c44588a917da28d483248a987960e94393917511523e5c45a85ad116522d61a89065178d22ce5158f5f142d22a65f7872b0e6222362d68a369117487c5d5485b87822c321d6c10f19fa2bec1d692f116d50eb60878155075a487c4a18bd0875b0f2c9c741559ec6043c2748d1d26f205542748d3d0c0a0d645c5860525f60bae99882eb26590d6693d88d305d7055c13382078b860bac33b4155821e13a41e5815525f62e2a0aac10f09d234047b184e9078231f439383a51626252c8ba8f971a7d043e087893502a905ce97a932a82ab043c7b184e902aa2c2c79289b682ab05cc274810f040e055442d8359111a3d7c44592f1173a2d9c3ab8f970ea21c5c2ed83ad073d22367928a4691170bb41f085671115216e087817302aa159c864922d02ae48aa3b0c759115221c45ce435982aa13a47928a0082ab13a47b1820706b231dc3b0934f145e04f42d3815486b33d8c695895b12ae43243ac922d2042059c2f686ad10e215ac696417389d23d8c0878207079605cc55b8b1916162b24302856724a21cb458b865918d22bba0b9c3cb09d23d8c08782070ec222341e58f63074a0f041e783cd06b222cc7af885b1f2e1a8438b936d25e2253c4a688a916b6105c551817321c617b448e48b3973a4bbc6004761a6322e021acc3590ec222365cd92ef17fd1d862b3876105da0f7c445c5850382159c2f985f721aa17049ce81570ce62acc0ca485b96ce4bbc5e64761a5e22d221acd17518ed081e1958359040d12ae3f9877a840f24d410343ad82ae43521a8c4250b15081e7b184e9040e49ec469835102ae2c2c1d687530bb643521d6c3ad16310d4610388d304ce49ec0ab84e91ec60d442558d2b1a96159c3ab885a89573d8c8b186ad0ea61d3c2ed875721aa34b21a8d27b02ae3d8c1a88c891a56159c2e1923d0bb617d49da875286a312ac36f88d304ce49ec0ab8f6322c61ab43a985db21aa24f2103c7271ec613a41038b0b06a22c6c7cb8af712da26da2b6c20523010d462748207136e081c2748b191ec62c2c4a78aef10fe0f341e7832b26da25b44a68af7082e2a8c1a88659162e1abc66a81571db2128c2798f470e7e0d762f6874c86a30cac9b683cf079a2a8c3938f630d5a4b0c66a819109e9081e27483a50e4e0d74103894d084a0f748ba81cf06a22922103cf630e4e081c255c4ab0ad7486c372829922c512ae4a786af190e1964628435d99120f740e78a4686a33e5c50d420798ee322c7cb8f5f18bd043e7b1802906a2043c1ae90c90eb20f0491681570e9e176c97b8207243e2af2103c56b0d5a1cac9778b69111622348748b7121fe253490d84a9008a081c3b085c286bb12ac1ae87370b6626a21aed2ff06ba4cc4996815704ce15b4356916316e2289410491588adb1d4c3a785db0eae48949cc456b96422f4c5eb44ab87960d761ae921f17ad0d7690f8bd31641043e195810f06b30f0457f410f86a22bc4087939111a6099c93d81570e4e3d8c90f8ba717ae22cc45a8bcf1db612a48b18bc50d5a3e5c3a98bd90bb60bb47a58ad50b861ba44a68043040e14fc3b042eb8bb61ab43a9410fa7220e94175810f18e64192175cba707ba073c4e8410f9ec60cac1d2856b0e4e0e2439590771e221cc408785650e1e15b44fa89b306ba0d6c1ed83dd02ae0b042f9900709561712087c6050e561c441928f1120ee0604398925313ea0f6c1ee82eb038a17cc2e185c1021e12ac7f283588ad72f3c83285b314390d462748b031a220d449788b7486a33d8c67b8d110ad60d44578c3cb12870ddc8d0456b8eb20f043a788d3075b1ab4578435197b60cac3938d110c0a251c4a18b0318da0d442b2856d0ad6314c1d283ab075a234c9a482670e9e19ec3ab84ab1a26416491e820b040e07448894c5398a631b21a8cb0318da2f6c688860518f6314c1d28a2924f6073c1a88971032206341f08e87053e3b8a63dcb031a220cac39382052172055c83485c719b22b547cb8d1298a70f740e78a289687099c3568676961b0cac57fc8d318a607cc8584a53a0ca2c924a5cd3d1a3a2c4c7af8ce2927b28bc585939f1a5922e68ba8d1290e31b34181883fa672037a412c4250846326232ac42508463242274c65509d200a44388825136a33e2412c87112961954274802910e2))) (q (ReplayFast.packedGroup 6 0x2ca0afc0e702bd17962e885d70bca06e406f4ac197a62b027afc1b7032938f60648e3c9e8f06b48764f33832a04548b34f2180ae04da788c03702d64d7a17ec2b905760bf414a4ee384da3b9a768c29907b53aee360868e9d57021404383a292cf259c1464e87a1da065260fc089183d352e0df839e9a7734ec7f48ec3053a3e6269dcd3b05320a7c75d4d3b9d560a6c7c94d31960a4d7268cc16d154133f616982d70d1d33c6169828c99ab010c7904c7b87ea31ce0db90ec983f101401b4bab975630442d48c1e975716945d54c69861a0aea629c2db052930865bb8ab697ff10442624bd3a6ea16bc5e94b1f8e462fa439192b3163d22ce38e871b11652fd60a4836e97df148c2394bed86520daa5f4c3290e3d2f5e2bf816d17ae4d1c2eb4bd78ba2174c263816d213105a60b485d297a72ed45dc85a517852f1e091822c978b2c1438f4bad88062c9a5d5c5af18192dde59d826d17352da60918036964f0cb41978036960b0ccc5824b2195de2c3e58985a316052c3606d8472960b0cd401b455b8a32156a57fcaff140a16cc64f4aff8b5a169450449fd82a627f2473d381268a239c6804af18a6e137a56ac57b066a1c7a562c125006d2b0e38e836a95834dfc5ed4abd957a314463685a318f92af69bb85a90b4a3122259c5bd09652ace08b92b29563032c06d81e6955f14dc5584aa18afe174a4b4c60f0d3a0a0c3478aa102de25a43a583a095432abc5504ab1883e168c8264aaf8d3a0a0c056822105712aae34e90aa95430a0c307869d0d261a3c2908c210989294e1de8f32947b09541a64a37946e16a42d689a4946f2b8c2da89a890e700ac4394a35880627e62ce81630b3126ae13389aa936705bc2eb49b1a24216724d5c4a30cf522f658b8209172d22ce20a935891471344798489586fe25fa445c3cb21d521de42d834c8ad710942b54873803a04da433cb1b04122e72425ced11f492126124836e90530e041fa4761879e059c1cf456b8846326a103c425040d13a681d8c86840f108c64741738d5e15aa087c3cd26a20e72014c1730052081c2748d35021e0cc490f8be8821f05cc1038029021e04b45c188a1117a2fa2103c17309d200a41038d430ec216cc51e4761805213a40b982071a8620a419887609053081c0b98029021e13a46a188bd0ec341945fa420790521c743b081730052043c10385b31862163c9048843025610c49ac42079146081a414c2071166043a103c2070656043c01481730ec241141988339066e0c6c38e8341136241945934207821e22f44148029021e1c947b1876102e615bc38f89b30c02055c42488a1175a275c2d981cf21a61cc483083e1074a1c1c5618299040d21265ef9077145920a608788bd0ec205cc014888b164e41942d989c48ec300a40b984e911162e4c50b817309d200a44458b93021e22f48f741738ec205cc1958829170e2c3c1988aa090531d840b98339066e1c7408788291092163c0958417109628d44398877135a00dc2da843115cd212e08781730e3a2124095858f10521d841958337138622542da843116a121264248a1702e521260b9832b0ec220a41988a52905313a43b0817306562e2c589831b06851d860b98339066e1c742748761021e20a42c7812b10ce4cfc2d984311092212c9ac48679316262452380370b6210c4666482982e61d84414886706620c6c19f82091355219e414876109d224b458c48298ec205cc19584e917360cc4948476182e60ce419b871d0ec227e4433810f114616bc2d992090b1e04ac20b8a35105620a44d24a3584124602451c759078248b42ed91ff238d21c621990ce90cf043c4fc876102e60cc41958339066e1c5c38e80290eb20f04864922d0e86408404281670bb617b44d888a310ce2aac438872b0d5643a475f8aac91471ab4042856b23fe0fdc16b86ef11460c4406f4679a74e19e2512c75f06060fe24fcc76102e6043c82289f9142f0c6c1a049f986560ce419b871d0e6e26c62d785b32412163c4dd812b105310c401b47618ec220a40b9831b068613a4087887f02e61c5c0148759078243249168743204202140b385ed0d5a21c458d86ab1d7e21b45774761905205cc19584e9156e22b41e090c9245a40840b385ed0d5a15ac3b0482982e60c6c1a081731ec60cac38b84e9156e2d244e68b81039e0f741d283e105da2e747cb875716ce1d3c254910882e7043c4148173136222f456049b1925a20a24abc71f1123185c9334829905205cc820936d021e1c9409688910ade163c0959269116b494c5c2482982e613a44458b8a82e722d44ab85b302e641049b6810f0e4a24b42b7812b0b1e20a49349253136126ae8328ac482e722d444589570b6626844e48605116a255c2d985af02e6222c087856f1376163c75f8417137a4aa431449578e6e22d24a5c37912871d7c97e4173821e05cc45ecff31ed215bc392936d265a0804095858f1fce410a0b9c8b502e63d8c4968abf20ee26aa0b9c8b511163d8c55789c10b6605ca45ac10f116a22ce392856f116522d6087856f09d2222c45a8725117a1c941a2820916322b7c4db932d269e4d2c0e782672706176c2fe83e122c61b8458d48bd956e2d244e6932d269e073c9c1923d173922d6087856f0e4a13a444588bd116924f62ed92da917b0d1410488a1159122d655b8b49139a) (q (ReplayFast.packedGroup 6 0x3e3aa27c1cb21b95136044808706a54866352944c9d73071c0c248d784da235a74bc083010e486246bc0890106021c04280931d723a5c254815911ad51362219006a5171a9c945544b87824d6aa22c01d005a5112123c3e5048d51262ed893ea88f020c04391eaa88b0c241175443887e0f8aa20c26d22c5044672581109daf02240438ed6a44f08141594e4d8106021c9134e2f83960f82716c6a5242a10ec8034e2b9c5a393471582991c5d393614d829d1c99033606780cd00f20f5279ac087010a3cd27c4c18303a91e463f887909cb710042848464848f021c04283790742091a725c087010a3e22716ce2d1c960a7c72d543f9fea14bc27c543d806a00cc19d5311814a1aa415c82bb04fe04249888036a87700dc0bb935ea873021c044841890bf1a9c224885ea86f0a0c8379435857250ce07d80b0a863184c10c8f7aa85f087415a432186420d02a16ca390a76286aa13d42716e950ae324866ea85322bc03c5427884a2d9a856d0ad0e9950960c08ecca84703bc0768df8907f0bec41f4a33a7ce28ca8e1d1c325ed157627180fd0a2a1572a10c0f505e1507e92989c6a83b16cc5b54e19890e122470c541b83da476616091d8a83309646ad47df8fce1f7aa0bc4e708a53b3607492f709a63b32a0ac24304c939fe0778e7ea827124c2cc541189a63cc2a07d40f1c2e380424082631abd503e23c84871c06098c6b042778bda09daa06c73d0e99502e39387210e4a49b43918b21041234249568d34a8131c8c392914ea80f33ec2d98a22a80b27341048a40a80716942d68a32911b169444654018d3a185434753ff836648b2874c3c122962cc4437875921d14ff61cd887b269143a68749224a7f71854367868ea7cf193c518865714721964399870527cd4b7e1d3905d07b6099c96f522b85ca48aa9fccab3006d4f9e50487370c4a105c9f353f78eb20f0c78553f587820fca9f9c5d724d61742468c6ad11a14fa6104891aa7cf4f9c2d493e8a09719c425484cb20954fc613f83a2816f013c05b53ef8d9e23a29f6c0ff03c14fae221858ea7d3163c50f4bd397a600da867c527219d4f9e2d4856f143d4f9636792e092eb12f44ba53e38bde1d426a5c1b91a954f862bb8bfe9dd306840cc81a51dd138de0d081991c6d4f7e2fa81d6a7bb016c07682bf23a902ce01a802d004e00849b84047808e02ca75dc0570b1d173e2e783a28c0f1a7414183a1073a1c6c08f8e250d25084630a8eba802f0a7c00b80090f721df43b38ffd0422181c20d86249f57013c7d54aa1822a2a829edc377027d1b063608e80a7b3021c16e9104800f1444003520d807e0ffc26a920d27af038c0374791833a03cc3c84fdb9fb61b729eac2dd05294f4e3ac90610ea13c264bd8883041222b23dac041053e1ed47fe4f03807a01b23e9c7af0fa538ee71d8153029a3c2271cce3902a605347814e399c72053c73053d1806204c29e7c02f089d4f3601d8094a7972acc09853c9a3da0a329e3c51f0b9a1e929e2c1b7073202e29e1c51f0f4924060cd814d12014f062dd817aa77f0a6c15f82f0a77b47b43e553b98d4e0a3a9d8c2c3221d4ebe3d781d8a75b1dd43f085b688bf1004284845ea75300ec03653a7803e00cc2274f6d8fca1e12459c8b307393c560798f149ed73dac7b653a3809204da9ccc0ff03cd39f623e8e7ca68f10149a352db8d324b6a9c8c73f05694e3e7948264a7071a8c15a5381897a175a860c0ed218201ba9bbc9710b414dd638c85d30bae104c9a3536f8e9a179c9b6c51f09894d5e38e859a935b4d5c4d685a513514dae5818b130b4e26da9abc5b30b5a2bea9a8c69b20594b06831858e8d8b4b04362868ca28f15548a3534f844a4d129a5c57b0b394d161ba813ea67f03d428290f6a45718149158626a6571d7c1fb4d37a12a34da98cc059183d3ffe2718ffe9ceb179c73a531380ca4d7c08d8036a4ff0b0493f53099d3e145c2cc52ff851209ec01451c581ea471297ec59123d9466e0c8817a9f37016c8cd450f8a1e3e6a97dc5031f350b6604382d901bd4bde284840108b9207e24384d5103d0a46148828d04021a3297ac5f3033e1e32976c11b1c494b6e307868ea58714ec2fe52b18d861a3a954c0ed00dd4a8614b8094a52318547a2526982de1c741cf47698a2207b43b4526789461a324b7c689098d258e104903a920303ac0e9914100d9116e22d896f1202494c4b1525d80d20194928c5770bce1682480c06b0cb22402923c06700ca1c6c1b7510ba21601ba919c7570e9d0d6e19183a706b548ae8b1820504ce0ad27a2c69d1e893fae2818feaa1f30b1487c52258eb24d5a75dc6971d75484e0568e5ca0331aa480c4f7b8d4a3dea7fec0e71ff9214e34d885285c71d541715201882249728e7c0e3239d47fe07e81e48ed318e43b48f8c9cff121401f806c904305347f5847f2142208400a80051cfd0c2e98483e085f70c2c17d80dea3d3015c85d813285c70b8c3a651c7809201da8b6c6db0e9d456602b844ca21313447c15105820e45527a6c74f05ba043c1d0811f02f50f7e17683de8d971b2c7a650e987e6433e16b91a2a0c30f1c1e280dea087028495050418f7e19223ded0051f3e3b2c3de8fcea00f020c04484fa9fe7021404485d69fd33fd429784f29fcb051c2ce8bef0b353e4e0a3836e97a72c1495940b381ee) (ReplayFast.packedGroup 6 0x18e403d80810022211c76590290ed2193c32984750aba40bc8d5901f00a61014273844e9cdf18e47ca91170ede207400494931cdd207631c8f950f821fc440e8e6f84c239aa5cdc5cd21292bfe16e86891e551d963b28aff090211f423c8e708ecb1d945cd8487090639da5cdd047091239ba3b2c76520912e667549022972b04ac0928890970f16945c34b8f8b6643925c3c567249a53642e04b578b5e1cda4e4d3371efd0c5618a89c8968f179c93b92a711d52ca62d792a4862b0c545cd920b170d1946a7b81fc862b19b45ab8b87062a2d1c3288b990a7e4d044e446518cc62e3c3368b570ca22e543018b290c49548e2c1870b0c4954868358028aa3f055c93a493d8a7e1b8c49e85f8aa370de45b84315862a2e1c866951e862b0c5439b8b9aa9ff0c440ee83f896e31d64a7f43158cda1d74390831516ae26d45b8858b16521e1c5c74b65a54e166218ac759170e0c545cc8b650a7617e42ed874d0d931ab499d43b18e460ec218ac6c906292ca620b842307c62dc2364d51b0e62437c3958b9516521b24474551b970e546c5ab86672a3f2e6c2d989c8aa3b0f0c1f9551b970e16c44e45051839e169c2fd42418482080a546d33106620f2c5464e7982b2170a61cc6a91e7120662358c388ecf1c8c7ef435b874e45d41ad881920b91d9673c90508def1a9c182928886431a9425c843509f5083e28d86f6802f07b402f829f008201ec3dc80170ece1d94190820eaa330dac0a555178bd61b5452b55158bd205a2775c6cf1d021a5434e87be9d17047419d4e899dd63a247455513a87a1032a88c59d022627e2a87c28b040554361be8f70aa0b1d74a82550b9eaa3bd40a68e54aa13099416fc2df0485541e1d390d2aa0b0e048435503838e4372a80c603104d45761e1915ca9ff0fd43a854f78ade163c02b844f0812100c2cc859d037a496c7b44b1f86522c7aa79c3c107ea48b2a48c69929212bf657e94f329ee51c2a5ad0210d1e0e94a5a53f58eb24fd2a7ec529094253ee20b883ca9eb1ab437094f4a9ef169ca7b54f98bce15dc7a854f78cda269257ed4f315c619b4581865915f953d60468752a9e7168c2d889a89edb010c2158f6d012d4caea5087192701335e181932a86a711641a94825904a329c2108cd6a9e305340a78e329043140c41046f583360752377c6f50dde1d0aa77d4af0c3e43140108130a9db4184a3786ca90531d744144efb8db21d321fac75907ea0fcc867874e975b01a45d64eeb81163a24775829f1df553ae0108031026553a616f9002a9cf2d4ca72cb4b084a2d32a71c129024622423c9c0570f2553861a59166a9bf1b0c4745137a26e1d42a6ec1bb05be0f52a6dd17b27c6052aa6cc4d10bf1535e2439141a5ea4504a3f54d588f63a82a69d4930a063be2a68c04f03293a8675092f6a99f09b49b054cd884a162254dc1191535532e1c19038a9931a8c79c54c790ba08a4a5454c5822a05eaa61c0f92983013c05854bf8e4e2c9c38f54bd8d8648ca3fcc693057214843fc52438d36490a149c035051a0a4c16e925ea9771874a5054b98d3a0a0c15c4a618d46087c53042578d8e095aa5bc0552689345e39b87291a2e196465593e78b6a4f9aa5ac267071d52ce10e93daa9631aa415d515d86524d141ba915d07e552be01980230261501e58d8b130a762bdaa01d403280d4676044851f23391e8e16287a29cf32bfc2428e78a95b1854307866e9c8704248424e3b9c76390a9f5c56f27d552ae35786e2a9531a9c31a54a78ebe405aa52c6ad25b5023e01e808e8adb105c2b654a38d3a0a0c34954a1897a1f62a4fc0c523ca041c98c84f8a93b1a6c3548028815f03f405752dd835a045496e549b8a0a06ac40a519b822a466a3b9c0f30ee5526604180a91e21525e25b869b1d01178e2fa85e2a92b00fc24293888dd71bc437542f3852e0bcaa49c47f271146ae2818477235552463078634a91f19041b192630dba19bc20786990c6939ce2018e72a91b1a7415d446588021192a45c19f23a545560849154a913295c85f54878d124f52119c35504655216343871ea0ff067c83f42d18a0e0b4489954838a86133c83e94818b76177a8aac2d722a951fe075815300d9397e23b8e5ea2030d5493746f78dee15823c5d1ed052908de0778f9a828b041488040138a020ffc257400f85c2149436e400d834e01741aa800d22661e2c8a18013046d0036006800f02893fee3708ffaa0ff141483f547d8dc20bcaa3dc19d05862052893cfe7224d4e26077806e90231444231480381ea0b3c23f80068f372044401454781ea141c37085470f360bca739c48f24c52bfe57f8e7308fe413257fc47708f63a0a473c8e715fe4e24a3cc5b50b5e287aa3bc34d00aa04caa3ac5ad0b6633e289ecc270b4e30d2772c6a3061250ba721cf671c8605447724eed9b92370c26b8d709d1b03ac89e4e899d120a7414c8e8c9d133a2414d8eeca8e735641ec8d5ca8e326b49b5546f8eae4f8aa36c5cb1a8151ae28185f708fa1522a34c19328cd483e071920ea8cf013c09c541780a61c8c3929416a8cb015c09c5417880a505aa31d44505710d5e07784890a920d5c036540980a65022a30c17524f5517e1d181b7073951765ff84c5287a1c7aa2dc71f072a1a4aa2cc20520dd515e08f8178a8ab040c8e3545396a2458460854518c12)))) (q (q (ReplayFast.packedGroup 6 0x1ac0348063110e12844bc865929f62602443c66500d521fe332865912f22604058837f00ce018c476826480d74824035484f8d423ce2035c06b125520de3ac83f880d701ac94a883722ca23ca422d01500511be635094a68b0f38ac69d81511d11035688b876f2551034e2dd84c4816301ac06b80c5016221fc2c3890d01aa15840694587816219b432c8981108a23748b885db2412116ca01939a81ab195c32c891281a71be4058825f01ae035406980c500d2019439785870b3a15dcac790f30cb2213c41b458780d601a4031890d0942105c03480652412167449d94030aca161a43fc0b100d6194c335890c909f034c06281e708b602c403588dd039e213c2d985a71251213e03480631cb239247bc8f7d1ec2142493f40b1a4a61be44439247109e19ac12f898d01623b4443f40b1a4a6491c443866b0df2096412f923f12f2263492780b12412231a058c0c5003602c4458948d1311493e012801b11323afc09952478cda221a458c06900c61abca7e86e2910f494c37c806b12560e0c1be88b11142221a91fd2530cca198c4954ed191ba019403182ed1c7248f2483c3a71da2417247bc6af0629231e9278899815a52c237cc8f70df248fa418d253118520b692988988df323dc37c884f08b6231c47b883100ca019c923927d17d220b2418c5a511ee419441848c78df201a40338065120e167493e88c6920f24d422d48fd8e3a167247bc8f701a603140f348f780ca018c71d48f3a4ba23f237cc6570cc619a43aa866d0e420354062806700c601ac48689070c0623b413283190c4a41ac90486f891db081481d46f991e61be447b48e18d46405a46ec8dd0cda23b422d9209126a2382ac7c06900ce563630a86cf0c91562e39f868c9d27077474955898e3e0e6c9e454f387824d6ca795587a0c22dc2a15c2492855561666191f115d1560e346869305ba4f22ac0c2db275155fe1d28b70aafb1abcaafd55f0dc555ee35a85a0aaf354fc2ce557787a651baa76d4ed20c248caabac0292ae70f2ca5e54e789a6206a5b6c2b3291a07e25b0d4e716da107c5b055718e7a0fe2ab7c51d27c1522e52b83d48b93172428f8bfe8f3717d4a4546bf8a921e6c28382c50dc21afaab6c42509bd2f4e9d28bd2aad71c7c2bfc57f0afa00da791cc0119160e9c6204ee9827a066c77481a91e45152628386e10a9155a608283e9063149ce93994650c69553ea5185211e8938fe307954e9c6f313c54181cb197938d671b8e3f033638d28ebc15123ad559e14191eaaacb1efc87d836a92df14844b74925810e24927eac07d1fa9522e28080f329163d5aa2bc1b7072e515a87ac0ed00b60b1428890f4aac7038c0035561818e036c2b0555f89a219d2aaec3c10739208e411908ca7f3018c02493f886d30da416f555b8ae215fc0994ffb8a0e3feaaacc74f219e1d42851d0a322f1555e03f82bf226546ee0848560802340cc7cf902f204a00447e74afd95fa2bea7fcd0d723764bda1fac7591ff10dd649f83c306ea0fd2aaac28325b5554e05695518d5230daaa7c2212951553630e8202aa97458453855498cc63452aa1c53f29552be6aa4954315f22daaaa4c9bb1386168c4df554782b25362aa2c4231079550e2d885a7169955062b3815921aa16142f990dcaa7f100c1af8472a44f022c91351299ffa44a43f7553d8806163aa9dc48f07c554e625195378d9e3a02a9ac1b127c554ce58280370c3a3da2a98c6cf0cdd4f3e00e93ceaa5b1804a96552f8c1a52a2a96c417295154ae20b8205295154a629084c4aa4f020c15955259a2e1cca411cbef10455376a6e87ac9fbb01643198fdcaa43124c93142138426087c01b47d381e20bc43e981d8a9bb44948bc43638c7e0d8aa6dd0dd19ed53661d38faca18f515c8638178a8d734fc2d38d12a7bb15dc2f3946aa7af4f749eb42c9859a0b247db529b9a7e4a6c55454d7932e29cc0e78a7ca98715dca35cf5d27ef399c2cd53dd9d2a17429ebc5770bce49d43a8871f036e515a475c5770bce224c93a88eb1cce168449c86cf254d4efe3618892a7531c5c38e878a86bf17b41af53838d9e202a66dc53f0a72336a231c19908c53bae30a8eeaa6833bdca9053378226536a958c03f29ad08ce1668232a4c303cca35523781ce4efa746c19b1d19471603f93dca34b141c8e246c58d2e1b125ebc03117ad057e0d1815ea1af142491b50c389a2004a107c109041d41263af94c89cbf140c72f50478d52405a323c36929b9003e323800ea0530de49fb502381c64ea27ffc30d27053e5601d93d69f1314547ff4f4d8d2e4ac216cc06705b131a63518c689d53064ca6146c18d2e1b0273bc56f1d7505fe0da817e9ce30f347a645e58aee179217ec6a305f92f5e00f8bd69b3f054c6cf4be98e4e2fa2737c333262d247e04f9260903b1a343498525123d157602a90d68a8f058c3a9446381ca3e22179c131026a015c815423185364f32008c1ed1f1a1f043f886390a2208c4765801108ea118a118c1ed1f1a445c3b78041292639ac00b8261200900460f68f8d0f821fc431c91ab203e450c3e882cf040a08c4008902909ce39bc802826501ea1b841798046802307b47c687c10fe218e48d5901f00a600448a187d1100a0b3c2888401234a2074735900501ee03d487c8547214e430c0e28f66802307b47c687c10fe2) (q (ReplayFast.packedGroup 6 0x47f465b4071884a20f44a68cc8804b00941ad8071191a238c64786838ace1efa038c35b004a238c34a8071127631146508ca302ae02141c2801b20760814341957f072124ee0388ca1004a0d6c4718ca3194e327434a875502ae29fc5718989263e1c3c356893b0e9d01c61ad90cd00e2109434a802506b6238c3aa815712ce20f46264967884a20f4a6c8955177901c634a802506b6055c6568b351db2128c038493b874a0e4234ac02506b6238c34a8c0a91c71c849f28615024206e4895871e86b70094338866f0c6e2a0449d896711c6326c64c8c4306b62eca471c967004a19bc49d8a810c6e19c44718ca7195231145da835b8e560d6a4b3cc0d11c6302a49dc6cf0c2a08fc324907d0d1a25e44c0869d036e0f444b348e3804a19bc49d88e3196a209c3828b699efe32aa471c15711c52a0636786150eb2295c3a781bf024231cc89580330e3e4db43a0868c9277055c65688e38d9e185486a85db1db220ec251958a8d070c6c18f834d1699018e4718826804b018c38a893b0eaa1f2434193e50d9e54dc4bc8981004a1a7497e87ca8d07018c49d85650d061efe3aa87be8d0724ec03187550aca1a0c64e8ca71942328c53f8ae3131243346224989907a4edc26885be8d0724ec341806312761d543e48695131201c46254989a19a24ea038ccc5150201c434e8ae88d2b304c34a8c0c9277018c38c866f0d9e24eca9b8eeb0e7e19242c8883a92771c645ff907d0b92037406d86490ea608fca4547c997fe17243e44937837644da3dfcc93192a180c94b8b4b0f5625545d94695884a2632038ccc515022ba403882a78d5a4cec65b407190de1a4434683a504ce1c6c29994cb16a5018e03884a3054e1c843aa865700c6323c64685670e8619f497085db0b8116fe98f89410b81018e00d9363098a104c3aa8721011216fc6538a7f15c61d0c33e886f25c20e942ed8695188a23a4830945d07020c4464f83f90a76018a34ad175194d16fe2df8683884a1d5453f8e2a8b7f4d8c26284130eaa1c846628a7f15d22a0462587430cfa5414474945c854f01c483e82a71936323422d87290e5632545d986150d9e08fc324445b9efe3242153c07120fa19bc22d86cf0c2a192411f86830c6e19c41538c0d194e32a45da83230e560d6ca5a8c4488b7185483e86cf0c9208fc22d936d006627e2153c6150d9e1924125823f2856128c3df82a7084a13740458b6c854f331c5dd9203196d01c649b898113121d5453f807119322b8464a82a7219a310a153cc93263e40ec356820504121a547408b4a80e326043aa8a7f127626043388b691cb230346538ae3054e311400d8ca311f640ec1028209070a2d341a6837506360cb45b88bb5074a0b7c396839100e216fc44d42a79302328c17693b7107a135c153931f040a08243568b4d0d2a3a061c1871b069939662128e2ba57620f4575923516a92da65748cc515022cd6625950516a6228486c8bba95034edc29d8cb694ff1c843b4498d907a30524c4c9370cde260630a86cf0d2924de49b89810e421d54437867f0e85260649b866f12f31b3c9a69536927732b464e8caf040e20f249bc267074a24dc49d87210eaa4ef434e90172a6e25e46478c0b166a2d2a4bcc979195a260464e497992f226046068b3516992606212883d182a14cc5aa497998262cd45a9493b85b624ec14681ff0cde4c5c3a0953692771a7449d869d0e861d1ca56868c926f0b6c49b87410d3a4f2249bc2db126e0a3414881ff0d9e5214390866e926f24dc4bac7210eaa1d0a49bc93712771c4ca98868c926f0a041d282670e861d1c3468e810c3624ec49b8a7b14fe29e4a808a80927724ec2998945981a304449a8c1a92772d6c93690df16a924de04380268de3183c39192430de23bda04fc09f09f124ae14192cb294524a693489b292271c744d9490d99fa03ec18c48fd91fa0e649c048fd8d3612f43a5869091bb3d444ba871911b923ce3aa908716624f942bb92770b363fd48a885d491bb12f4a5093c50ba915ae654856b198d233e3ab93be918f29541048a7e9187116438f48c186720cac09848b19fe24dd422cc01b08b12256367929090ef006c43b48878036085442d861b2ad521fe30d936c90d7099ca52483b8d9e1d32418c87d182920b62f38b308ed31a743a141698eaa05a489b473b8bce166a386c27f015a1c3420384111cb91c3600d8119006d15063a8874d074a1ab41c7870d0ced116e30a86cf119e1a3a139c3e1038e163c53d40d78866163a062cea9032604c409a81190e7502c61cc817c80cb010414e81ef012a45a41394027803604a45b440258c2a1a748208694803702c400d8385016247dc00dc02704aa006c904802500ca04da035c2cf2ac501a61fe842a80cf0ff43b44065816201a403288fd2161009e013802500364432013c02701ae031403385410cd63afc2af406788b602c4013852901ae0314033887f128a158448985a3112a07042ff406788b614a40338fd70bf1019e22d85b30b4a20ea031c1c10bf9009e013888700d602c4034806700c6128420b837f04ca081441692090cca116c7bf862b126d20b67f6872b0e5219644614027910e01ac01386591059009e443806b1162009c05890290cb220c2013c0b1004e0de4435866527d22302013c06700c6006c01382650cca08ba458d21f110f) (ReplayFast.packedGroup 6 0x179c73a887d1fea16620aec5770bce2d9473a40b985b600940ae82a70722328405c889715c605a42538b4c82d3006c9a8875511f60e048ae863c81730e446538ca1054e057401285bb02d202e4652894d2436011432b8ca30d5e20cc78f86e2817312f434d9537194620f420b8563105a55842f580b91e9118f65b883c50c7920b634d84bd26aa158a1c8c15d219a0e4231ec7550aee179c756889324ea1b743209376872305741c883c7997a0f1c7b8439182ba3dc416d815d072245841c18b3c87230574012863d072119561768e2e8c7b0a9c3e4815c878f2844694838316b105a63aa87210aee179ca7c8ead112605a41718b310dba190431e957a87230e441d2882c872345d457383dd039e2692153c0250bce0a9c0ae802506a215dc97087550e424f5a1a8c57716620f1c49f92e11a3239d4816814b0cfa4a9c2d042a7854e0d446538825197a28442d3858a86a300942f3815d25c21ab41a88c8d2676327a1a8c2a7004a057497086ad16620e941a888f30dc60e4429d85f707ba310a1c8c655129a32ea1a8c2a707220d446214391804a0b6c0ae82a716620e948ba839115c200942bb82db02ba0e4497086ad0eaa1c842e8874309461a7487f8c9687232cc41d284250b06159438792eb07210a9e0ae80250bce324c66282a725c1057616d802502ba20c41ba85e711ce32a42bb94f924ea174466681570946181433a86ad0ea60e941c8870f0b0923163568b3690a70bb4a598ae6906314f40ae8831199e20948708ba4906300941ba8c9b0ad632fc40b8495894639d20aec15d19410b6e16d866912890b6e4a28c0d1826009460c82db1062302c24a8b2f112e2b2c10492f10c56305c20b856310a6545c9a948978d5240b224acc0d1062302c3aa9017208e1a6c24a483198220d6c2d389de86b721644a0933a85b730644a28c0d004a300c16d8c1110620d6c59748319a52277a1adc755208e2b2c44b931e85b7304c4a28c0d1816109432b898c84e310944628f7e82b7179c49f4025804a19a413840258036009413886a111a2056c1ad8c0d11f63284571827729da155418b92650d5a1b0ca208ca482b72344138802510620b6c473835b193a30346508ca914f625440ad88e3a89239e216dc6a105b642aa0adce790bb6437c43e8bbd02b63322468c02504e21a843ab835b194232a44688ae327d2405c5a648d1804a09c41ad8c0d188a20c453d8c9f289e3272362c87d248a2bac66486ad28810b6e00d83b50d861a843ab8713061252f43a68f4d0d8a1c0c0df82db233d20c63ab83091132142c0f9883110ff0a549ea82db0e9d20c600d875720d60c24726850b0e261a8436194bd0d8a09f438191470e991efe2ed887d21be31322eec737150917163508757202d16fe2fd85db21be20c2138c5c51ee217141c282708a674bbc4d24495982e2b2c0b98657182909c62e287550e42009424a8ca7194214cc5a6906b15c6082481d82708a6700943aa904715c64d0c62244958b8a00942ee92bb0f9214cc6568cb3188e2d3c5728209263e4bc43568cb10d361252299c533198a2bb44968b588a67159c29985bf0c172b4c4968b3c8b7f4d0c55688a10ace1d544aa87550e422c7430585bf04124bc4251903b177e2ef434d95368a67312c5748b530b7e4c7c18f84a30d5a21bc1d295850f7e14ca3e4c7550e4241aa3dfc2670d361a422eec7550e42304c95d8b2f20d62b2c32b82090bb91b0600d83c32a351a5646891f082b718140ad46838eb241aa305d06b1571177681d8c148b8b0d6c29ec3751951125682c862704ce1804347445b8d5202b415c4429a4561b92213c8c50e65106e90f8ac10e6d0576663815d0e6d0d6e1ad8cb516d224d468b435b86ea0d6a1c7cabd0e6d0dd6473873686b732fc7928a1280c70b6c14887c92779009603186690049081e24a887f1e99018e0128063191a194c64d8c950e52116a0adc3230e561c42038d2531945018e0318cad193a32d41038cab0b4a2722031c02502b6018c0388ca5195212a49298ca310fa176c91185c080e301c496c887d0bb633345c38cba842312a487f406380c600941ad8ca924a6328c43e86c121d608442ed84a3074a099c2e0870f071d0d6e012865302b61094413883d0e0a332c7bf8cb882b7018c0128ca1198e159c0ad8cc3095241a483985db10fa33043948609232e237a0adccc70ace056c660887d0d82176c25185c082b71ca40ad415da55a32da0adcf7f196d018e6098c1b181e30342128bab249900960318025191e323432b8682804b00940ad815d193a081c1ad415d82b6018c0ae92d9194e12a487f86af04e3195c651415d82b600940318ca5260e20f432b8cc882b7009403183751942330c65684a90ace331448489050eaa41a4839815b02ba176c97086ad0a8219d4138826f196e182c40b85dd1e0a4c8c21380e722250dd660b8c1325b23032031c0631936323449a8c9085f7006c1ba4063804a018c64e8c0d11f2329465388f5194212a420d8c451db643fc13686ad15c6295c2ed85c502b229ec00d875911f6295c81085ef0bda156417d906103ba02841fc82630215106e254894d1db643fc20d842904e209bc35686b10a7a1a5483485c50e1e176c59b83908d2b056c0ae91128a7b14f417786e886b725346584063804a0d6c212894d00c633321adccc7195a))) (q (ReplayFast.packedGroup 6 0x52cc1dc45358e6e307a1dcc73718850d4644391a0839b0e2439b89151222284c65f81c72462439474e90d1039a0f8429a86e10356326c16183510f1e2d6c3ed88a10771177616d85dc98c745846314cc598a232fc5428cb321a132ee17c830701bd32ce60d8c51074e2f0a611c6cf0ea50b6e61182db004a1d643929341004a308c16d8cb329ee4892659c3c10eb207740ed818d245a0e8400d874e996317b406f4ca7860a0fd2652c25905650b6e61190cd05b532663ac83e91815243e7b991091ef913c6278890f09a61344762490fa036135c76344f19d92409c26a901c85b700942b784f1004a308c16d8195193204b4092812b0e4a1d6434191b51942179c4498ead127e1d444b883c5291e168216dc025184632640ed81dd0e4a1d643a1869b0d06163c20b8ca50bda033416d890b129a243a066c3c3019a2b4a652c93f26f913c60128c23193215bc39287590e8613c42c74ca38bda3bea64ccc23004a15bc64c94f70b1e0f0c9e78b708cfb39d433e8892994331cc9f190ec993b31cc1fb4c23804a308c64e872500524114650856f0b1e04ac092843308b225e438f4ca180520094392856f1932163c092812b06623f9c6064c9d984600948228c9d26624cb40b5827f194215bc095858f086600da650cc2307960cc401290450e4a15bca7b836d0256163c7f39312993b308c0129045193a02b4a4e87250ade049409595110b1e100c4a8943e993b009464cc56f0b1e04ac7ec9510992f331c65b8c310e6d32364508bc29847308ca868c230cae323264ac0250eaa323e392906b0ca132360128c2318d31d541f1856f2a7e5442631cb51163a541c4dd4c4f9c723d82611cc23183e308c39b8c4d989a16cc7dc89ba989b3ee45a84c479f722d4a621d23d15dd308e0968024983f306c60cd16116b52f1e5ad892d15dd01c60388b5a961b2c348834b878dba1d4a1c8c73716b501c61048aee804b009403883c126b60e441c28bc6872300940388391170e0f049ad86c1124a1d64a37827706060fdc07c922d0bce303c81094bd04b231a4864897110f605ec2ce803324c52e1e1898b1f87824d6c3ac9339124b09dc5c343918722009403883c10eb248b49f185e7026a0f04a62927a854f0f041bf82a727ea4894a30831103c10e46012807107821d6491693e30bda0f043ac892507220fda492d35b06222c7a1c8c3c126b61d640ee82db81be45b433742a7878249ec1bf92dd244901c616d8669054e0b6c654865300e10a9e1c882a68037006c4924c158036561a2bfc01b0afd303e00d94f297a7006c5e94c0d803654ca2aec01b0ab9302e00d95588427006c109481d803620725e3c01b21d12e5600d8b9496e3006c5b8430180360c021a9c01b06a52f1600d94c6976b006c8ce4a9b80362a6a448c01b1121255e00d89569757006ca714ba5803652fa5d1c01b19ad095e00d8256970f006ca764b6d803652625b4c01b224d2d9600d9318969b006c8aa483f803620fa5a5c01b17892cde00d943a90bb006c42e4b3580364c42593c01b256d2c7e00d91c8960b006c9e94aed80364b02571c01b27b12b8600d93709167006c4594ad380364182562c01b22092b0600d93088d97006c3654abd8036433a551c01b1e21179600d85e49503006c60f4a7b803634c2539c01b178d294e00d8b1e944b006c5294a0f80362b12501c01b164d272600d8b04931b006c55149898036289242dc01b10b525e600d935892cf006c9af495180364c724a2c01b1845232e00d88ca9283006c8dc493b8036468a48ec01b2271242600d891c8f43006c3d0430f80360c3a482c01b1da523ee00d8e9e91f3006c8de48f580363c02181c01b060508b600d822c91e7006c83c40df8036037a01bc01b006d234600d9062912f015c228488b9772222c65c4875839620c6049818a8a7b1d5c47043918cd20b6e01282db194e3114418853d14f631145028391026920c665380250a7a327c39087552682323429d8a05039e0f1a2b1c3a506364ae21c8c32b038e48f4a658ae285b70b6c62483910ac518f64508ba28ac729cc4f981c90b4e16142fd85650ace176c62392eb03090e4616d8c4f054e009462487210eaa4d0462189f30b4e0d6a16dc39105b604d21e3c5fd12821b8a16dc391054e009416d8cc5150632f471b8a110b4e0f1c2d3832b0eaa1c8495185fb0b0a055c2ed856507464b8438f904710e90f1e412858a85b70a9c01283c705b6158c50486551349158e0e3923d030a2b9c0ab93a121a10f1e1c882a7004a535c16d923d14950e4615383c7054e1c84012875526820e4441885630c7a3d8c4688425246a225c6318ae691a32d444dd9367277518f65a58ae104124bbc82c932f1765158e41882a70e4200943aa93410722158c6488b4b1a52280a2b1c0252a0223442b188f31a5218f2479d2d9062923461418895265a2ef44508b54912f10941ad924d195520c61538721004a0cac16d8029105a006c7258383237a08d2416c61b274918f696c8a0e8ac74b6465d43918e4200943aa9341198a32dc649853b2776282a1bac42514050b6e19594ca854f0b6c1538375197e239c54281cb030a47ec0ab838fa4ea32d21a8c1cb065648f457786a925ae0a0c133916319990b6e1c78c50854f0dd447380251ec647ec65a416988b23d1205cc5e706a1009601280b90aee) (q (ReplayFast.packedGroup 6 0x1afe07a86be93bf015401b49b5861a2c7a430c8610569269607c82b6932f52bc2df494b886e2516196853485e71c94179422d8af608b21c7c891071d24fe96d841912731b542624915956604ca488c5e71271242e2bd8fe48d9b0f443669232911b08949ed4227911a33fc2d98a26842f089c10b803691c7046479048cd8aee26ca463c6110c2614d2445c0c901ba157a434c1cb255d218697282b690af08b43088a529047184441148538aaa153406f452f8a5e13d2422d0c515651f6e3568e848f7f0ca4a3b878fa18a2b5239aca310b4a2882388c431141d0eee1dd894a8e0b15bc2d046ef8aee5452148c2910d211b6e468871e8db33aec01b46d38a9e155c06f46c584fe0ad231ec04f0575177675d89448a6b04bc29a45bf9cee113c1f1456393923e4c0984535824e00da299c3cb10d114c6293883e87231b6c36c80de86a304ac50742ef87960d445464207865642c410a8223040e1c9c54d838f12ae2eac30a812705dd0e3e54d871e868715e44ab42ef865642c411190b904e70454099420786560dfc81c41cd8c2a3da20c4c9710b35024e36886d301bd023e19881b9073d01c6545837280c71d5c361869700c652f2012c0710cd201c43ab8025011e073410383c1261a326c1398aef0ac62a1404994bd2192055c0c442a7878224fc15388e885b70c5c8654207839a09cc5778c1b198e023c0388757004a1c9442790151936333410386c51785081e13683230726055c793838e839b023c0388757004a1c940e683c105de182c103893f11d24b9c153d3fd2079081e04781cd00e20f0487582ef05b60a9c929863d040d0a9e038808f004a07343ab860b054d0b6e0478cb705b614c45a942db85b641dc50542ef80e2023c0e683c1205243ac90f8207a4a62ef20e6c08f0d8a023c1038535039a0d0c0c080710eae0094427839105de1cac4758cab0e6a281a177c7570e4a2ee44e785b3202a439486f82ee872330444ef85b3039216fa1a1c071209200920e6c071040e1d5c01281cd299217741c8834320ee14ca2eec75729922e7c58e84a71571073601281cd025a177483245358a6a023c362c07111d20f0c3ab80250e4a1bbc8af41cd811e009409681cc8c7b2d549778aea86870c8c1a14535804a01c43ab82070a6a09cc90f863c86872b9c1a18b508c7b1c9455c9015109e2efc7938bb28a6b081c0478071119a14d4a6f8c1705f62cbc9789029159514d690f8b9e840f304c103863d16a514c629a85308c7b09cc574831f00e21d5c01287250e8640543508cc3192609b4773958502ae0e948758cc10e52237c30484a309521c449b98cac840f023c16d872b0a6a1cc2047c08f040e284a305d4c90ac71c944224391965e24b4565427380e21d5ca648024840f081c0478071004a09cc98589a484e726ec9f48a0a840f081c038808f13e628248689253074a43ac5064207811e00940968996811f01c4012808f040e09cc6288cbf0722158c5ad4391838e1c94195856f26160f741d293492465081e047827318a2071c0c080710eae00941038c1b21ba32d2139c08f00e209cc62481c90b661efc2fd427380e21d5c04781c707ba0e9492990eb0ea232e42ed8b8e840f213c475408f811e081c01280710eae53241398535243e2f1a139c02500e21d5ca64827320ca2bbc9778b5a84e741946634207804a01c43ab94c9040e14d45e385b324a6222ca294207804a01c410387572992182c139892d07210bbe2ed86c484e72ad4573420780e21d5c6258ab5196d023e012812d04e5018e031820680e3009404789b500e10b6e48582fb1775073642b82fb14c901c60e6808f004a0bbc16d863d16b622841a28bc3205201c231ec7330e0a1c1c3958625082e40ac3c787db0c7a48b42ed88532666170a429cfb916391f6e47187da8f1f3ee45a7463d9f722cba16dc2ef0c7a0b6c60d808f122e0bec5e1878f074a0dfc047891716e11e3e7d6815702b20e3a31ec08f039a1cdc39987050e56189c1029345139e16cc5dc42db811e0b6c15343c79fb61d3a177c2db04e72a142ee8736839b331c623808f12160bec5dd8a0b20ee32da047c08f039a3dc41398b3d06fa18f2139d2bb039b1e3c047c08f1ee207341c18b5911420df45e041cd811e3dc416d82ef078e07341be8c9504e6273c299c533137509ce0e3923d04e50f1e53e94d7257629543aa80250e4a0f1c59f853b118e29e48358a4a85df0e0c1be8b5311422eea139cadb1559073695d808f87720b6c139808f192e0bbc0e68c4d14262d6c65f8563a1a60d042b192a285df09cc1958025192e1c942b7871f0c0215bc430408f83c62a0ca6b85dd1ece19bc12c824d04be098c31b8f531eb63d8472482c103da0bbc047427384e6300c42991611679214e95d82730f1f27cc628920b18910bce2b7895684e709cc7b8837d10a609cc16d80250e4a195c488878f0ae240ac1798ab3022a4e9c9c094ee9223318c5354853a57609ca3c7c78f0fb60e9ca6c83dd02b2071c50347dba2c22c723c7cb2f11422e7a139c2730773333c65e920b142109ce16d8025077215bc29a85dd04e6306c5098cc5038e48f457794b3183109ce2c0921f0e661c1431284172056313413989df1412513c50342738b6609cc4298bb88bbb2a144cb85b314f914d66638c31196d0ee616d85dd0e6e14d45098cc5038e) (ReplayFast.packedGroup 6 0x38dc33745259e3e0bec1bf8f27022211bc30b82ff062211c406f8207060a156439382550c9e18fc292834d0896009438e93c911ce202c59792a7155e4154826900120a619cc744480b901617a62f494c28c2f185c4a28f689e4f0bec7d6855906fe193c2258f269f5b044430b8a0d1ed13c7e17d89b193623c7c112866e9e3f0dfc1a68265065a3c7a4d8c1110e4e26c402a8349042a2a6c7be49b186fe0d34132871d0c8626c441b4f1f85be3c7c12142fb86260bea7d0d1210b3d2eb602b8bac9f3350a44924c039f2a1ddc3ea82f5246e3ef24abc03f18050bee3af837f07e60fe40d881e101860bec3af837f07e60fe40d881e1018644847cc805723d215bc093951112ae55e27ccc75f06fe0fe4854908b07c60ec40128765026621e2750cf99201a402c751803d1d413a1e27695611d0d3dfe393812302520d1c42e871e9a6f42cc4fc80331a6d19e633c803309953df684e9510845b1c9c38f93a504593de669191fb1a11328e30a838e819b328c0664c9189a232421c7d2b3071d2c3e7fa8efd111128de51b8b0e961b1c6430883c9161a54427b3c0db220d3d6e0198450929f253c58c4ea39cc2404423f900a9d233a44a788ea29ea700a414588d29ea3333c64d853b197d3d26427844e9cd715cc29a4e659cca39aa769ced31ca93d0e72580789e4f1bf40124f1f9d0a0fc2789cfcf02a23bd271ccfe31c713c4611b8f9b01c63b22780c75d0cae2e62775d49115021062557d05719de344c5578d3e9cd740947a18e6a9da73f2423f8fcc9da30b741464ec78d1e1a44044845887030e043ae83f89d8b015c48a4e9f9ca63ec423f8fa881cb03948874e899a22107c67641338066008c0994e85819203640f04e818d4a10d47d04e7d8a2e46ea4a7cb03129e2c5272cc0eb03b12e66a8483f28dfb2e6472c86fd1cd12bae575858f0866049c4a288769ccb39f4734847d1cc939f62408f129c6f2bac71b858e802f07b400b91d88c2f185c30c85349c7338e480f4e79951e28a46988d009ce309b45814e6d953e30ec5fc92171a45398e29b8cee9cb3464c23b8e629c9b041c2af4e4985ae1b7271cce6b08f6409271bc63312960d32715cfef04522f22698c53f1865345e42e89c91ed129d653a815918e1224688e889116950b4e44c845b05a61e2a0b6ce7524ea12e40b68036952f2264285923b1d3607cc0438059080a2d945518d19152d1bbe7b186ee99ff0b843a74cd7a43e274439b4ccb874a53d2664c5770e75331e0b79374998b021c04182b899871a8c043808328c60ada660c2e5251132f69ea8c4b0e9d32e6077806c996f0c043814cb18186033c18c4cad866e09fc5dcc3a328be5312362c0350612084c35186c4939f1cdc90f89d1243e2ee439b87330e52276458e8a55139d2ee639b921f13a21cdc90f85b50b662ee452a925317d532ae4df85a51385315e23789f894f304ac53c4ad99ef604ac092921910b90ebe53a8ad9075e315a64bd23b15023a6a64ac2c3267d21164228132992749dc7fa8e7492331d5c48c4c79941a119c5014c638bde32c2560c3090d462b024c9d2f313252b0615a82bb01824e3a4fdcf7b2432231a4cec99d206e27ec63c482381ba2b0240fc0e3103d05c601581708793183441142db8d420b6a047c3c9011d081e72582068cfb1cfc33e40cd878203322a4c0f50a9108c60718230859b14141664bc581e62f12590c0f316412086075882091c7163447140b1836e02c262dc75922b9313616a956897af00cc5eb4c4b872a5602624c39927f91fe63fc868e988f028ca4f4b3581862cd2621c5bb209530c602d910a983f00cc9004c198076473a292c525291d305e1628ffa91674d6c4594ac181a22b02609c0d91ce1207e021881e971b107c5c64c0388fe534a5f9c03f29a92f562bb93f28ee703c4a3d45e3833e1dca166c19f0bc50036166800c966f4d6c59b42cf8d3a50da003c2cf000d2f162818e7c9643067c9ef4ae1946e2c8254ac269178929ce9ad8ae094b329cc4f949ab88b626ac90948c58bb623124ceca75133a073c54a4993932629625e8c53920bd2f2602b8ee0978f1aa40529292831315dc2f3818924e92f060118bbf8156015c61b4bbd8476080a5ddc6a9043a40e41968bbb1dc202ac5d9c2bb17660ae25ddc45b11322ece17c8294973f3f9c5c7c05708a52856211842114292cbe3278b2e96b31c7c7f3858d22b12d4e32c80248db7224436d485b86520ddc11f836f0e4e051c105885a92af1c9c5d68956967b11bc5064b2f8cb22c7e0128737163b16bc9f343ad8c021c6c1d6862692130f3c1e6890895d70dfc38e85750ae621da574d02115cf17b456949d58476275256dc46b2a21275613f820293a327542d285b313a11b2e2ed85f88aaf153c2ab856f0d952b5616090c0959717bc3a64ab98e561ca45f94aad82ea29f42ea871d1a9529f60ba85d682e300cc00f8ae112ce09ec0b880de8d971b2c06f8e6d0bde166a4c4c277124a031c0ee89888d971d5c9f186cb24651bbe37785e7226d1cc639887070e561ca49c38a7d17912a0e1e7946e94fb4c145f94a79824a21724eac9d50b5a2f42535cbeb0b4a2f5239ad4750e6929960db813a94ab11ac4b9c56f2a211a7e34f872312e5294e47c89f294971bbc2bb8d1918b528462bc89f8941b1c74503c32f13f127ce1a681291405)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85411189611dd62fac5a3878f05de0924313836b133a0e941d749618c4e25821d7c3dd180a29d41d74961908616cc4b04beb86522fac019853488e32cbc2384ff387a208f41b54feda7b6106a7f1c4090c3d3f6675f866e97d711647b448a9905a22a258fd35d25a639d20b6d21102d92ae61a680730e4e411444342ef846a392c194872705dd29ae38c8ff294232ae439949d980e64114508495787fa255a20dca6b0e5e19644ec841a94d7276439b87330e521cac53549d993b2295458f49d98e6e1ccc90f872917d616cc4ec4fd7a77a1d3a7dec377139d233e2b787271d760d1c09388c280c71d5c36188cf00c53ec63ab86c300c7018c3a64fad849a19227b3c7271ea31d5c80a4f43905a009a793c1cf038e2a6278fc66b11cd3c0642d8c97039e2a62779d1fb0b16109466e4eeb8ade035c29a420197720804627d30f189e5312735c127025e39ac4614c979402216c53b4c4f81b20a3ca2f484b9096313c64b8a129da326dc46a8b129d2328046278ade9d13333464d84a919693a060e3923c9cf332240b98ade9ce32c5498f8c82882b14bc20a4e6d990e540462f49d58c32275271bcd111606309c5ed903518d933f694d83dc99e3071c528431982120c6211dce4b004e185411d4cdf9fea46b43464cd38d3a50ba11dc23b2a1d024e1958e4b0c2a08748378f4505060c1ca2f809299472a7c74c8c82989f3a44779829f189d325e520842314512126424899e955f072c51c4a05955e25148264375940a0dd45054c7b948e2534520431999fa0c6262dcc3b04da2c5262bd1df09f530564738bb71cf12bae98a8319021213f2560cac118392b9e0b7857d0986175a560cc5f179a2bdc81a8cec947b25346a349b18ca626c251acd111ce2309a4d8c21d0cd62b02217c2252921083e01a8033081210bc4d8821d192e083c44c4a1194a60a4e30d82930bc928366808d130a7633624c4d435056925164a289891a11281e67b8159151d280e4a289f3a07646046a349b18d361f64768868c9313107c2118ce6928b10842118cd891e7415c7a848e1a9221a64540958290b707240e38c7c875b036406383ac909328e40e58a00906f13c4414ca87183a3374a818c5e90171c744a5858e8df31c9c8e38f2902020324114429188e63bf47fa80dd05211a164b89185073d0eb618c941480e71d648ae80728693486c81d8d4682231c9c4994073822201cc1a482150446089403c8727075a00dc501857b0e3e196486243ad80f20dfe019846714210d7636a835c86930dfc0888b71074a303c39380790eb219b40398215044a088c30b834914ca1be43428915075a39b2342c7270bce224c2bf85d509861a143e5ca030e3d1cc681d8d348df30dfc03c811100e6303c5b882150446185c10e87cb0e4e1be43988ca308e311c439b47318e361794501434986fe04443938a53069220b237cc72700f204440398225042a088c30b86f9194611c439846f980e6088c03c811118f1185e393853518f220b22f4c5672999179625d87d886870d0c6764579a0762902297ca431a1a169c69c4525a8d62922238d2532805105668691fb1a4d0e066778d451a925404689435f884a344a17fcd131a5a29247928d3e80e701e41bf834d268a044417f807318f10d0e6888d472a02350a17fc07906fe0d349a28111065a0bfc132865905be2dc217fc37f268a01e41a6811106221c745b89185182a11a42f685a0845b124c506407986fe01e2114c2b305761a743c5407980f2429c130883680f3316c03c420781da2fca03cc07906fe081c17f822d0452048c7f7826911e628d44f942ff8ebe2382116c111040e01e41bf8a53043a0c1401a80330af21492103c20727563d0c03c837f040e296401a88f3045a0bec17f82250eb22e6217fc079040e3d0c0ed912103ba0bfc87780df26ae148c506422d86fe20dc7a1807906fe081c52c803519e218440118033045a0bfc188825521de3a045068bad254e18d42f2873f18f622fa17dc03318ad08b677583490459081e1bf8079040e3d0c4c4420780f20dfc103812902463d0c8fb87270cde0d0c5294207865e1c7417d8f4300f20dfc52982070eba0e041f981dd22420d7c5d6847086bf1d7438d871d182a4d8c1af84148a4b3c0413289f90c8619ba17dc25505f511b667c841f19bd0bee189837f00f23d0c4f9831108da0bea27ac4210846334a17dc37f00f20d347a189f302460bec188871d193220a48c2847195ce168217dc71d040f27e4237866e80f30dfc8fb8079065252dc9a282fb06fe081c3af884f03d22122103c20700f2223433742078ca601e417d934f268a081442d80830112030c068856109ea105c597862b12f501e603c86f905f501e64d882fb0a4a185c73e8079040e11c203cc01d01060224725807909ea09a48a744719fea0bfc182931508e20894111914f09ea558482d44719fea0dfc1a6880b175a14ba103c61708e246ec30b847106fe0bfc188830501be4c5451e820705f6185c393871d0e362eb49e484f50c8217a489846178222185a405c37f1d0219ba30bc617042a088c54d95108c2f0dfc506834c8a4b0bec1bf811115d50bee62d95051e3e149417d861704aa0dfc1a6871d1dc2008c5f784731ece166a236c46d18290bee2928f1f02220bec1bf82550cde0d344798a068c2f149417d837f0222) (q (ReplayFast.packedGroup 6 0x12823cbcc6321591cc69538a4a8af3286c5219501145114be54a8a4089df29a4538885b07c10806100896b079353ac62743839906280462f8c6d18ee25b463e436386c6073c3988d3887030f7476a8f2286c715e4521413b8aee179c93a93f3027606dc74a8752868739b417f42df919e0092108cbdb1a222c0c81a8c268407090c16f8cfe824328044db8a1b133e21d451c409187060ebc090834707920d8c0968129024614f43cb83810122290ca1694ab148d02460908383075e0ddc12c825f07920d8c29e8091032249d4041834700e604b409481230f2e0e043938b9f0cde39c4131824d155e50bc2f48343147a14bc72b86af09de12842338027040642342ed8ca318be084463b4ca38d5e20f437190ff141a13448288ce28bd3339c6a18d411a6a1abc99d409186ee0d1c1e48363070601cc09681290246096412f853d0f2e0ebc090809105761cfc3778aaf143628a452085e9145d2abe1c08267155e2a567408f788f2f1c9c3328797152928f61a18605129e51b4779957d19b10d8e1e4812104be09643938363147a197c351863d108928f609083c906c60964a75825f07060ebc039872719a62114027809105761cfc43f827b078e0e9451e8a1b1452291c96c8a40947b328c51e8c8918be4b646364e819a12169c69a4cd382420f241b1825906ee19948f48b0d29510d8e29e8127025e1c9c1a383770ade1c7c66983831ce219bc72b859d06c60f8a669c26910b92abe1a1894f22c61abca364a3d9e4e0f724a7c83d14790f26090825f04b20e0c1d783c90cbe1d5c3358025155e04b4225894511ce00a47d29009129e334c14c8ff6955f0f241bb865f0cd600943ab9337075e04841c1834704c6097c12c80730e4e02dc557894529d604cc30f871f0aca15dc6278cd31d82161c2c48a28955f1d5c99b856f12221c7c1008cd31d82161c55748cf958224c48e086051a8d0f26090837707060ebc0398ea31ce20f243328e8100520e0473c873b1daa073c4678ac09d030e0c7518377024239c41e48665075e0d1c039872729d604cc30f83810e3e39e42bb8c4f1cd939c6883917b0226058c06c80db170d0f261c1866f1d460d1c090824d04b21c9c738812902461e5c01483c918e61c7c9d28635006e3eec39f8cd29ce33a8c1d7812107060d1c131825f04b20ddc03980b729d6156447381e319923a446278e811ce23a0c7504ea386ee0d1c0908383075e01cc393812d024e04bc2b7871f1d4619bc759922f10b93a8e3328e79168e08047508ec11d461cea759c66f122221741008ec29d07415c7418f1b029a17fc76a8c7c9cf3322c6418e79190d3a0652489b71402286c5e88a129ce3333c5428e8115dd334e83890fb0e9d2abe5008a719472267c72990d0919f34d469e92d91a011cee4f889b713b6280481a8a468243097c3938121288e334c140873b068e3d0a39dc37704be0964090948d2982031c883804f119e556c39d48cf875e0964090825f07060ddca46906f00e6022c34e88cf031629dc6048c7718da550463e418b94d2062c7938aae94d329c496f8a68919f097c0909447119d325e53b8c0918ee325c86e4803940231dc6368f2518f904861bb834710061a14664812090070d1c09080730e4e200c0948123208a11649ae483190622b7a736cf4b19e1200e9ee8121849a096439381211c960cac401812902461164a878f429cd72bdc7388b16900704841958383075e01cc3938bb9051639ac0998e6d1ea20e0420a8e8710063a7a743caf71ce32c0ca808b149cd70cac72587271cd533c68ba8cf107b939b6217866522b1200e759905e8243093412c837707060ebc03987271f62200c1a3812d0252048c743882d18e6009c22c82030e3e04841c04c7380e64112090c56504ce39b435681211d3e3b5476f81c101160652090cc7302421d4a736cf8b0dc639c473694709f173a7c98f8585160539b67368a0c90071c9c1bb8fb107060ebc03988031d823a8476188cf1d3e3d868ba8f4b9e963b52750caa9188229247508c8a9e973c9c7294eeb8cfe3f5a74fce9f19053b7e7a58ad120ba2b2276ac3dd247a2b441d38ac89d87219442888db11e2540c4ad483194ee317c64b88309d832b7c56889b714a2540c5854eb3a85a3a8e793923c9d43540c6964e6da63e39b274fcc8718be54046364e878e4e10bc33287969cc305f40db81b90ea1394e4f883a713b533c667889b69c671b3ca0095370c2a1b3c126864920fa55bc2f38c232912174a612c22d09f9083e1408129004e497c25d820f2425301601b8a9b18492fae63c866e8c2f04bc30b866e897f12fc5eac6d50d192626167804f297124e634e89890d261a3c011893896b3400c3a643af875e52cc4e748038c1e10bc3328727068e2d621d7c3af111a273a3dacf611cc203ac750406ba9f2337c03587630e8a13e47d08e8680d7133c34684e110062f543da8fb31f16394c74f806b1f512f568098e6120163a8c7e18ec1000d200e76f8ec31c663b7476a88031d652cbe01e949292971c9c4a5858d0e3d238602b860f28724e2c85d8a9b11c129d6307869928721c9c52c8405080e560a535ceb709f51efe39387be933b103c2cc4961a6ba4b4c5ea478f94d651321a9c03709860d4a1d7cb2f075d106e24e858e875f106c7de8471025a1cdc19480730e4e3da43008fed040a) (ReplayFast.packedGroup 6 0x8944fd4091808e02443ab9047008e024405b821106523fccabb8277045a06dc3df865f012108b635087570d860ed44298cb6842302440398f6704220ebc32f866b147a38dc0128423129d084604881b79852011a048c0b70122011c354821120720874a5981b71dc22f240558c250cdd08469ee8210836f27ec715418b89d2320a048c047012206dc134818b29f208b20c5c269036e0ebc197820503150cbe9ed809086033054012426985c606de4468090831714bc81d841481234f7404883af00e60aba048c2e300e6011c1d782250cca27ec04840b7816e14f4023872704d2062ca7c8ead0aee49d42f390c7036e03645c3418b80e602dc02386a9043a0ddc1d7818a85c73f6402342698e4e02dc02386a9043a0ddc33289fb04d253ac5d98b0d015624520c5cc9709de062c16fc2e5257909a610e89fb0e4e10bc3078ec4816f096405b41218aee391205bc0470e4e3e5c05b826906ee011c1d78073055e53e40908e78855f0d0c64b4269816e01cc1bb8047075e3afc0128c290407048453b8a0118fa322c2d88d3082433a0c53840b7808e27ec3328377075e01cc32f8091a7ba239c1a18c6d23f631da023c0b70122011c19590391c96294c393882d0051011e09080b7012201cc02394b3043a40e416f871d065a09a433687550df2080c1329017055e0be41e383d523063d7a134c0b70122011c0949039025a52cc1d782690cca25b463c42698122011c81c832f0e3a0b7ca59866f1fde09a41d6404782421c9c02386630cd21d54499410b85c61b72023c121016e0ebc023888d025a4f6c10289f30cd602dc02393db040a0ebc096812101220ca4ab28727111a2e7c08888e71fee042c534404780e60ebc0908047040a089418089f30276280c51e4047824202dc04883af00e60d340948c73008e31e46698024808f19940398091016e0d3438d865f075e04b419681230252048439388e7146a324c31a873f04060d2465090a7008d0486048872702420b7c0314121816e02441c194b320721a740948e9702422fac197871d085e0eb65d689f8870702447b88382808f1d0c0238194870702dc039872707060ca49ed882d042a41140134383816e048c0948091075a0c041d780730aae0d3455c82050705155e1d78301012202dc1d68547025202dc039904518f10e0e1c1836386c60e022a3c44b004a15644738a04875b29d42174301825a02da16fd4b31361011e023909104c902de04880b7046a088c725821505be15fc112832b0e4e1c7c2f38301133a187a180c5e704460cac7258727257e221a16fc091016e08d410a8e4b04462a6c1959039189e2ee4393882d0e3e14d43408273073e1d0c3a48c04845b0ca439394eb12c104464a2856a816f4f7404880b720720cb4088822d0eae32f4772422d81223dc403983af016e52cc0888091042238ac33790390e361c7439388451d8a19e4750804f045a17a441b8578842340e4a5983af00e63dc40978ec310162faa088c0b70d3a3a5ca59809120721c6c10e8939018209f40398b59022204841d7832f065a1c7439381331d424fe413282e5060e318c2cd91852642151a090c755202d04461968cff1ee2185a05bc0730e4e04443ab827700c602dc2f385770ea229942ea92a723ba104c2d08be9126d02de088866b02220ebc39380630cd2084419480b70cbe2e7c0398a95004a25141d681e311ce04847938f728217280c01240b782220ebc39380630cd2235c32f8277012201cc05b81e304220ca47f995770602037c16f80250aae01d408542df84220ca47b4860100e60ebc08886690e4e018c32f8a9505be0eb664391c118bd0b7e4988ce3150e3074a278cdc842301cc1d781110cd21c9c031865f152a233c09dc66b0049044610887550cc604ec088421182760ebc16f83ad13e608149ed83af02760eb403982df155e39e41088ac1084a4f7441e8c5a875b19949ee8073075e04ec16f83ad0ab2078c473813323d204842658f27121e20a21d6cc5f18fa31b49558c508693080c1d68265226e17b472482790e9d0b7e1d7813b00e64f7416f8665152a39e43e593db040a0d223e5cec11ec23a8216fc3af02764f7446b82df06523da430088c7152a00944988cef19c633a4aa18cec85bf15649ee83af027601cc04887cb05be2a523e5c3af11ae15bc0398127025e21744a580b70cf220dc090413b8f96223472b866d075e39ac03983290e4e20c409088e102764d72470c2ff0a5e1054743860320be238450685a7104e338a735ce570cda1f2c3938329105a0ebc0398f6927ba18747354e5781221f2c4468e569cd73b0c29a48e19de639ac506905e8f971f2c4708e6d0cda01cc1d78e9f02423a0e79383809cdb1f2c04888e11caf3dc433748e18e4e089433288e1085d1f2e04883af00e61c9c2b793dd19fe3dc43378127025e5444761845908ce1f2a67fc60f085e50e44a54cd3919e28f251ac4170b1634446868a3526c2344a5acc7570d862d64a5e4ca39a5a47ec6894c5b987a2a94693954717f50d7e1af8cee93e72abc4f9903b28d92abe6a18d451a8229a49b04a9599ce350c61d8a9f1a4629a40ac8986947b28f46414a6998b6350a51ecbf91a8630ec81a8b1492db25244c2892f2a0225ea4b5c6930d1a1b5c8c548d79316219446d8883125e235c4ad4875927e101420c485b80ea))) (q (ReplayFast.packedGroup 6 0xcdc25f4381804e3ee41c044f599961b8a1c0c38104d213d439b453d847e187a29ac69723f10e0601383811f722d7c39b85b3137914be79790db20dd0e060138427082e0f8c7dc84270e660dbc3948659070113d64e285b3170513be50c8a21083e282a1baca1506e913a675d858f274e04c21b7c62106dd12fe30e950e88df00b4362446d8066242a120c619048111ae30d84be885f1c9477b42db8ebe0b6a20ac61b0bc9035e2b980d6881b009c8da43c981e641fa1e2c4cf18850a9e15392e6818b013c06243b591fa23721d7c61527050eb623d8e1a874f54dc4c087411dd50e3e303875087074e3418a438196c610945b743778ebe182a1b7c42100490d8e3c8845c86b313d4236434da87a3ada181c303144a0fca134c64f04d10d262f68cba868f22dc7f086ad24cd09a639b8665004e3ee4399872904d10d0e1e58b3715190cbe34685c90ea50cb622484371a2d0906199824086570e3c01b871d08de1682180ce770ade52bc7f2813085ff0f0c5b842fb8e462132177d36913850b8e3ac8f38859f0a2c50742af94f252a2155c10105750a261e094bc850f1a9c15d426996aa16bc5c2423b8bce48b2116c3c10eb2456c912422585061fe2111c2c307b21f4a10ec2cf00a652e210ac4a30d5a2222038c071073d084675b9212841f0284631412f9fce04ba105c02d005e187a101ca2f0952286a100cff51dfa1a420e6c597094106de3db8a8b0b35062e6738d230952350a099cc5f191212a463b412fa12e3912093c6d70daa037a091ce750bce1cc2090d1ed10fd024e3ac83c522d90246251841880e712f49c085d50e321d1492140479a6a2a7c0e58c82804f011c0488e4b0242011c32b80910656392c02387270416024c0398123043a275401341238e4e011c048832b0416024c0398123047600a2091c0911c9623e2049d2750e4e024419585770e3e179c4b8908c80e71c9c02380910656082c72583af0d0a2ee4039821d0126193c4ea827b0a6a049c84685ef18c653145e3839f173e1d2480b853d0556048a094cd01084a338a093c9d504162c9c762804f14c2048e32c864f2aa2151a039c09106562ee439380470416392c1d780730402193c30a81cd0d9e0a2c1448b2715663b1438f93f90446013c43b8fad08d6164443e88e703c6151c34d8aeb09fa3a4442585291da1024602386570122049c9088122824f011c04883290e4e01cc1bb820b024e4114529412781220ddc1948047047e0dbc0bf814929660ebc0398123010e022406188651106236c478885112b626040ef81c702b23c744c54123808e0486194872706ee08fc1b7820b028e21da048c12101224f742f39211008e294c2378a4a812304840238073012240e438e8123208a0bec5294123824e011c3298122824f01cc0238121012240e419683af025a3b0c59e85348123048402380730e4e02448228a53167a082a048c3af024e01cc0238653075e2954096809104060092093c073008e194c15741218312011c1d787270ca60d1c1a5820b024e04bc3278121025219643c995530a8d04863278653024104be1d781270e4e011c10580730ca60abc8228bab004e1c7c5de85650cb2099c4738585184e2f6c82e8c6c824f011c1d780730e4e15bc093812f025a4c5c76186da8253011c107806a8247193c1d7812185fe14bc32c83008123193c023406b8d3a38ca023d2bb0e4e01ac725832b008e52cc1bb80911152294a048c06b008e4f6c111837729660cac1e5933105de046c1b64047808e1c9c7cb806b0656392c023872701221d84090821d02522f1c056889908b640e4a5c812305f232ec13f870d1ce2318c1ac90988243011c048806b00520cac393869b105a3bdc72581290246009c7a9828b0e8e3b1a048c09100d60cac72580470e4e048410e86a9178e1a140c581b729d604cc422861f0e3e15dc5df41b783163afc2b789110e3e32b45dc861f04f610346318704831753e41418bb882430ebc048807300d6011c0db812129f2062c401412186561c9ca75813302420f220c5c1b7075e011c035807303160caca7c8bb90d3649ec08a817b04e6352c87880570ea61d8c27d41b781220b8a0c5c3a519e233f205bc0a309f50246035832b1c96011c39382250cca1a9405b8235161a097c12686350e3e111c7628a9b1132543c014406b836e011c048806b0316087444c825f1775062e1d7806b012206dc039872703160ca444693db0252081410a8b1f208a2f4c30086270a5d062e0db822d00e6011c04885c500d60ebc143812904220d34196816d031508467388cc903171cec73c826903161c3c1084287845a01cc02385c5075e08140c542699cf20e040e78bf11a7234f49bc8926845b01cc023806b075e06dc11286650d4a239c5868635082e162c71b406b808e02442e281b7075e01cc39394f9208a083c4ec837700d6062c0948123068e116438f8565100608461c082110b0a51c4292917520be394c2fb913d120e2fc2108cc2717b6241c581418b86c6062a035c04701221c9c10789d906ee0ebc0db94f900e6411477b869b0b8a18841128665085e183c7bf88e7088e337c12f824d04c6048c2b28a9b1f7607ac143806b0326028c27384ed18c622243da8747194608442c28c6c84230bb45648ad116260e9c7b5420f80e6411410e820f08b506de0968090816f) (q (ReplayFast.packedGroup 6 0x4540578085015a1c8c157822b086a0c849098eb7073629bc89542af80220e3408a80af010a0abc013861680231c8c008860f156602be057860f203250e4115870d006d02be21a80ae86a308845d940118cbe22347168ab108761f2401386c5099a0d444018b7d11ce2df491d80ad0d4e18cc44c82f904be092c32786dd287e0042401c88d0cca22da362c88d156210ec0198023086a10447c2443b9d36041c21d4617871a045405686a70d8a1a1443b816f10f910ee74d92130876158216fc1cb07c20b7c95a43db804e2e5c1ed8a0b190e2a9469c81cb146a30f486888a1030a0e945fd81571f69172e96a884b06890f6e51a8c3d0b96282c6438a4b1a922c5c176889d1a82009c5cb88bd0c760f6c13383a51a09172e44e8d410b96185c4918d468c2f185c05685cb141628d461e8c87050610548f594b905ca01641ed83a514e5185e30b8d4719d2172c20b88028c2f34e45258d4919d2172c20b802712fa2e5a2e5c027172e292c6a48d390c2e33a42e588d31a8e25f640b8a5325aa3432469c6170b9633a4401ca4b1a9234e451a8c3d130a234ca5188031229234e25188168c2f009c5cb86171486343230bc6171a8e22746a0873b8c0a24aa30bca35187a52744c285e90e76185a2e5c89d1a820f8c2e5489d9a72292c6a489ab19d214ec4be8a35187a227401488d304ce351c4d88f631a4d26c62548cd12a5a19ea4d5c97d146a30f44c28027172e223c506497d946a30f444e89b091a728d461e889d0052009c5cb88d308b608149968fa317f5234e505897d190e4b44469497d946a30f444e80290d4e3302469cce9149628d461e889d005235246a38d3911a60e741d08b970e360cc40b78bfb1a4e3e8c254952b102d22765258d49141634e451a8c3d190e25a458b82ed13564b6c356889d272e33a244ec9ab25b61ab451a8c3d12d22c5c5258d491416321c4be84150e8e4e745398529113926ae1338a35187a0a2c5058c87149635244b48b1705da183c391898514be33a4039931f05421ab4102925f13562c9a52fca4b1a9228d461e8969162e282c64393251a71294e51a8c3d094612a46708d269487290c69c4a4b946a30f469c87570c1634340138b97148734a45214a3d8e3652f41ca8f4c946b009c8b08b96944b088422d4a1984f60ada1a9c17706a5285668788169417009c5cb8a0b141b22845fd4a0b930a1b024aec95d0ced281632d8024940717349b649fb80424f4235cc6b9095d27e6600857f17ed27cea1c86c093b313c449749d586623aac36049d19746077406f48d1825623423c3c7230eb21e1a0dfc1bf12390ee646b83b8911f0f2c998932d0a6605ac4d5888f051609fc01449b1844200a24d5c44729224e12447c6a510ba223c55149a58c420092112c65717dd0876353860f12d20a0ca4882252942087245dc5a715690dee1bd88ba8393072486e422b8456086401b48f991f227445ed85a717e1267653d814a930307d4745496d80c20204284913292c30b04827494f8226252e7f3855c9273020c04484f8926f164484f493383e6009c117492b929a486c20b8205135524567ba871b2945244621f9490921f1c5c1d1490b884a4b52214c6af0851241e52f91f486a302b4190943106a11ede39183b50c1e0a0c80c841512f23dd4a2f87b70e3d23f61048027165909b64db826d13e123e64e889da91e7135c84091aa91e3032406383d491c3039caab48dd8a02134485a4397872e44aa46bc6630049233e01f806d1cfe03ac7ac48c7803e3d6a45bcab1258d158ea5785629153044c71d488d860a088444c4887a80a26da122c245056d090613f824090ff50b4524410b82164b8243ec6a729222eca43bc6a70c26086431a485f8e32217c4684861934a2182432c213056521361339360855f110c157484b882e0814a4848458c1219da40ec85309f11cc612587308a3b147440e483790a60baa418c435088e2722388c71d06660cd475d8711026120a62d885a313e9202e62b85589007186c0b584590426029ca5c47f9866a3e4a3efc12b0e211f4e1998239212e47b4aa647cb86ea20f225dc42316b902be25d921280a3014405747bf91e634fc7318cce8f6b0cc41e58f2e88df11bc01b42ef85de16cc9b2479780aa08ba3c9c6fb09f101a63ef80688f23021c04182b6816709fc05943d387a6214a228c01d005e1144803473b882a10cc25d82a909f514d63ab86c30a6a52f43a681bf10a51cc61e592848e57021ca9347118e222bb20fcc2b503f20992387c69b086612ec27946c5815a1b140ca443d815210f2386c28108b51be625d80368c2f049410940738d3601cc83a861680e705bc039427d815a1a6c947827d1e651b6e2b787968a371a6c25b851b09e51a0634080768a632344461410f8eb20f043b0810f245a14c43a745eb8bd63bea362c1151e41152e3ac8ae90e9909f60ee81db0d5202b4182928f0a1609f406f84b724263a6c2a58ac524be4be2342ca5b1e4230da340c10321c5189e92f912f051600da30bc4bd1365181e65585ad28390eb61d68e1e87d70fac31845e98d360a0ca5c80ab014a1054041897914e6517c4848127096e1a422f2c31b040a14ba2d0c6030f5515fe0138fb919ae0e0431087330e563afc5928b57004915e63f98f56876b12f4a51892b0e320ed22b5c03302f5155e3ab8534897f) (ReplayFast.packedGroup 6 0x3f247e880b11f9603dc72a81031f9a3f440e1859500a63f1a2cac505007e228a029cfcb080203e47aa819f01f63efc03081031f9a14140e180e100a63edc92b955680a7014c7e580f702063f342ca887711ff0aa4469c633126521de72a8b2f1f0d165620081031f9a14140e18ef8816303e47aa819f01f63efc03081031f9a14140e180e101621dbc3bc913f0fce2014aab85950a8615247db83fb099e25bc7e940b181f23d540cf80fb1f7e01840818fcd0a0a070c0708dd30162150c2a484cf1fa622747db955710ee1fac2ca489d9d6e25ba43bc0f91eaa03dc72a81c3001219122cac1c302063f34282845c816303e47aa806102063f3428281c30ffe1fec3f580b12502178a058c0fb1f7e032c6e982c5057e3f4c7db868901623adc26340b181ee395408188771f99000e0818fcd1fa2141400180b11f96102c2ca8eaf01ee03ec72a8fbf058a0afc0a28fd31f6e1ffc4b7913f10ef139c43b45959fa2000c0588fcb02063f34282889d0efe1e1489f8805028a3efc08281010b2a395244ecfd1000602c47e5840b0186227472a81011f7e0b1415f8fd31f6e25bc34484cf21663ff47c38aa103e6277a44ec0b11f96040c7e6850511a63efc082889c91a7070c0a287ff117b44fc7ca489d81623f2c05d81031f9a14140e180e10b2a1dbc3bc880d100a520a446c1831e5916567aa803b03861912058c1031f9a14140e185950ffe1ff489f87f50efa02c47df80fb020a04047578f551caa00ec322d47f1f9d02c60e181031f9a374c16182c5057e3f147e98fb7111a3abc2698ffd1f0e07cc0588fc700b23e543228e54816312b466a85bb0b7a06040588f2c8c8b032c0618403092200dc23986451565223607b8e551fa6040c7e68e7310ef52547e345958386040c7e680e10a86134c2688eaf1f8e03ec7df82c510ed000e0818fcd1fa214140e180751d5e03dc07d80f91caa3efc0018549028a3f4c7e58e7311ba3f1a001ce551eaa040c7e681c301c206dc00141458386040c7e680e10a86133c0a2400380b61ffc3fd913f0bc6000c0364145a0fa070c0818fcd1ba615247e98e9526b901d60818fcd1fa214140e180e100f601d477a805d0352165203ac1031f9a3f4428281c301c2032c06480c300ea3d5407f81451caa3efc01d806f1e621de426b88051f8e152443bce731fa518fe72a803b02063f3428281c3282101d67e8819f00f6040c7e685050386038403a8595902a419c3fd85bb0a86133c269863e80eb070c02d8e5500ea23fa0e1c1031f9a032c6e984751f9e1224241847d1caa3f1c7e4810101ee03fc2018e731f7e3abc7aa8fd30dc217dc162888d1fa2070c0cf909f10ee165402e8ef4911b040c7e68fcf091239540808fbf08fa3f242418fc71ce63f4c162850701fe3d542fb80f71d5e01ec37080e1018e165c77a805d029e066c891911109a621f635d8fca8387040c7e68fcf09063f1c2448e55009a11f47e484031ce6070c3a9487782063f34282807b01c2448c83384cf09a616ec31fd07d1f95144e40682cc8387031c06480c312f22724a45417f880a25bc263844f1f6e19c431991031f0d04267fe825b1f0d040e07e81031d5e39540e1903f02fe3f4c0818e5502123f3c24384811f8e0abe7398fc884631d2c7e241d38b2e3f22084cfcf0ee21df43b787e702fe3f4c0818e5501fa3abc01d81071eaa04247df80e1018e074c2898fc9055e12647e3850f1fa21aec04a91e304620a5c31f46bb8302060c796811524950abe0bf8fd30a521bcc157463f9f0e2bfc7db451382fe3f4c205952083a73f2c8e18fc909263f2c8e18fc91f9605fc7e981031caa03f47578e731f8e269490641c3820639540838f55036f054c7e7417f9f9e06dc7e381091f7e0b140818e5500b603f4757803b00f6041c7aa80e1090e51fc3b7817f1fa2144c0cf881482ff0384084810301fa3abc0838f55036e3f1c72a803b090e51fc0e187750f5e1dc43be913f02a6016c7df80cb0192374c0bf8f2d0306066440f8231012e02540e986bb1f963edc267829707b214442e4918b1f8a3f241ca840b0926427a0bfc7710efa1dbc0db8fc702123efc16281031caa016c07e8eaf007601ec0838f5501c218fc3b988151f8a066c77a811b109613547e585cd25da05fc0c0823107323eda425c099012e0a6c0c091cd1f6d18fe0708109020603f475781071eaa06dc7e381c30186374c288850d1f923f2c2058eb50aa63fd42c8863f156615720e1c7770faa1dc43be913f1f7e0b1472a805b1f0e3ff48f1829f09aa06040c182f11f963cb40e181150d7638942898fd0836f04247df82c50206395402d80fd1d5e00ec03d81071eaa03846e981b71f9214447e7848128fe1dbc3b887770fce20543be87d5033e06640cd8fd11e5a3bd44258f8723c60a7c91c484b8236030c2c9845d07f615720dbc48d080641ec0848fbf058a040c72a80fd1d5e00ec03d81071eaa3f3c0a981b70b2e3bd4425850d1f9613842ac864b14b9212e0cd80e1230d06de0818e55020e3d547e7815302123efc162805b01fa3abc03d80e1018e3f442f98513033e44448338181030616ec0db8f2c9007441ca8546c5943e072c4cc425184a2435a30bc66d16a1111e32b8cfa88772ed447d8e9a80e701cc01443218152111c27d42af8dc60ee2057c9c906d500465128011071a)))) (q (q (ReplayFast.packedGroup 6 0x2f209ccf150302009c09c414581ca3d540e1814321421dd48c74143800645e484d8f2c81cb000c0e180cb018e03244828eaf20461dbc88f80531dea45e405ed12d1e59014e0018367023a058a026c003019603240618fc5017a3abc0268f5501fe24ec7df82c300a6068c0d38f2d1dea25c419887ba80a7395401d807b038603847cd404d9f8a07040298e55020201341f88fcf00a639540808fbf07b20b0c0ce80bd1d5e01ec00181c302063f3406380c30bee03940a78ef50b2e441c7e489c900c20fec1b140e580f623940724053833a02f4757807b0006070c0818fcd01c2016c01d8fcf0bee054c029947f0ede1dd488f88150f5e0b241d584630f1a050c79681811dea0e6c73340bd82063f3407b80fb01f239547df8f5507b206746cf8fce80a717dc0a991b128fd000e0e181031f9a03840018fcf02c239540298eaf01f603e47df8f550bee054c05e8fc703a605140bf947f1f8a1dd41ec819d275d074e6e985070a0614047e98fc91f9616442738ea482ff014c7578fcf02c2395407c8f5502a6040c7e685f701f63efc001814506ae1b843a58fd2828b02f47e380531d5e03e47aa81611caa000c0818fcd0186374c002803d1f0e05147e488211dea164c4a7414580a63abc07c8f5502c239547e78003038603842cb8ef50336475a05ecfcf02c239540298eaf01f23d540a981031f9a17dc07d8fbf0006070c0bf88cf0eea1de43d788050a9223747e98fcb028a02f472c83d90461014e0b08e551f9e000c0818fcd00a63f1c0eb8f130fd2074a0ebc0531f8e07ac06180cb000603240eb8f5512763efc0b08e551f9e070c0818fcd2046483c3b78779052e0a7c14d87f3100a3e1c7db8f911e563f4c338868921863f2a029c1eb0186032c00180c903ae3d5449d8fbf02c239540e1827500a6483a13ac1eb0186032c00180c903ae3d5449d81611caa040c7e68dd31e26044c2cb85931fce15741e48fc883d7030c06580030192075c7aa893b1f7e058472a81c302063f3426784d309ae3f2c7e38405268e4f0c33882751fa6141c16286e103d6408c3b788130d7907ae0b08e550186374c789805703d6044c22c4275899e000c0818fcd09a63f2c2e48dd31d4907ae06380c300ae044c4ce41d782c2395401d8fcf0006070c0818fcd0bee51fc0a987710eea1de43be87af100a118c79681d71f8e07ac26784d304e907ae0e181031f9a038406380970a86140443e41d782c239547e7803b038651fc3bc88050ee21df40818fcd0bee000c0638cd511ba21f20b0cfcf0006070c0818fcd01c2031c07b80ff1d5e3d542fb81d71f8e135c0b0818103063cb435d94c51f9616ec28085790959058607b8eaf02063f340eb8fc709ae05847e48fcf01fe3d542fb80030386038466a87810f0a1ebc4028543017a3c540a785971de9075e0b08fc90006032c6e98403092224da0b0c0f71d5e01ec07f8f5502023efc7e7800302063f3407080c31ba6144c7e3804d03d6133c2698fcb080a17249a393c3140616ec79681830332075c0b0810d1185075e28180610bee1e9c88d879d100a47543d4926105d2075a0f5c1031f9a140c07f8f551f9e000c0e18bc50ffe1ff43f587f50efa465407b8eaf01fe3d5407080c7012e07ac0c081830b761656a628f2c8a2703fc7aa80f71d5e040c7e684d7178a1ffc3f592fa8213040c7e684d702023efc0e185131fa646943fe877d0211144e03081031f9a140c26b823101fe3d540808fbf00f61dcc3bd810887933efc7c3887722e63ff21cccf2d04eb4f1c7e541eb81c2031c04b90d710f905fe07b8e551f92070c070803f00da1dbc0818fcd0fce397a001c1031f9a3f44001811b8be23f3a029c297053e0a6c7c38fb700b2234a001cfd100063f240298eaf02fe3d5407f80b10c7e3f2a058c0ff1caa00ec05881031f9a14140e18f31020a3efc07f8e5500f601840818fcd0a0a070c07080cb018e030c6e984cf09ae178474a8fc71f6e10143d282bf098e19c40f587c7226a45fc89f91771d7a21dc0d28ef500b23cb408d899c83d70a6c15f806104ea440c0f58f8716ca22f447081a503523cb408d8ef482ff02c403d806102063f3428281c301c2032c0cf83990bc644cc8bb87fb079244d42a18e55099e134c26b81011f963f1c7df804d093a05fa1ccc0b102063f3428281c30a2639540808fbf05860afc7e28fb70b2a1ffc3fe87eb0efa0e6497b8fca8733040c7e680e101921a242f08ffd1f0e07cc7959487052e0e64446809a8bc3133c26b896f080a3f1a2cac1c302063f340708dd30a86133c269889d1f95144e0cf81031f9a14140e180e101960f243ff880f0a86133c26984d71f963f1ca4087a4879300ec0e1913f0c8902c603081031f9a14140e180e11fa602c47df81051eaa0f247e5840109a6150c3cd87ff0ffa16543fa86b887933f4c0588fbf020204147aa80610386040c7e683c90bc23c5c28987fa8bc302c47df81051eaa067c0818fcd0a0a070c07080cb0d6e23cc7e385950ffe203c2a185e1099e16ec3d2459583861fac40843c99caa00ec7aa807b02063f340e185e30ede1912058c07b00c2040c7e68505038603840658dd3058a1b842a483c90ffe1ff43fd8f55227e1df440a949b1faa03fc43b81a91f8a3cb472a863f1dea00ec7e5811b1096133c26b8fc727c2425c5b240538006) (q (ReplayFast.packedGroup 6 0xc04d84971e5102be02781931b2601e4857409b800601d47aa819300024224005cf131ca9000e00580031f8e00047898013a4aa3952005c0751eaa06bc88387f900ea3d540d7801300063f1c757800100ae495404c807f010a021c0448f2d1f6e3f2c005818103be04c41f483292a31002e72a803b01d214a48b5800b0efe3f4c3f58e731f923b4c97b40999caa00ec02b8529080e1024202840317d23f2c7e48ed3284a42ba03fc057076602ba03dcdd3183e100c7e58ecd1f9101660448fc900ae374c2cc855d11860f2426793468027000c7e3800124aa004a025c2270a49004e0018fc70026009c75780e91ba63954132803b2712016431987710efa3c4c85788e303024a8420640138002495472a84891f9d000e75780e90002135c001847508ee12147e48e5504b601dc1308f8700463efc14f8ffd24c61e0c7e987d5058a51f2001ceaf09ae010c0258013000601ec0448fcb07fe10ac013858110e501ee1728e5500b6135c074807b00ea3d5403f94950ee21de489f877d100a335440d854503020a5c36f91b7189a065c7e282d10dc9000e0258e551d5e1f940014013809639547df8eaf117a135c3bf87f70ffe206c7fe91a5052e0a6c7c38fd31f6e07cc57f82dd051e3f2c338801280973abc04d802300963e1c26b809904c23efc7fe877f0f0a1fac40291a51fa6498c72f8fc881373abc00080770133125c7e787e91f9101fe28385051fa62af47e84075821206dc72a80010092044c0138077274601d42c9841a80eb06dc72a8001009201dc0138113274601d403f88e30b3101fe08981b71caa009c1f193a280eb12441f14053804e04d2026c027026d000e3bc8f948003030c063800300fe000475780f700a6060402688030652013c2b1404d80023abc07b8e5500b603ec7df804d1fa201fc7aa819f02063f342fa80750a0a000c0e180e1018e026c7db8099052e463c111876f0eea1de47e287af100a0e5c0ec8f171e5a0ba47ea409b80b6067c2829557227e463a04cc0011d5e03dc72a805b01f63efc0268fd100fe3d540cf81031f9a17d428280030e361c7407080c91ba607fc1469589072a3cb47e2807d07b24ec2029c0011d5e03ec7df80f71caa01347e8807f1eaa067c0818fcd0a0a070c07080990f5a1ebc89f91c51f6e014c4678f0300da3f1c7c3803911fd014e00180011d5e03dc72a80fb1f7e040c7e6804d1fa2141403f8f55033e02643d791c51f6e07fc029811d018e032440183310652013c14680a1026102660008eaf00a603ec7df80f7009a3f4403f8f55033e040c7e685f5000603840638b2103aa0f647e28367100500060268fd100fe3d540818fcd0bea14140e180e100f602642a187fd0ff620043be87af01622c8404b8001008200ec2f18f871caa094c7df82e7013502c603f8f5500ea031c0c081830b2902660818fcd09ae3f1c03a81031f9a032c26784d30f4a3f2a03fc075009a3f4496e8f2d034a000c03f81f5018e032406589051d5e01ec07f8e55007604147df81031f9a01347e8850503863e54788877105860b1415f877d1f8a3f4c7db8c4b072a0a34344829729ce3f2a03fc0c70192032c4828eaf00f603fc72a803b020a3efc0818fcd009a3f4428281c301c23e1c7ca8f11053e1dc416282bf0efa3f4c7db94e7013217847e54075809a000c38e85bb0ba601d40c081031f9a01347e885050006031c08f945702f23f141cd833103563edc03f8eaf01ee03ec07c8e551f7e3d548e285f507b21ebc4018e5880ff000c03a8181023e031c0bc839b1f6e01fca2b8fc5059201347e881ab0162395402488c08163040c7e6804d1fa214140e1803b046d01d60818fcd009a3f4408d80bd1eaa03fc09c8eaf009a3f4407280bb00ea18fc7e480b11f9503960818fcd038601347e8850502723abc05e8f5501fe39542ef88bd101d02f60818fcd009a3f44282800301c2031c2fa819f01ca3f1405e8ef50bbe1f743d881d5029e3f3a072c04d1fa2040c7e680e516420f647df81011caa4bd47e740e5809a3f440cf81031f9a17d428280e48273040c7e6804d1fa2141400180c701f603e47df8f550bea067c02980bd1f8a0f6459080e58f5220342ef40bd823a0d9c0a5405382063f340268fd101f23d542fa80f701c23bd4a8586f50f5a44fc029404d8006040c7e6804d1f8e02f40728e551cfe1dbc3ba87790fce447c3f987af100a397c7e485971f9e3bd40a191791f8a3cb40d3811f02723d540a2d2dd0b7617342568fca827317dc3c688dd030238947e540e5817a01347e380030386040c7e680e1018e040407b80ff01ca3efc7578f551f9201ec26b85971f9e3bd42fb805d0336305c7e9804902721dfc3c09125100e1ebc8bc85b70dea3cb42c081811c824a7209cc1031f9a374c66a87990302060c14b829b1e5a3edc624926a817b02f407f8f5501ca3f242cb81099f9e053c77a40e5809a3f1c07b81091d5d02f60268fc702063f3472a80bd12ae3f2205ec5971e2501360818fcd009a141c28182af1fa5014e72a81c3231d01367e7804d0006014c72a80bd02a63c4c7aa83672241014e001871d0386040c7e6810101fe3efc7aa85f700a61674201849117de18dc3a586bf1fa502f602680030386040c7e680c71caa03947aa85f7028a3bd408e85971f92015c7f587af0fc216dc2c081390332) (ReplayFast.packedGroup 6 0x3cb47ae8841026e0ca409f809910ae0dac0f38a2b08a649042de84e51f9501a60cf89fc800b01940c08fcd0a0a3f3c2f8800908ea000c0d480751caa01a488f806d02823d54002914080eb04f42ed80591f8e0024248859e80d311d4001806880db06a4001911f101a45e42ef8f2d0b764b72034c0ef0ede4632032c01300a50176009800304e622344cd40599f9e3f3400484750026000c0368fd10be2141402c8f5500ca3bd403f8e551cfe4ac43bc8181100a017485a40658a0a17c416680f3000620243ee88010f62150c03486f480b3000402c8f2d031a06b40f040599f9a016477a8009000645e403290a11f921dd473f84971ca901660098001035e01fc0f080591ca901b620b8fcd0012004c001806d1eaa06cc0578ef500ea4fb40c08193031a3abc7968cd51d1e45e203ac0130012105c0368f55015e3bd47e680031caa39fc3b7911f0fe6051403a406d882e0024009806d1dea02be0e6807f82260124026406d80da395403dc19b1f9e3f340098003004e04d49d18181022a3c54a6e8f2c80db3f347e785f701e6004c0018e7f0eea1ebc37a818100a501a60c0805c80cb428c72f405d8002133c26b94c11d5d01660018181032638c47574009802600244738fce8013421c3ad8fcf00123f1c02c8001210a3f3424188d680b31cbc00090870e7e1d6c3ae807b1fa23f3c0048fc70006000401f848700b23d5402e85f11f9a202cab0819323fd01760018fcf00123f1c2438a0880b317cc2dc947e801301a402e8fc90026000c0008fcf015e395424080bb099e01fc85080651f9a140c05e80ef1eaa00243f587f10ffe1de42a190230be23abc7e8819328d206cc03c81e48013133c034805d1f92015c009800300024bdc22e8fcb07f600247d384e51502225c0368eaf0c261dc402c877d1e5a025c8bc818103d23bd205ec50309022f143ff87eb227e1174004947e80cb000c27684e11d5e01947e540bb80ba3f242408013000600048ac84051f96019497b8eaf0fda3aa476781910f5e3d540c08f2d25ea06647e88f150ab63f32057c057000201da03fc775000612047f590231f9a13b47574069802601fc463405d80ae004c6e9914f08061134267805d1e5a01a40578031021a045c0898ef50176183495940bb8342100c0018ff508e62fbc8d68b0f1f96037427f8fd122f216f43ca91150fea05942588389052a09aa058c62d156502be013946480d3004c02b8403089a453c034802d005638b43258efe80d301a40098057229e01fe3168dd3156501a60098057229e100c52c813680bb004c02b914f010a045442e8403089a1a9402e81910c9e50fa02ec057229e100c22686a5004e49ca02cc115031a4a6403c92728027000c0098fcd1f9e02c403f8a0900b23f2405784030b1a004c7e6805d1caa3f3c05880691dea01fc00180011ba617dc2f88f551fa206cc5f780bb1e5a45e485087752046469c75740bb80ae02140c6811512a249aa057c05d1caa004c7e68fcf016201a477a807f0b02000c7e3902b1cfe1dbc88f80af0bee0382057c003275a39fa02ec0131f9a3f3c05880591f9201a477a807f00ba429c7aa80f30bee066c48180bb1f8e02bc20580d719223f2a05dc0131f9a3f3c05880591f9201a477a807f214e3d542fb8903033603cc02e8403015f09849318fbf1fa6152428382c50ed501fe000807e80d302c47e780131f9a0004034807f891201ee8e38e5480d33f3c0098fcd016201647e485971fa217c405d405981623f3c0098fcd0b02000c000845708fa15bc07b8113017a17dc2f88f551fa2429c0d980af22423954757883903c201a401d8065030204ac7e3807b1f96272403f805881ef15bc22b859c81cb000c7f58821214203867aa917925ba3cb205ecfcf00263f3423e80b10177000c50440b188ea3f3c0098fcd0b02000c0008dd31d7e54ec7e480bb025604941f19255086239547f590a10fc216dc2fb85f11eaa3f4475481b3031a3abc796806522f23f2c77a8089016222c44ce40bb802654ec7e48ebf08ea3f3c7e6858100060004a608eaf00d23f1c24e8e551fd61f842db85f70be23d547e881b303c101a672f804309ae01a2058c4c509964db406d8c0d220e167a009c3e30932004a04dcea91d5d004e0098dd30135004e00080131f92145c1f184391e1a41ea009c3e3088610e47e78001004a12040094075a2f23cb2032c481001710042848ef92045000e00080751eaa000c7e680b11caa3f3c78981af2242002c0f390d911ce15bc411908b261a4b1a005cdd3000201d47aa80031f9a002c75780b11caa3c4c0d780651f7e02ec890811303c2079c0c0818d07ae3cb405e8fc515862fb40af88231f6e39345718ebf1fa6459c3d18f86817b01d47aa80b11caa000478981af03ce0f0c89040bb88ea038c36f854f03ce0f5c3af874307e61bb448e8c0280cb000c7e68dd30df601d47aa80b11caa3c4c8908113035e002c75780e300063f3400081e1076606040c68fc515862fb47968823128239347db8ebf00ca459c7c340b180063f3424f945481373ac42ac400b80ea3d540c980751eaa00040f0800b1e5239ec75f8052801701d47aa81af0015000e05d80b11f92018400180751eaa00040f081e3032e06b40d981b107ae3cb47e88fc500fa026c8a99119052e32547df40bb800601d40c98f548163))) (q (ReplayFast.packedGroup 6 0x3034421892d1055046e08d89af0afe26da08dc11b1142275a08dc57f041240ec1ed40f78eb23ce433e8b4680f71d6479c806d8ade18bc2c7406980da271407b89cd00d201ea036c2690cc62732034c0f7139a433407b89cd0cae271c33689bb238226f4034806d01ee27343aa842e80db03dc4e6806d062a1abc0b9811b134103de07b811f139503de397811d138603dc4de80690e6e3afc9b4411f8ca6507a08ec57f105e1b0207bc9cd283e273407b89bf04e2270a07bc9c30a7627342b780f7023a1cfca9b84a31de2205a08ec9cd137203dc82f89a10d3a3ce208dc315243608144a686050cee557c3728267137a0b948df4109a44e061a07bc31513861ccc39b87070b5e181c4dd88191d7e4a7c2ed89bd20e62702079c2ef0e6d027e5538a9309522a1a039c203148d01c60138b5a80cb0cc403840598c2218d2028c75700b201cc079805900a2027c378805512650146350805901e6405c32f806501ee01445cd87430e2e42e2028c0590cbe03cc350901700ca19ac79c86a100a24be427940f78d42405c3b690750ba10146350855125f2014427d40f381e603dc04fc6a1097a1e3c99594bb0d220d4c0ba86c704ae214c04f40f781ee39d2082c8fd17f1040e06b86d881ef1a8407990170eda17344878f0e81e703cc25e86a101ee4ba425a808700b21d0c38b930f073e352c14288530e9632da07bc5cd0e861c9c3b640f38d421d0c04386a10b76133c38a8a7d0ba203cc27c84fb0a9a155442982d91282006c15e86df0ca641ec07b8dbd1bfa37dc6e88df503da09447c640f781ee376c6b98dd91b72435c2558ffc81ef03dc08191291afd040e0f681030f721f3c7c687ef1b0d040e3fa877d21ae3ff46c040f79b9e371c6e2851123cd03ce38a85d702ee26cc392872728cd016635080f300b22ab43ab83b1208e330c18480f705760ad4052827b0036214c38140f780b21a843ab87430762411c6618aad01e603dc13d82a9103903de184871719861a8415b839d014a23d4381854d1211016607986a10b9a12d402c80f702061d0a07bc7170612352c1cf83a3123a02942aa80f682070c2402c84b901121a84109810185764e44055827f006d016607984b9096a173404486a10062007c19c8b371a960e8c48e830f04f6029415d88370eae007c1d8866b00b103ce07992bf110a174438a857d020202ac2374101955a1a8427c87931432214a07bc6a1056e0aec175827f16c903ce1da80270ed903ae48983a281cb009c59540e18442087205ec97926b902ee13d83bd074102be5c4920b1395026e0ab93288133013c08a8191026101ee33489ca80eb1b343ab86a10e060f4c3a7406980d226e2036c657138d01a64e189bf00d201ec4de806d00e901a60348af880eb26ec034c9bf138601a4333807480f726fc4e1806908aa01d603d89cb138626fc33689bb254a01d44c9407b8cda2be2034d25900d101d64dd806d137a2edc4e2801113423ebc32d89ca80db107c7e08b8d260249342b284a30bb617444e040698e6e2732032c035004608ba02ec0ed220600f480740599e924be2026c69d17a9010e02c844700b2009c5b58043009901666808733004e1c241a08b6a809b198c67c4043967e20f49298d010e42082457d86210eaa19b464f906b06b100567778e4f029a3d3a009ce510ee61f32005c5bb0999002633287be800b194c7fa4003807e51fa000c003001211d4002804d1f8e002c03281810002133c2718eaf0086004c24f8e548027408c071852c8003001400585150002157c0028dd31d61002e7e78013001601fc72a8fcb000a002423a800309263f2400a8fcb001200142498fc90a1201347e380010026002c03f8e55007e016c0408475010601640c0819303223d5479680eb28fe4ac40cc876f1fa2205428c81bd057a037a02cc04f002607a4005cfcb009a3f1c002800908ea000c0008ef50926127c7e78fc91caa00fc02c800b25ee3abc3f687f1298242843bc84cf22f251fc7fc8f2d1eaa16ec0d6919a80b301347e3803f001211d40018181103e3abc0c981911eaa3cb43c4947e809b001424c8008802b002c7574005802601647e38057000a044c02640059dea3f347e780150bee3d540028fd100b23f1c0048475000601a47e4849d1caa03947f585bb214245e479685cd1f963fe400584cf013500560028fd100b23f1c7e680090026000c6e9805d00da3bd400a8503091e3f22036c0570226448409b8841065204fc2c9894a802b01740028fd100b23f1c02b8fcd001211d400980011ba601a47e48015034e06847e28f2d022a063496e87bb2532389494e85bb046a49047e58a451ff2134c757406980b23f1c2478008802b3f3c7e6800908ea000c85280150ede01a465c8e5480d301647e3849d001101760098f5500ba01fc03d8ef4802b1f9c88f845d002a050202ecfcd1eaa01647e38057001211d472a806900da0174757406d81e6000c00094c1099e139c7e58501056101a672a8fcd1eaa00147e880591f8e002423a818100da01a4757406d81e6000c01d90230ee21dd43be87af012e45ac23184cf073101a60c08e551f9e3f340c88f2d033227f2002cfcf1f9a004c0328181000a3bd403f8e5500da01a47aa406d8002004c0028ef500fe044c0328fcf1f9a17c42ed80591f8e015c0018dd30326063489081af1d5e) (q (ReplayFast.packedGroup 6 0x4272107c14700ee3da404781e72a1a186423982770cdd051e0a3807706e61c948c48704811f01dc7b481470e4a103c3828743011e1d241b9408f8e4a01dc0a38f69081e1c1475b803504e2009ca57820f011e0914670919b2661091612582ba841f08f4662820f1765051e66281e700ee15bc392814707c6015c7f3844f006e47b422d8229804e05220f3c0770d4e3da430881e70442331411481471a2e013c12f8286845301dc11081e704e215bc3928767049a097c1b9939107a20f2c3c541e78cca01dc7b486130d4e09c411081e7009e2ecc398828683cf01dc7b486110d4e08846628d170ff209cc138824b03cd07e673a8073204d079e3538221198a184430981f914f20d0a0c1c1eb01e505261298130813f060c04f40d9a61619ba03bc3e3261639dc199833500ee020c01b84310866100c794832d29ee0a3a03bc56f1cee0ccc19a80d9006e100c2ce8361048a09c4194833103ce10c4128872502920a3c03b80c904b608a2147c55902bd05262b78e7706660cd406c8037080616740a483490b31036619483351cee0364902813084a30ccc19882710d4e0d42122c27106621a8c2b7872506120adc366878a83cf15bc75f86a9020648645d99215288a1e4206cce7701b106ce35480ab00aa2eca0afce6500490366199833502be036461c871b0e4a079c12286a30d4e078c3ef8e3d0ca209441b0828f03660cac337428f83ce38f4128833104e24ea4558890505963292128c0d903ce0914351815f156209c42b7872504a20cd4199871b0e9a1d4436e86b506550946199815f03ce09140f187df0d46036461c93b30d4e0cd401b856f03664e64012953d1cc9091606c8f3883cf1b040afc087051e1bdc06c8c3901a20a3c4578e4d06f600bc138815f089e0224041830506f21cac2788205125e246c490415f81a2033c194856f11d20f0c36e91db02be42ba06cc73f0e4a42ac154873f066209c40f182950326079c06c814903624ea4122837083cf079c16580c904a10a5619981e30e7e0cc4138856f0e4a0a52154c73f06660cc4138856f0e4a0fbc12c81e3052b2ecc1698ea8851f41148f942718ade009c1388333066a39dc1478a811f090a3e138871b06660cd473b869d0ade1c943498087006e0f8c20187690b321a7438d87450d190a3604486f8850b1a3ca94869284e73ca4155807683e707cc5434271804e3da430e861b04e609c473b8275806e41140984271804e09cc182856f0e4a511c461812b04e1072665a811b183632fc0e48a8484e715bc09282530b1d09c634e9447295e157431e813084af4534034425384ae051c129426b9e02212212bc57b028e0cd401381350e4a4d2c84e830084a7123c9a54251a7520ada11acfb90e6e01a42d980f284632dd48a68c26816702cc014422f8cca239a113c65911cd030e06380c901860c5c369855684471d64188933883430684582854b0dae318a0c4c15b0311080e2c78fbb11a107fe018801f218a2c9a0f9ccdd21ba30720f7c83d07b507ae8b0816083d31b144fa40eb82de03aa0d0c0cb01a21b542a54143857e07bc8b740f782d6105477b84590d3629cc3a3868e817305840ef81eb017203dc4f789ed0a7e52ac0f489ea8173077c05c866313d102e60ef866d01ee27bc0ef8755023602e44f0893d0b4610bc4f140b9823603dc4f780b9132a050c4d1810b8d3a068207bc66903bd02e60ef866903be27bc0f989a303fe046c08589e1264a2774a8280b913ca3dbc07b89e2821727bc0ff811b0a7e07cc4d1810b13da077c9a8905f13b907fe33681de83e7042c4f681df0eaa29fa0f5c66d0235042e0f4810b13d507a632b81de8217042c4f281df03d207ac32d89ee83d7077c08589e503d21984aa1811a83d3077c3aa89e903d2278496c84a913c6194433390ff0d5e27ba085c6370ce2077c73a85e726c619a408541e983be1f244d1817325e227bc2e2806883cb009c1c341df93e2009c7dc806883af197c012411b91ae046c7dc8a1283ab16c42d580428163015ca578131016229720e9c5a310d103a6074916a8007121c00140af815e2e720e6c6d1292d070e04382ce836f51d474041af87c6239a0d6c475146d069e14f92b4834b4b6c0d1c26720b1035601e80d512c1068649884210c020d1a0cfc6070e6d066e47685e8833300443db40f381e62e2c30b847503322be40cd419983322e140798b8b0ade198c5c18ef11079066e0798b8b00862edc3318b82833303cc32b8b8a831b4164435931e81e722d432c80f282ff43fc37184d10c4905e6a1e882c82ef21ec54e41698d2a51020b2d29b07c2322a0b0c165186a19b40b04165804e3ee4599416182ca30d4331816082cb09a40b0c9e702c230d460885b50e6d05866088c2d0cae30bc0b095450085058661780271666258c5678f710cda188439c8c8e82bf1d643a78ebf02be0b8c3ac90eb0d9e510c78586aa82bf057c0ee81db048e0e420afd2050e4a0f8c2b791db15b6015c092814924b622420a2cb190d5e2c6a0a1c539084220d20a0c8f7173904fea2c833e827b22845f84139824e05a208fcb81023b22845f34105820a2b2208dc02700d103de07b807b0eb23ce43558759219a0f8c337858d14ba10141d340f7a19a01ec07b812b024a1d6479c8069023619ac355411b87c610c42b787250eb23bac1ae83af0236) (ReplayFast.packedGroup 6 0x2f457394ae83f3009c8b0806883ef009c03481f7125a00bc4db41f7804e014c016802700d214cc45089da83eb0f5c135923c83df009c0d9806883cf193c1ed41b39436290452381b325b228a20d9c33d005e06c6443834483073a1447d407d830601f43998729108e2d4c03e87370e661ca458e8846830701f40c1873283171a6c25b851b0d19060e39488a4810304d439293ca80fb009c152897500fa4a0c431407d8366062c4ac8183110201f40408ed9005e251a0c5c1b303ce23240c5853311b1062e0d9818a830706cc0d881b3030623bc7c0898f052e06cc0f388c912be55d446c41e7836622840d841e183ce2d920edcf7505060ce41d083cf027106ce3aa872103661d0a0cfc42509b9062e4af81b08307067c0c18959004e0a944c1818a8367009c15241b1804e22aa0cfc027030622ac11d895f11b1062e171894683071c840138759054a1d0a0b6c5750ae215cc01a812b006d02a634d84f309fa02a4146415fa7d2109c20b83e3004e067a099d4db151d00ae015816d0cbe250c1df897f026642a49f6866b295e21e40af41338cd619a40bc816d0cbe0c4c3af83d703020ddc9a081330896239c8cc802482db250c1df83bd12fe0c4c3af83d7020e07840c0944b06ee1b4c32f830310a6112c28b90cd004a04cc71c402b8cd200aa099c66b04b6093c4738f290f7900ae335875f005605e480a402b8cd204cc4bf86530cbe1d7c0b68943005653fc7cc402b86261d7c4fd81351732314c427802b0f2d05b6335817902da250a0bcc72511ce38220b6c65f02da49043518797006207dc0fa8f6922cd05b60d887c5062609941b286530cd6197c1eb86eb02da04d40c088e71d963e7c80287a3206505b611c856f0e3e3f8c2c7413392fe19ac853402d805a01a2097c13d01e504865438c5f0396338a052c40314b900be097802f014a1a7417190450e4a01dc0908123004e15bc0958125013209d42ae8281057104be01780a50d3a0b8c822872500ee048409180270ade04ac93a812504ea1574386812e805f029409987251ea200bc0138183295a4f2a099c18300ee048405287251ea200bc2b780270042007c19d813282971c9455580a48247009c0bc4121814a0a0c44a869d030601dc2b78725024210bca7c85e9082a3d4484b805514e6080490a8a0f0e92048c3824121814a04840c1930b005e22544b4866e826752b438f412385062a2c7ba83a106720f3c0a541218e4a15bc0528989212e048493a85dd1ce904860528283030615bc2c78bb910ea297438d84052945029600e802f8eaa30e40c187670ca1007603b89cf00ee15bc392801d005e048c7b1812b05a6425c0b6402f803a4c2c0c180770ade02940f2802f156222dc09087bf0cf207e489090a71e0e39a40a8902e82431aa405684f9247610cc266402f805e0074090818b0365048600e8077014a079498581830ade04843df867903de07e48138133039e34f468e84a919c506ce98581830ade1c94ab08559071a142c44c81250aba43b4219839b0421062e98581830ade0b940c58e431cfa16620c5c01d261602940c180770ade04843df867903ca3d940fc90270266073c3748d3e824301dc2b786a9015a34dc27c40a5805e007409083050eb20fdc1fc917b0eb20fd41fb812503163a4c0528ad2824300740c1930b05f600bc0ee81db0a960e4433740a581ba1b6a017c01d2616060c392802f01a23fc448b9045240a256c4c58991258e0bec3418a5d20ae25ec49784210789027e2f78348803b39dc00e856f0e4a027c18280a507ea48b41e093ff03c203e412385e720424a2c0558121118242da090c17b073600cc91481fe815729cc2b583a0814b1c940c1801d0eb230e404f856f02421bdca7b409f803a1d6461c8027030601dc2b78725181e04844758e610cf200ac04f80a50d4e13a204fc7bf0ab20fe4a198f3b204e07bc04f8ec8814b54d48db886080571a8c186886112ed007603b81e503c609ac00e802b004e301a015c1830042007c011930b03de1aa422281b3015613f402a8b351015007613581e300ee079493a802b003a00840c18055009e082c0f782fd15060292105c6a9178102963518277061e0aea015c0270e4a00ac052871b279500ae017802a814b1c942b7871f24ea01dc01381830416083ca578f970cde1c947cb86a9030621742218113186e3fa438280a5212a17b42b090bc841f09ac0f181e503de197ca77420b80ee1c942b78f7c83df15643df8f64830719640c141e7a2fa0aea0c5cf471939060e03b81830afe060c33683e3082e07ba0c1c66d07c610fc01380771422051e8f78b92805b458405c402b805a00ac13a4035806a04be34e861d05020a1206cc83d12f5023e01b897927e101de047872504e201dc0f380d907c615bc32c812e81b3079c0a3950d01b1051e047821f011e060c11f81468307083c35480770e4a0bcc49c87910df648520a3c2590ff1023e0f3950d00ee09c42b78725011e3afc114812d024a04ac1f184170862051c105803726162d1c8f6932d030608d41ed883d1a8a062c40b8ce68417082c38f42298ade163c75d8228828f1964047c147011e1aa4107c1e70ade01dc392911d0b7d051e0f3808f2a1a1a8c337408f83ce01dc138856f0e4a3da4047814703f614f20a3c08f028e083c03b8f6904e2079c30f856f0e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x34920d1c65d0c96494c657418d96fe2c249f48d20806b00d47dc818c833f14ec0bec5fd03821b9c17283f4823b0cc4087403582fa32d40cf818d023a068c102803522c230aa01ac6651a460a0c44a906f265a17a417c8035048622541ed85e919ba0a0c4ad883d2a02105c67b82031311068e8a681a3050630aa08ec19f031a04741a241a3a29a3e8c615932d17cd04760be8d2b031a047469181a304ce4d841ed81b119ba4b640e9c02f19ed06c66958605125645844508c2b17ce0f2c11f8064834705f40c68cb5023a348c1028d2b0c0a19641ed883d0d5e1b94aaf82e5237e337208ecd2b0c9e0f6c9b0826722c230ac996811c833f05f40d8819f196a19940be8b0b18ee074c0c68d2326362c2c10481a32659067e0d8818d033e07dc33293e918e234541768abb1459067e0cf8ae483a705f40c681f503de199458581d31a4507be0c681f50cca07e49f481ee83f3458456641f582fa07d20fbc02524a6193c65741b1831a05f40d881f5996a09a401241b18cca06c469181ef8cb2494c68f41dfa43e2f7a0d8c1b10afe2c2c0e9c209207606ce32c83da83630de460781b11616129c61541b1a7d2067e32c9253160d06360be8027169e2e040c687290cb22dea0c6c02702fa1ccc5c0417d8cda235a0adc15b053a0a7c6f2415b9b760a6c6de41198e7a0fdc78c40eb8816104c32440b98c8219ba055d4e106964742039c1cf008501ae679857f219a33da028c17d02f6007c055402d80e612540168a010eb203ac0358a4700a2292401380b900e61c9441983db0bd608ec73a815b069a131a039ca3900a229240758a1b00d602e40398a1480a30144075c02d14021e1c013802d140202e43928683041502e6013813501722924013806901d600b4500869f036102e6075806b148e00a413680b9004e01a40c684a314523b9c0ab936107b647d4517819f038218c48fd81130232476c473419f804e01a40358a4701d600a405c826d14723b9c0c684a302ae47d451785bd26c20f6c11385fa81d700b4500818d094601ac01380eb002201cc3b38bd70dee099c0d981df02de0fac49440eb81d602b40c684a31cba105c0358c7a81d7067c5248a41052e00b40c684a3145201ac523802700d2286c43f8073084a03ac0d988cd03bd06ce0c684a3004e241c03440eb8c0a060425182670ce603ac05c826f0c52137c10690fd0dcd067e520802d14020c340c684a3145201ac52392d9143602b444c856d1cb906360c6826700d6291c0d98a490cbe067a0d9c18d04ce01ac5238edb26c2079c520418d805a28040c68a2903a608147ff81b314820c148df82b3143621fc045956c836700b450086f7031b009c03489b7031a06cc14e8344836701ac523802703a6221c33d860903cd067e76d8a40831b009c03489b700d6291c0168a0100a600a4136818d250e1e1c520418d945228e40168a0114363c14524869f033e290208dc31f259a038629d9491082e205c10a86e280d701ac52086990e4600b48558a0080d700b4500802700d218843ac806b01c2276c0fc81df07820e3c4438fa281c300b4500802700d24fbc1ed8963205226da035c02d14022144360802d14021d64428806b29fe0682035c027005a28043ac862110a203844db869d1e7209f403583db2076081482181a081c3276c01392ef00d1014650d865f148219ac08d865323820f6a016c02700d20384523802d148201440d9873b01c2014400e8052817b0d1489492b4805b00b405e4051805a29240708a470cbe26dc013806925e22902016c02700d206345208051005a07d2028c18d01c207ba016c18d14820144013806901c2291c354802d0682228418d89db08520f6c11f83cb00ca0e7c056816b005e1a120c6c02700d206340fb8011133e0d1410286a705be28e20fbc0e1148e0144039816c831b26dc0708a470c9e4e4c1ed416d9066079a070c1ff07b6063450d802703ee077c42880e1148240ec41e9501040a221c20b8a29131205b42c740e1831a286c1078a4903ee077c0708665136e2f4408d41ff83fe06341078a49004e01a43108a1b0cb22cfc08d810b110d083e32983db03ee077c0c68a1b0422038452091c1041d084632f8027041706c403441f783ee082a107c66b142507de013806903ee01440c6914d110e1a7410292df13b608fcac6907d2a6d082e0138069031a286c0fb8a41229a221c1ed9501041507de0c68a1b0c1e1a640fb82052922105c32f8a49068e083a105c02f145106360c681f9017107de013825683eb24b44db41d3804e0d14034418d804e01a40fb83db031a2904496903b136e081450b852e831b07d452481d31452214430781991ef626dc102818c83ef07dc0ffc64f148107de0138069125a22544db41f583a628a4392802700d224644db865f125a29020e9c02700d2074c520892d136e0d042f2834483a7009c2e58068817b197c524405183ee2904028822f1452009c946806880a307e40ef80bd00a229247b1802f03ea26da05ec1f903be07dc5208723004e01a405e81d303fe285c9ae41ff998e267c50d8a3926ea055c0178855136d074e50d80bd147207e40ef81f7148228a410581ff198e267c0e9820f8cca284a105c027142e01a205ec1f903be009c05e8f63026907fe0fb8a410e464d7205ec1f903be07dc52086990c1e1c8c01388511d4e) (q (ReplayFast.packedGroup 6 0x24c0c78c5103ae00241dc409382e22a1448b8093183600944508345178608144474093804a193c0b88a85004a004457781d70772063c62883db02ee33348a68205012648f20eacf7b024a085a0bbc171150a00940088aef03ae533c1dc4093831e0e240bb8cb302e22a14012801115de1a9439181d70772314448b860f29223dec4188ca90e3e417c65f85650bee024a0bbc18f03ae0ee40b88a85004a0044577917518a105c68b081d70772060460d802502e22f0c0ea8aef26620f2c99687b5199a05dc133895c82ef1c8c35686af0ea60f6c306817683ab063c62881d703aa0ee20b8c1d7031e0ee4628817115de075632a8cbe82e3009418e8cbf0d4e063c62881d70772072c19f820507c208741728ccd0c9e05c415a418f80f22d6c0c791611835063e03c8b5b13aa32320c5d4cf03cd05c642683da827b039c14f82f0827305a4684866d004a28840ea804302d2342409c86691a0d04e60b482191a1104ce01391610629048e1268e08823b021c04487d881ef028c8f28194816f1a6c0938689016d0216051869b051a13e42a9866e806f1a6c0b5808501ee0a2c1cd8245006d03fe141869d023a0ae4ab38307043e03fc48a808903b503fe141869d023a0ae410f9567060e021407f411d8106028405381db01ff05ac0b3813881f31a643078723265a0a2c998816b06621d8479a8027111e2da40c580df0146479479940c9849e32ea061c5a928f102ee0138ab7062a0504304867704ce55745bb4093a29a4b3c2c1401b8126006c058c02f00a1006e0138135245a024c3ac83c120424d6c64c824f00a24ffc866816903ba26d408e810f107e006c0b8871701763f7c0c7854706fe2192049c0b10cae02c43ac86cf0e9e0f0476b8c991076024c47d85570bb64fbc0e08169004e030c0ee81330382032444981f28193155c10081c111264b0c09140c38d9e3b5c0d040b181620e140b483ed07ca091c1bc81c10eb2009c0d094bd20423cfc3a880c901fe077407c86ad0bb6030c099813d11422f3209ec169027a067c100c8a1180104ce05780f325862d9a061c1c10186048e68e816121ba2a62061c1c103e600b406182010b4e04cc61340c3804e07040f9802d0e4a00bc2b78123279224fc06182030b6200d412991210b0d094e56890dd14a1080e69d8e9d1635080674e8c411552437469641899a8a219c81d40d9aa96298a058c75906ba02c4866802702d200ac33783db1c9a062420b80d901624334013802b0cde1d641ae8e4d0312123c0d081dd040215bc22090af0b39080601384f728c906260c48201011241f442d81a08403303c0e08169040206840ee80f90405080604189d8839330ec1048b3a8163199433189f30c1e1a6439181690eb2094c18880ff03ba03e408393f52516048c14880b129221bf44b581c904024dba058c6650e46009c0584253a8720682128c6992679088e11181a0849f1d44293874e848b3f9c53542438eb21d3c16d8ad284031c8c013834d0a42131c74a896f0d321b3c9ae820113024942004c2ed0dbe002437441a7834e0d1203ac6ff0de601d2120c5af0b4633da11dc157030908c6118816918d908c6a86823718d60904636823b0462311211dc6650475090690f8ba6847719b4636857f18c908de3298c670cd2494c6364231808620a410cc755127905f621b805882f7217c10c824082d309a439b87330e5205a401285af0b6a28ca0b4c4711d7e0e02061c725212e1e5a031c0c3004e2dd414b806300524584613406382d2018c1d294bd1a2631b402182ed157600b20b4c06318da22e40138b750ca6197c1ed89631a11030e031804318da2a3c0e580c31a220f740318c6d00862a3c1d294bd0caa344a061c06318da010c0e5865507ba344c1d283e1246643ac35683db108a0a641214063852e25240b4892501920c5c0bd82890a6a030c66c80630ca632a439183db238234220bdc169052e34440288c27004e2dd418f8949124a031c06482770eb247c477183a51e7e27445034169852e344c0be816900a31d6491690c9078208ec0148c130bde05ec4a9805082d334443ac802716ea309c18f8169299e079c684417d804e344c5ba817d184e08c41048d09004e2dd418f860f0d321994a5a8ca90d5a08da0bec0271a26010c5ba922d078227542ed902117b61ab4977817d1a1214fc3328ca88487197c81d8d08846f21b4021407d8d4e1c5c855401380fa004a11ac07d21e908be03e85e2845301f411b422780fa444a10ac07d1861084603e8f9a841f01f48bb420d80fa44ca00cc07d0031082e03e90f6840713c40f941a58a764e7407086ad040a06920ffd2e301c107f6a728421097507e633481a283eb068c3318d20834707d468d81f5034633d45fe803483eb01ac0d181f5008628748f0803483eb07d401a842325a907d60138035084620f432b8b7a80d7068c0358035004e43346308b4115ae108c91a406b80d6433463a406b834601ac01a8c6113ee16ac3e48c5506b631ba035c1a30c4240a403580350846068c31084750f920e1466d8559089640720d1c75503fa0df401a84750277195c6344035806a068c09d8d2d0cda0ee209dc035034607d409d41f79a3a38bc63b41f58cba281465a41ef80762b520d8c65f0275068e0d180250cd6009c0c6802f19ea1cdc2d28d1a8347068c1dc864d24a6) (ReplayFast.packedGroup 6 0x643908659008f05a41ed4019800e1c8c39080090cde18dc05c8d671aa600646af8479008e358200ccd531ace01c439187250e82112c27682bb003102e63918721000e19bc31b80090186033c6e584871b86015c05c40cf8e461c84003866f0c6e030c023c6430a2e011a061c00900e21c8c39280c3019e038a073c24d1ab501860388df528363762001c0030cb20182009c47500e21c9c037947f002603146d340bb83da3cf2030c0bb000618dc00380710e461c9400480c300c2359c071cdfb1c3e11ec70d844b09da36147048017049a377a030c009000e01c43918725019e35646ae8d610586018423c8d5f0896138427684cf1ac63534284804101ce0a7c527819d035635443e18d68819f002403887230e421c943a084870902385c6fa844b09da0aec6bf829f0359030e6a98dc50902372a05dc0030c821cf43a7404780e215842ac8bc701fa00646fd8ddf002e361200cc0090e4a030ca05400380061c8c3908715282619ba009c07101da038c6bb40038e261cf43a08003010e02240678693078d000e003816d01f614a439187210cde11d424980bb0006060c00c801301da01bc3b887750eee1df43d787d502ee03b426780710e7a0fdc7fe80f1008e36ac6d68d6f09c62fcc6d740f19c1e38446bd84e317e6384a023c15301da1c8c39087250e4e06741ec91cb0fae076411881810b4a011c05ac2091691004e39080710e4619bc267849308ea001c07d8d5f1aa235746b08d5301e251cc161819d02f201841fe8d4d09c6358c284896d0026083c10587eb0fc61fd422f842d02e612ba00cc00701f61c8c390866f08ea124c001818300e202d46af8d511aba35846a9947300c20ff46ad824d1aaa07b40c787d1228600649379101021a0d3c0b18d4e831f0b0c8e5813d052e3eac6a640b58e421c8c337849308ea14a4076806f0eee1f5405a81779b8a37046d0819d1ca2054c11a86e2816b1c8c390866f08ea01c439e83f7016a36a412681771b4502d639187210cde11d4076806f0eee1f543ba87af016a37fc1268dd502ef05dc06a40b582a603b439187210e4a0b0c0ce83d90fae0764118813d0302169405a80470242188c41341839b96359c70a8e1f1b6603b4161819d00de08443bb85110a121f547148e2324f21d8c6f640b59c1e35f43eb91cb03020a5c05a400380e21cf41fb80071be635646fd8da71be236f4001876f222e37bc1268dd124de05de1a78f1881771c84391866f08ea001c0b680fb00e223ec44584cf017635640ca8d7701c63e548b9818281771c8c390866f0926001c0b680fb017605dc6e240bb800e05b407d87230e4219bc23a81a101da01bc3b8877d11f6222c26784931ffa063c70f80bb1afd063e003816d01f605da05dc18f0175068639187210cde124c003816d01f605dc6b040fb81f6357c0228d5282ef23ec44584cf0e421c8c3378475000e05dc6a980ed00de1dc43be81831ae206560c791568307025c0c0818282ef23ec44584cf020e05b4003817902ee3e240c780bb1ace386c1038e22831f02b40c140bb820e07042ed852902d21c8439183db017617f469a40bb8e4a1c5c390872710ce4dac17682091692068405d4177899e1c84391866f08ea001c03887250e821c9c15d84fb1afa35346c283fd01da01bc3b887b3085a05dc433936b05da0a641048d7516921d8c2a541798e4a1c84391866f08ea01c43a0808b053e3ff415d877f227e3e540b8d4711acd05b63918721093219ba003c259000d02e63918725091a453a003c0071c02356c39284991fba002470184811c11001e6ad80b90492000400384930012121c704400780e237bc0768e0d0e461c4c390942b1c0611d400340b980e2092405c87171bde356c0008e0301da00fc23d83fd00124aa432c876f0ee238243f3850f1c161d2c1b58dff02da1d8c6f391b303e20d5408681631b2105b66ad80711bde03b45f98e0481731c8c3908493017103ee01f803d1b8503be117876e80e301c4390865904be05e2038c72104be092c13080ef02d201c40b88d5b005a0b2c6d481531c1101c6390816d01de1c8c0b4818f0e4a05fc12a80710cde11d4172873d0dde00d40db93e3049e1d3c3a88c0b01be1ab42ed80fb032a055c86a86e51a2506de0b687210e46063c3378715036e1d2c0dd86dd08d216620ddc0ef0e2a05b40db874b0b3606ec39e817f04aa01c41ae81270f4203ec4b88194836f05b4077818f02fe095403887130e7a1d04565874d04f217b4631893b197603ec0ca8029217e1a3a0c7c73d05aa0b5c3a7417f8e4a1c9c09a41778e461c9439a815f135903be0b4816d060a0984125825f04aa0b94391872107b619bc3928727005a36fc0008d5b03da03bc5c98d09036e4a32077c7270e42219c392803d01de08245819471251903be39287270e422dd4016847501e61ba441e85a701de10742c28569042905b6130816c82e31c5c5fa416d84be356c37f866b1c0e00242448e0882bb015c8a740939aaa358431c8d6a8063381c23f8e02804300c401087250e4e04da038c741198a32c2012c60502fd002646b802504d201c401280931936075c1dc800902da306c8a68205197e1efc08d815d199a326c0eb83b9196a3a246688833082e54bc1ed416d83ae0ee40b88a850012024c4b48ccd02da05c47b18a8482db3a240b6400995de))) (q (ReplayFast.packedGroup 6 0xe6038942300de1dc43be876f222e01c439087250e4e04d40c08039183202540ad80e90ec6371a01cc7250e4e04d40c987211ae207b406a834f03ca0f9402e400180e2000c0109423000e1c8c392872704ca00e43b8877d000205fc0c09167032647446bc82972799000601c87770faa000c0038013004200c4038826500020b04a11805b0e461c94393803f05e20a5c8e891668073000c00b802100e20024a1187250e4e3e54037918d1af200e409b80c51151024e391872107b6246c63f403f85d20bb43bb87d50ede381c6d486e1045e472c7068e0b0e9637fa018c017001200c401f865900e255c46d480930e421c94645823113fe32142d690de807f00c43908727015e01c400180212846005c00980070e4600fc16080b507ae0de417a89f90fa244fc1568fa2816b004c0018007002e0084018803f0e423c641a780d5016a024c05cc169191502d612c8da0812705a4390802d039e34fa01fc071284637746d1803b00de1ddc3bc87d5100a394478b8dd51bc21d2c6f182c50a0e152487c81c5042100ee39187250e4e00e401f803b007a375c6b98db9026e04d404c80ab071a13da02ec7250e4e04d489081931ada08cc6bd404b8e4a1c9c02e8d728063070403880030042508c00b8009002600c4025806100de43043bb82c30faa0f7417b40618e4e00ec01e80c51ae1012e0b4804a80630964018405f807644ec7ca404b8e421c9c0578723125a3512018c0710042005c009800704ca000439187250e4e015409b813523a2064c14b81ef1af1008601087250e42012c6b34021800635940108d5f0062358c268874109e6005c00480130cb21b846b580071aaa0b0402f80710e7a1c846ad825900c235443cd8d690e960fdca398c5924a6317a033c169284d01866a980031aca00846af8d6309a20ffc3a084f3002603d400b80710e421c9439381351d52060415d8d4d1eda0a7c57b8965134d00c600b80090026000c6b286590dc235ac03887210e4a1d043b18d572832354c15a829902e10086a0c80030026001c6aa82c100be359407a80170012123c6b085030042505c6b180090e4a1c9c97b87eb1e420264062820d022638d2010cd6700e2354c00987210e4a1d0415d8d4d053e51c200bc013000e000c391872108ea00846b28d550062357c0308d530cde07b431b91d9002e1f046a687f12812505c6b08d630a061192030c021283100c600180211aca120c6b34021800600840188e191c4d01760c981348063000c01084750062096470340318e461c84001866f0c6e00c470e80071bba004c6e4941b002e1f046c187f1282e396c71040318e461c942258003000e377400987410806502497c943f1b06372431b8016804311d400980070e461c94242847f0042375c6ec844b28123f7473984cf1ae636e46f182c50dc244a2010c47f090a008412c8e010e4a3f7470140218026122423a87230e4219bc6e5863708fe1224242847528361ee43be8e1b0e461c9422584cf1ffa387ca048d848027000c0388df91ab2508c3908013003305a4016401380261dc43be80710e461c943938a5b026a060400c8d770076335404b8df3099e2e3a00cc7250e4e04d4038821b0326044c6d3814d1b1d004e03887230e4a1c9ca4a8df300260ab47ca8dbd1aee37bc0558a5b026a02b45c7401380e212246fd40078006001c1268e06800f093412480710006039ca1180070e461cf4390866f08ea006406080211bde36fc6f38013055a017415f8e0d0ede1ddc33882e122921f5436e8fdb0286508406d879e804301c4124800701ce000ca118019018236fc6f782991bcd00660b487230e4219bc39083db1b7e01c46f78239047a11d43918727003200c401082ed016a320a018c0710e7a5472010c0711bde1b84706872107b611d46df82ad0eee1f543b8877d007a1c8c39280212842019c58a8031160601846bc95011ff900c63a580311c161414108406180e237bc38b873d06da37fc127875107b206f403040679b7e00f40388def0e7a1d0415d82b50ec638142808229032e00c46ff824f07b201864828da880630da43a58d910352382a010c0711bde1c8439382c305d237fc5a483cb22c2302200cc2ad0ef2201401e87230e421c9439380af1a26351410490c1017e54042a2400781ce000c3218006802700f439087270dc202bc1628723218208240b48d44800f196412680310011000e38a80030a2e030a001c01908ea000c00380131b9612642498e1b0042048c6ef40219c3e1c5403380b91c51004e049801908ea000c0038021019e126407d80e301e203f400980710fce445c08380610175041e6dc82c71b7503c623a81070ede1f9c88b80f108ea01c408680bb9bea37446f983fd0175043623a8061a83601842308dd681c7001c00c800301260084067849901f611d4071824d01fa041c3b787e71c061184700410780e251fc9548da681fb041c46540e381c6004e3b784752552004a071c49908ea1f9c07880e31bd211846f540f188ea37142308dc281c71f9c8a4847500e2038c6fa84611be5038e23a871501da0afc0a1829900de0e243bb87d505e20f5c323859c819f124c00c40218032124c00380030c6e1c542ce80cf00420da2067c07122f60992049c01900061c54249809301731d2c2cc40938032124c05c80e70125030e28c85988173) (q (ReplayFast.packedGroup 6 0x4c5a05bc0010b9d02d60008ab2815700049a4409b80024e9204cc001260502560008e6e812700040fd408d80023ac203fc0011fcd01d600090aa80e300043a1406f80021c7a035c34511420412032cc4102c230249cf8ad0807f009c0c48141028a1abc4968d42806b110c90c8a7903aa1c3c92f84152ac202da018c00100aa1032001c0030cc600c401a806518e100d6013803500ca00fc5bc406583f2000a01ec5b1001100d6001803d006a11d409d803d1142000c3aa8bcf13a622ec5ee403f8cc6000a01ed50d000705a400140078efa083a001c007007a00fc66e80031a46019421281d280cb019400480031a4620f40d9406580ca000c6918d2d007e3374210803d129a042c6954065840a00f435183090576022c01f8cdd0006348c2108af11a39001e0038be7004e3e8c5c04007804e2e048a68c2b007a001c0018d23007a00fc66e927103a500f60138b81000600f469140078f6a34aa001c0030d4e00fc66e80071a56183c3328e3f0cbe002420b83471a59001e00380030c9e0f6c11086a70d5e01864228267094a0ad2001c02717022c2c0018c2b0cbe34b401f8cdd1a3a062c08d8d2a800700fc001801b0459000e00180291616197c6968c77007e33740d28d1c807f00fc02f8d2c807f018401f802f161500fe032803f1a45019668e8035000600443c38b0b1f5e31da030c0351a3a017c696853f048233dc0018bb71a4600443c38b0b18ee45d49ce88c50bf1017e0008f9680bb14e4004405b976e0022025c4230011005e74c809b1d71001604d8184800700143348002800b000c018800518de31dc49a82370cbe31c400b815f00ee2b5a002c0050006197c0b4802717022a4c01880030dbe348c0fb90d10586012c67b890b0179012e0138169152600c469181f71702000c02581a71615012e54990d1074a1d5c875803518720f6c8e08cdc807f009c4968b80807b24b4585403b94da226a001c027000600ec0fa8d2d126a33d4134818d1a4201dc2bf403b800600f4018803516ae00ec63b403d800600f401a803f16ae2a4a01fc003007e00f601a853f03961ba427a83dc800b549468e4003804e03cc0f58003007a55240d1803c80070014001804b007900ee035803a809700c401388a11682072c86883a5006a07d4598853f0119000e01e8005000600c40138b2317522f745f281cb00962f8c32a90d107c22afc1d282e500b6099c9b0865717c1016e1ce83a10636055c084833e8097009c591803117522f940e590d10caa0e9455f8f2f07c20c6c172813e807b0014001803d17ca487c696403d806200f463b921f175100f601a803d17ba2f9c0e58b28807b2284013921f170100160018a67000a487c549400583460012007cfaf0011000e0b4800303ea34b2001c169001e000c68e400f82d2003c01e403f83f20012007c0350a7e0f2c007803f03962a4c52693b510dd00fe01a853f247a17f49bd8b0a801f00d429f83cb26621ed40328a8d151600fc0e585fd0bb62a24007859e807f0df4549403d806231dc0fc803b8cc631c201cc00120d500c68668169007240a40184039806200e469683bb007234b4615803b0cbe348a01dcb0b004e129c5c04039806a00c447486ad10da3472018c027219a05a408f40218cca002200bc57f03bd00368e081b0800f197c69640058cc62a42001c1f92a910006000872500fe000400180050002098c70440038e2a125c2ce4001800619ac000400380060016390872511cd000e6b387230e4a001c001815d1c35000e0388dfb000e00040028003000e00242428e270002005c2cb8d970de638a41628555099e03b439287271c460ffc0068a5b17dd003628680030a46000436f86370c860e2c6ef8673001a37b40df8e14802f002439187210e4a1cdc4a2400780121c8c39280170896001a00bce1f0e461c943a08451001211fc71380010de638a42aa80030a321c5c39e872102d2090c03a874f121253a43298ddf0c720f6a003d40f0759000e00080030de65032001c0070006359a003c0031c4e00040d8807100021cf43a0870300061c5424280071c35004e0b48110800f39cc2cc400380021c843928f1e8003000412c8039000200c403880030042508c00b80090026001c39087250e4e196401e8da3007636e403781350ede1dc40c0911f0efa478c6b9821b0132044c6ce8d8d076e053490f802c807b1c943938135058200f437080712846002438b873d0e421c943a08727007e36846e7804b07ee04646e08373033a0f640898d9f043604dc790843d1dda024c86f8c5e8097368402d917b0e96362c6e680ef232100fe0c082c100b601c43908727055a035460c876f0eea1ddc1a787af0faa079408c83d722f60bc414c803f1d1a36dc6b78da50ec61d2c6d78db523a60264774403f9b12366c117874b1b3100f603887210e4a1c9c6ee8db11b9204d401e80d503020d3c0f2811907ae45ec4808d948073000401080170026001c00187210e4a1c9c01c8ddd026a00fc0c081931b9230646c1403f80e2508c39187250e4e04d4055818103260a5c02f8d828073005c0048659002600c4370800100e2000c0109423002e0024003872104b20184037876f0eee445c3ea80391bc6373c16081ed01aa0d3c0f283d707ca04f402e403980e2508c03787710efa1c9439380391b72012c8f181810269) (ReplayFast.packedGroup 6 0x3c40ac8241042605040ab8002828303c40c4823d026600740a0815901e609041098187011643447178203074a0b9410c875312de47aa0acc00d015e08f40cf813301e206242ed820d01e5050609980f1031208f40cf83150282056409f820682b300740c2815929b24e340fd4207803a0034057823d033e03cc32780050426080c2518207102d080e9fb821e82830034057823d033e011c0a0820281e308f4078819f001a02bc079813f04871b2452b40f1803a061409981590eb208f40cf802f030203c41c1423d81aa08f408c8241831203cc00e8185289e04ca11ec0d501e604cc0ab92a30311002624580088473120400442378b56002211ac53f001108ce2d18008845f16ec26440038ba6000a114c5d70005087e2ec80028437130400142198986000a0b7c16f000508562be8002842715dc001414980ae0522108c60f04a100ae013802a841f1a9419042018ae621c20cdc3290e21047608e8626821f3aac08741998e320cba080c62106e9009600c925911a900760d8801d004a00e42f38e751d5a49d495f84b902010096079819b030249640124169a956011a012c0030336080200ec199001a05a400280f3004a00740cf802d000602bc29d806719a1009601280f3033e00bc0c092ab253e0022106c1cb2585009600680af033e06640168169004a00120b4c1d90d4e067c00680af033200b40cd8181044203cc29d936104ce0ae4045816880433dbc010419b803a06660cc819b0d5a082e0cf800d040602ba0ccc1b1112a011c0cc85e911da00120cdc895008e55547a280050e32066c41e8207882e163c0334203a67603ca0fdc18100ee060a003c00703f653e400141fb815e03cc0fd8ebf030203cc92c8ebf040347ec0c041fb801207ec7d7818883f7002405780f300821d64936893c8083001c34d82e2800f061401681fb0d5a001c3ac88e90e9e060c1d2921c800f07ec057802d0d661ac414b81d5030a03cc26781ad03120bb415082a3008245d432a923d0752074400341fb852e075401680af030a07ec98f818883f703cc3ac9163000a07ec42280470a8219342ed800924da439a0fdcebf10da00220fcc53b033d009602386af004905a6955956d02d1064e332800481db03b40ce41219142068a076c19503264b147da83a50241017e0c581cb02e10036334805f01da197c00280270ca6011c006819f12c60682006c65f000a194c006804683ef470400441f5a5de057a0b6c00502da052c25381b081f703ec23941f3863e0c740a941f1830606140a19035031107be0a181ed9142051a0f5c19f041206820f3c5370011077e021823121a20142090c12107ba06720eec94d005905d60d3819f1a520652080c1750d52084c65d810083b724b400241d98c9e011a0b4c021000b05a4002406582d20192035c16900d500fe0b4803e839305a40e440d982d20362031c16900c504860b48120825f05a4097410582d204120a0c1690281075e0b4826a82cb05a40b241d582d230820e9c16910cd04a60b48128838f05a43df41bf82d20d7a0dec169253506ee0b49406836f05a478441b382d24dfa0d8c169115906b60b488a6835705a460441a982d231f20d3c16919b1068e0b48bcc834305a457b419f82d22d9a0cec16918bd065e0b48cee832b05a4671419382d22a1a0c7c169153106360b48aa8831705a4528418982d22d220c2c1691675060e0b48b2c830305a45ba417f82d22ec20bdc16917b505e60b48b0282ef05a458d417382d22c4a0b8c16915bd05b60b4888282c705a469f415f82d22fc20aec1691839056e0b48ad082ab05a4620415382d22e820a6c169184d052e0b488da828f05a4564414582d230020a1c169156d04ce0b48a6280a305a4547402d82d2050c6448133187e01440b4802d00a6050c0a58c88828705a40a1814507960cc41cf8157005a2a9c9518d3c828b05a401392c90629050e0b48d3d02d230fc0168aa7039643740c2951f000500b60b48027062a4b240a18169004e0c5469e802900ee3444694802c8287009c18a816922c230fa02cc6a5086a016209fc5e7000504f668c8002812f0cc403740938ade1f7c0188093097d001e00380968153015c05440b780de553ca518bff29460a0c05b41238baa000a08fc5d10005046e33f874e82232ff400440e3883e0022002c111005a038c54f81231906071c002811e8223009c0a340e3822230ec0718029005a009c5c98d351a52046a088c02d022234d209dc30b256904de06a801b8036329a091c0271726048c8f74005800a0f7208dc02f1a11044608d8110824725ec360411f823e30ea08dc12d0235047e013811ba2c22e4a08cd2750005044668480271a522e4a071c0e30eb248b41e08d3505121d3c06285db1a8a1ab40cf8ce681c73d8c0018027172604446a28757147a4924ab9805f0d2e1b0c30580e326da2fe43298d090d1a0f6c2b386010f5504466418027172604448b08c3a822334d40888b1502aa48f2088c027172622843da8bf8821b05a4689410b9e6a0cc40bd922082131d942508008800300041224037800200da083c0010a6103ee000951281eb00043e940f180021da2077c0011d6d03b6000891881d300041f340e780020a9a071c001105903560008682819f00045e940c580023bda061c001268102fe000945a817b00045a540bb8002)))) (q (q (ReplayFast.packedGroup 6 0x55c1d083a30e361a3c01ac74700e100ce2d0807f02fd007e001800f001600a400685c10bb648b42e38157003e00d430d846b0d1a1ab40118665006618cc12c807d00ab13cc07b85608067016431a81c7082e1b8c26c819680471ab40118033000600a4145808704ce003c0058013008e004400680050076021409387610636226c3968105207500d60078003001617042ed85c702ae48b4008801301824bfc043800d012225e402a80348123009c0078003001617042ed85c702ae007c9168013008e0044014800d073e0e94038874711121a34002860100de01fc0bf87ab031101fe0028047012240ec03f81050f56050a048c145015e074c7d1407f87be17d482f406f82e6258c079404982ee06ec371403b808e00340138005041616840a38105028a41640bf4035a9a2012484181e504c9007e009800300520a2c97f8087001a009c3b1868b0ea60f3c1ca806f01de007c25b80df11c603da00fc0d30396032c00f804900ae042200fc0b52131004e001800f011e002c0138029001a193ca9b84a327f6004c14586cf0c2a007c05a811c8017159c005401f803e07342e085c70bb6055c61194d101fa02a2009c005094619640e3801303f618aa007c011001a009c17180350c9e000c01d8143015e03cc0c48a55001d00ee001806a806b000c0148011001a011c03f8091028e0c7439680350076001201ac17302ee00d40ff81a08123000c01482e3002200340498005013a00d40488145013f05fc0d281a2806b3afc01a4091800600a4171807f001a024c002809d0c1e027c7d18665040a00d40be8635038e065c20b844909b2070c048409f800600a404f80030052199401a81ff0339027e7d1905f040a244411a409d82c606a41768665006a071c3744093800600a48228621001a000c049866e80ff000c01382e3001a050c05780f303120bb455d8018808b011c396800d004e02bc17681ad000a226c41e903b0b820f8498f8327064a0ffc022850d03a2071435b82268023000c014833126624cb479a816b051600440958106802300340018f35266205bc0138029265a0a2c0ab83310ec20f2c0088a890d5a1a1c09380ab0aca01fc2e3809f019e199404e801911ce15640e381751dba1b8c26a810d25aa02ba04fc00307960044544802900fe308c0028003004e00640ba8097084a002a04bc047010720f4002407f9e6a0cc43b08127265a1a2497f80f90146000427c84fb131a225a008c027001a000c4ea8071266205bc99692ff04ce055c01485db0e8a004407c800521aa05e4118810d03020bb431d4011804e0f2c0cc90d5012e05e40c0860f03b5002e0318178800701fc001933102ae05bc99682670022020c3568a890bb600bc00540038006004603f80110e760012001c02f00060f041d2801100fe009c00e800d00c2023e0b7811880c3001403081a3032a069c18e8567124e011c32c8013011708cc92640618952018405c81a904620226212881680c30184094894c80c312a487f8061014e06fc08683dd0be64932030c6af102e011c32c836e800704dc001400ba1aa261c0d3400380064d6c04f80890ea5000e030827f04f64d6c03f867101161aa405688990006028404785ed0016318a050c0ad0d5209fc9ad838d00aa0e6c0008aa2801723ec62384f90066002a047ca97113209ec9ad808f02ce2b8c3a9408f801a009c1cf83390ea62b14ab08ebf22cd000e354827f04f64d6c0b7839f071a015419c8c470876000a045c06104f6099c9ad807f004e0074008800501121d4c3a78c63027e1cfc05082bb040a3e8c76d84a903450226008800500fe18145a1806081070044002916300fd0186008800500fe18141d0815702de020c28580610e7e064415b40618ea21d3c2ed86ad1f1e0182041c3a102ce4d6c041873f0191020e00682e5074205bc0b3935b0022001403f82f919760c1c6318753072214845a680471d360914214819680ff03fc0164003827a000c10a808e80c300bc86a81a680231a9c03a801112d20224030822101060cc49968a8904ce022c023952f0c9a042c03f915881171ab4422802c810725a4013865f005a0074044822100c2004404184a90241020e32780470022020c41981968107193c02386a711be099ca2882b505ca090203ec559038e081c813406180fa4114041808b03b2197c2ed8969005a01842548833014f4514086406192d200b432f8011032e1abc030408b8d4e25a479c8449086e1d240598a0e80fb01f4087408392d200b411584a90022086432f81230116020c05380a10452071c26d422998c64bfc1e688b308ce29ca091c22b12d2004410c865f0452048a115c01112d200b432f819700c21abc0ec42298d4e0884380412389e219942ac4089804e00744b4801102de1d9c0448749073e1c7418d871b04524d1c96694a8811305bc091813d0006022438c841104550916631945104831ab4357932701710186008865f0d4e065c327822100c2011a115c6a7011e08ac02b8634824705bc09140d19a520582065c0db0196034428e417b914205ea11ec1f3068108be8b0814a82030404277421f815e01740cf42198a3e08ba103d0310b7a3cea101cba5010107ee26c81ea82cb0b94184830502c9072e28a80d2830f067c49681a082b303c40a1813301e6072c006923d015d050641e804681e3) (q (ReplayFast.packedGroup 6 0x15bc0184007807e015c00280550022001c0068027005e003c004805925de08d40a2400f82ee08d40b9400981e608d40574007804e0104015800f000e004401f81e500ae001402a88b703ae3d3c017800880830234003402b80564c340178067007e015c008806b0091003e0158007001e0104171400f800e00ac007804189d60f8a00ac13f023d003e015812b000e0154007849b0d01003e008803f03ca015402b8007005600bc0068019001e0014ab088b700e2441c00a402b800e01542ac803f00ae00bc002805500ca0dbc0c34009803207bc10480f3026600f461940078012009c00394af00aa00fc015807500ae0014006804f2042019c03c824d0cde498cac6804080cf1d6406280b0809f00fc004802700ae01d43ac80050782031403c8040800f002403a8055007e00640138057000a00bc007800d05c61a6c020800703a605cc01e86e30d5a1b2c52b4041a43600b2015c00900ea009c01f805700aa3e74015802f036e0264337875916e253fc066402b807e015c004802700ea3e7403b800500aa004403d802d0056412418294ad291a013c040402b807e015c002806700560824020407b8032253411e841701e604cc0d78c3280f300fc02b8005002200bc00381ee80ef00246078075807e0064013805700aa00440f28f9d00ea003c73b8131022601da03ac03f00ae001400c8055005e01c6003817302e201b601e88d4800f003410480068013009c004405981e607d40b9400980ae00fc036800f005e00640028055002201c403a803d00f2253404b80590c6e060c0a181850646137c2fc862b053a002426c84b3072501e60d1819f25de0682038c057007e01b4007800500aa0dbc038406d80ae01544cb40658ca6025a02bc3e30c66197c9f5803f00ae019402a80110ab2071c0f281e303ae3d9202bc03f0032015401f805700da015403c806513f652bc2b78ebb0262045c08a807b12ce0e8c07483bd0d324ee203dc03f00aa01e403281c7002204bc01e8c3301b1019602b865f15b2019434c82e3007e006402a801103ca01b62ac81c700ed019601f8019005e0044016806d00f6197c096806503e101de783902f02a2053c73490a71ec901b601f806d000101be01d802880af0f8c2218449002248bc089843710ba441c00891210ade031c0da8203005e22fa02ac6590cca15bc2c7803f008e105c041803f8cc60044336897307c602942b7858f002225cc336803f0b36441c06d8657235100fe06b801112e619b411240118022198c73b80110c9e015401f846c80ab00442b7805528720cb42c74055804e04c403b80290022009c1f184371a2e08bc0d8403f8cca0046013950d00223afc03780550256049402b80770ade003401f82930d364854606403f801a0064002802d0c0a411403e8047007e19dc03281d480fb08fc0958b95017a08043ed80ea8023015403b8057000a15bc00883e3082e05b43ef819b01760502032d16100c9004603b8057000a0154037807106de05b42b7894d005a03d402c8143001a004202cc92d00b101d60b9892d01e501c60cf916102b901be1f1805700aa049403b812b000a105c0b6806f086230340ee406f80de015c03b816d29ee0bfa037c05700aa01dc092816d0ade3afc0818095013219ba033c14300b345840ad4057801e01560a483e28093001c0a1404582860e24003403381e60604267800d0066009201dc00f0d32000201bc159031100d630780b7272a0872019c03501e5008e071808a802706a491e816280231f7c009400f8046009c001802900021a5c019800b001e00440024033801a000c0118027008e002c0078005006601bc01b903b264a07aa01bc92d015d00d60fc80ae8047002c0118d0f006a009c001802903620f041114023804e008c01b801f0b16060201bc027004600d60029235001d008e0078005125a019a00fc0f324b20602008c92d015e062432c8010802724b405781890023087c82f400f800600a4000873f001e4cb41e5811a801f000c01381ee8017030c39f8001811e000c007800b00260044014801f0946000438e871b066e1a3434980bf0d5a099c0438075006a00ec0118aa316da015c27d4035800600340078029003e128c000871b0d2601d434686ad00b20044009839b006a021c36a871d017e199401b820f12f210d402a4037806e002c0068559038e17fc2fc85bd1e6e3d041ec8585046100de119806315c100d6006869304ce1a34356800b05ca0c6448684f9007608443328417038e1624373810c800301d40018029003e128c007800b00260044000839f074a00d4023800d004e222434680050c0201bc019807f207604142d08045028500ce0b88963031100060078003005200cc14587611d56007c251800b02ae424c2e185db0ea6049c02480a3006e13ec000891f041e225a024c033000600a4007828b2126002c00681570b86176c3a986ad009201660b18173263e06a2024c0030022003c009800b001a00cc13380290516424c0ab85c30bb61d4c356803b0d0e3aac0b5804901720674070809b042d0126001800d00520044013805900924c7c45080ae80b3051c0a2809f02bd00ce00f84a30006003c0058013008e009c0088029001a106434986912aba0e741d180050c021ab43a383a502ae01bc061820b0066170a00fc01f0006003c00580290b8e) (ReplayFast.packedGroup 5 0xde0058230806b002c62e403380163202018c00b07a900be0058b44805b002c5d7402b80162b72014c00b0a5500967b88000804708dc01e80428043010c00fc2370b1500761be80008033003c025401783fa2d82009c6630001003e336800080174334000400983ce01745884005846201cc0f440038cae000600380050006002436f8027000201140078184800b001406a8000801300340138003015d0016005800d004e000400180f1000a00240c2400b8002002c013801300060612009c00d00261aa400180048027009c00691610312060400280ad01e6006400f8025157641448fd852905ca176c09e8e9b2476078444c4005804e0112001c0190006005c0098004802f007400c8003251a22842d388f9031e005c4ea81a8803b00640018005a2c20342001c0190086000c0289161029a227c0ab933102f5000e00991610299000601380030002003400280af033e090c013800d015e067c00381810006176c92c88588003001c0009161004e0624019819e8037038c2c54015800e010a002d1610001000e000802722c203ca000c001001e058400180191e4a00da001c15d0002056c0138185001a05540b0853b000607cc0a9833f039207fc01681d90d5e4d8414c86e6800700340aa81610a76052c36081ab22ea4e741d2801480030004001815d001a00b40b081550a7605a4016864f000a253421280368007006c0038002802b1ab409f87528007000c00a92a70061005610980148007009c00e8003005a008425480ed024100860018027003a008c0028767266a048401086ad0e8e19d4836870b04ce340c8344021800600ac01485db0ea60e9401081de8057009c0974029801a009c053825d025e08c410680508047003431090ff1db61ab4133932d00c20e941ce83a10ea60ce40dc93c08003008c34e8001004e007401a802a8047001c0b0814d001a00a40ae81550d3a008c0c984252a02205ca9c8046805300bc30786650c9e38fc01491a90063084c09f8598805f0014017815d0062011ca808037800e0532018c69d000a00bc0ae8161001a0554a9b84a3000e02240a6402f8d3a0004015c0270f6a00740028b3f040a41bc17281651142068c991815e8053086c02640138076000c014401184723dda007c06f001a003c00980110289004e0078009001a039c0bb818d0172058c0de813a801f002400386df0056003c031801903ae4a342d38012805700ac007c9d5001d00ae0c5817300be08ec998800e80232284004400f801207b4003806311420d1494681b30cca0412004c027006e00240e0822c801300dc0038181245a03cc2ed92590bf5001e0178057000e))) (q (ReplayFast.packedGroup 4 0x2c006800f00260024683801b19c900260038005001a180c0048037104e00d2004c00125de001c00780130896002c0068005104a0044012804f003a18dc0108559039e41340848f73129a07dc0048045007e33ac02380fa8023001c002800b001a003c0098a2700b628fa002c00b009a013c006800f000a001c0008013251a04e2002c0070026004401b8043046a417c2ff81cf000a26a444c844b0ab20404826400b801e00040058237046600440098a308017001c009813912c6001c0098139009a013c007802315fa00c444c87ca800303cc003800d00d20094001801d001e006457c81cf002e000407d800b01ca481c59c400b800208d402a8041005215840054017800e003c57c8013007600bc09a801700a100be003800f15f2004c01d802f00a62dcc00bc0c3046a112c2ac8017209900be0078110803303cc0038013005e00dc00c8007006e01a42d380132a4600ba02ac03b0d961d4200bc007002d00c600380528003007406e80db00620002028c013001a2e42012c2630049013e12f8024809b09640124047aace0a0c8d78904803b007401240098012011a024c03b1175011e579823515e90046025883c8017391c0088f82800b002c0024045801638f2020c00b11e100fe0058ab08003452c000403d92aa000201dc7550001) (q (ReplayFast.packedGroup 2 0x288a004c0071a150006001803b000a000401e88a1005900160038013003a000401d800f001a00140048bf717b2180c0258827211e2f2c01c8ac680130044002800b009a013c006800f0076004c0008009002e00cc97780390055005e00b92ef00b6001c02988991601005e0038d07117634ca004c007000a) (ReplayFast.packedGroup 1 0x3c0138013000600140058001001a0054004823500da001a005c001000a002c51d80491a5d002e002804b003e04445194007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39318 : (runProg 6 (evenMask 217) (s39318,get4 s39318 0) p39318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R Z7678 u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z4836 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z5506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z6538 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z4997,Z1056,Z1056⟩,⟨Z1827,Z5640,Z1827,Z1827⟩,⟨Z2752,Z6873,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z366 71),(R Z4486 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),Z5274,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1981 7),(R Z5772 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2924,Z7242,Z2924,Z2924⟩⟩,⟨⟨Z652,Z4702,Z652,Z652⟩,⟨Z1433,Z5395,Z1433,Z1433⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨Z3376,Z7478,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7748 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z4862 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,Z5545,Z1724,Z1724⟩,⟨Z2560,Z6654,Z2560,Z2560⟩⟩,⟨⟨Z287,Z4300,Z287,Z287⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5047,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1866 u108 108),Z5666,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2812 126),Z6940,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4532,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5317,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2019 71),Z5825,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7301,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4768 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5429,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6294,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3445,Z7533,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4024 u76 76) u112 112),(R Z7787 u108 108),(R u1 Z41 1)⟩,⟨Z958,(R Z4892 u76 76),Z958,Z958⟩,⟨Z1753,Z5584,Z1753,Z1753⟩,⟨(R u116 Z2645 116),Z6773,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4346,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5215 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z5693,Z1911,Z1911⟩,⟨Z2852,Z6987,Z2852,Z2852⟩⟩,⟨⟨(R Z515 u43 43),Z4578,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5344,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2048,Z5855,Z2048,Z2048⟩,⟨(R u126 Z3204 126),Z7365,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z758,(R Z4791 u76 76),Z758,Z758⟩,⟨(R u127 Z1583 127),Z5451,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6366,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3506,Z7582,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4108,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4949,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1789 u43 43),Z5609,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2706 116),(R Z6835 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z334,Z4430,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5247,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1951,(R Z5734 u112 112),Z1951,Z1951⟩,⟨Z2888,Z7182,Z2888,Z2888⟩⟩,⟨⟨Z621,(R Z4652 u112 112),Z621,Z621⟩,⟨Z1370,Z5367,Z1370,Z1370⟩,⟨(R Z2081 u112 112),Z6002,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3317,(R Z7440 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4815 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5483,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2425 u63 63),Z6438,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3633,Z7620,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7708 u108 108),(R u1 Z7 1)⟩,⟨Z882,(R (R Z4842 u76 76) u112 112),Z882,Z882⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4271,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,Z5016,Z1064,Z1064⟩,⟨Z1836,Z5648,Z1836,Z1836⟩,⟨Z2761,Z6903,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z4491,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),Z5289,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1990 7),Z5777,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z4714,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z5400 u112 112),Z1447,Z1447⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6174,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3384,Z7495,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u76 76),(R (R Z7755 u28 28) u108 108),(R u65 Z27 65)⟩,⟨Z908,(R Z4866 u76 76),Z908,Z908⟩,⟨Z1731,Z5562,Z1731,Z1731⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6698 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,Z4306,Z291,Z291⟩,⟨Z1108,Z5054,Z1108,Z1108⟩,⟨Z1879,Z5670,Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6953,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z483 74),Z4542,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1265 121),Z5323,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,Z5832,Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z7310 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4774 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z5435,Z1556,Z1556⟩,⟨Z2256,(R Z6310 u28 28),Z2256,Z2256⟩,⟨Z3469,(R Z7548 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4034 u76 76),(R Z7799 u108 108),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4901 u76 76),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1758,(R Z5591 u112 112),Z1758,Z1758⟩,⟨(R Z2665 u123 123),(R Z6789 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z4363,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1921,Z5698,Z1921,Z1921⟩,⟨(R u127 Z2856 127),(R Z6996 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4584,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u74 Z1322 74),Z5350,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2055,Z5866,Z2055,Z2055⟩,⟨(R u127 Z3247 127),(R Z7384 u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z771,(R Z4795 u76 76),Z771,Z771⟩,⟨Z1591,Z5459,Z1591,Z1591⟩,⟨Z2332,Z6382,Z2332,Z2332⟩,⟨Z3522,(R Z7590 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4192,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,Z4964,Z1025,Z1025⟩,⟨(R u107 Z1796 107),Z5613,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6843 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4447,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,Z5252,Z1191,Z1191⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7199,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z629,(R Z4659 u112 112),Z629,Z629⟩,⟨Z1384,Z5374,Z1384,Z1384⟩,⟨(R u57 Z2093 57),Z6018,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3322,Z7455,Z3322,Z3322⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4820 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1640,(R Z5488 u112 112),Z1640,Z1640⟩,⟨(R u107 Z2440 107),Z6462,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3644,(R Z7639 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R Z7723 u108 108),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z4846 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5525 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6574,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z266,(R Z4286 u112 112),Z266,Z266⟩,⟨Z1073,Z5030,Z1073,Z1073⟩,⟨Z1848,(R Z5656 u112 112),Z1848,Z1848⟩,⟨(R Z2769 u125 125),(R Z6913 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),Z4505,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1225 84),(R Z5295 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),Z5784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7272,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u74 Z683 74),Z4724,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5405,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2226 107),(R Z6194 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),(R Z7760 u28 28),(R u65 Z31 65)⟩,⟨Z917,(R (R Z4883 u76 76) u112 112),Z917,Z917⟩,⟨Z1740,(R Z5568 u112 112),Z1740,Z1740⟩,⟨(R u116 Z2599 116),Z6725,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z295,Z4322,Z295,Z295⟩,⟨Z1121,(R Z5201 u112 112),Z1121,Z1121⟩,⟨Z1895,Z5683,Z1895,Z1895⟩,⟨Z2828,Z6965,Z2828,Z2828⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4560,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u121 Z1274 121),Z5330,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2035,(R Z5839 u112 112),Z2035,Z2035⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7333 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4779 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1565,Z5441,Z1565,Z1565⟩,⟨Z2260,Z6330,Z2260,Z2260⟩,⟨Z3475,(R Z7557 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4044 u76 76),(R Z7823 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z4935,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1762,Z5596,Z1762,Z1762⟩,⟨(R u116 Z2697 116),Z6800,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4396 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,Z5709,Z1925,Z1925⟩,⟨Z2863,(R Z7012 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z555,Z4631,Z555,Z555⟩,⟨Z1353,(R Z5356 u112 112),Z1353,Z1353⟩,⟨Z2068,Z5970,Z2068,Z2068⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7405,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z778,(R Z4803 u76 76),Z778,Z778⟩,⟨(R u127 Z1597 127),(R Z5466 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6406,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4222,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1041,Z4977,Z1041,Z1041⟩,⟨(R u107 Z1808 107),Z5626,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,Z6858,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4464,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z5258,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1969,(R Z5761 u112 112),Z1969,Z1969⟩,⟨(R u116 Z2909 116),Z7209,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z637,(R Z4668 u112 112),Z637,Z637⟩,⟨(R Z1392 u123 123),Z5378,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 Z2115 121),Z6046,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7462,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),(R Z4824 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1653 u94 94),(R Z5492 u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2459,Z6498,Z2459,Z2459⟩,⟨Z3651,Z7654,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R Z7741 u28 28),(R u1 Z18 1)⟩,⟨Z897,(R Z4853 u76 76),Z897,Z897⟩,⟨Z1713,Z5529,Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z6610,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z4294,Z270,Z270⟩,⟨Z1077,(R Z5040 u112 112),Z1077,Z1077⟩,⟨(R u116 Z1856 116),Z5660,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2803 126),Z6921,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4514,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1232,Z5308,Z1232,Z1232⟩,⟨(R u71 Z2012 71),(R Z5819 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z7280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4741 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,Z5412,Z1487,Z1487⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6222,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3427,(R Z7518 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,(R Z4004 u76 76),Z7776,Z35⟩,⟨(R u84 Z945 84),(R (R Z4887 u76 76) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1749,Z5574,Z1749,Z1749⟩,⟨Z2632,Z6753,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z4338,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),Z5210,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1902,(R Z5688 u112 112),Z1902,Z1902⟩,⟨Z2838,Z6976,Z2838,Z2838⟩⟩,⟨⟨(R u74 Z491 74),Z4568,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 Z1280 121),Z5337,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,(R Z5845 u112 112),Z2042,Z2042⟩,⟨(R u116 Z3115 116),(R Z7356 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4786 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u63 63),(R Z5447 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2267 u43 43),Z6350,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3500,Z7570,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4945 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1766,Z5603,Z1766,Z1766⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6814 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4415,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5715,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2868 127),(R Z7023 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z609,Z4643,Z609,Z609⟩,⟨(R (R Z1362 u28 28) u155 155),Z5360,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R Z2077 u112 112),Z5986,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7418,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z783,(R Z4808 u76 76),Z783,Z783⟩,⟨Z1614,Z5470,Z1614,Z1614⟩,⟨(R Z2347 u125 125),Z6422,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3610,Z7606,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z194,Z4231,Z194,Z194⟩,⟨Z1049,Z4991,Z1049,Z1049⟩,⟨Z1820,(R Z5632 u112 112),Z1820,Z1820⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6865 u108 108),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),Z4475,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),Z5269,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1974 u110 110),(R Z5768 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z2916 116),(R Z7223 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z646,Z4686,Z646,Z646⟩,⟨(R u84 Z1425 84),Z5391,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6062 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3359,(R Z7470 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4831 u76 76) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1658 u94 94),Z5497,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6514,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3668,Z7666,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R Z7691 u28 28),(R u1 Z4 1)⟩,⟨Z859,(R Z4838 u76 76),Z859,Z859⟩,⟨(R u65 Z1689 65),Z5509,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z6542 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,Z4999,Z1058,Z1058⟩,⟨Z1829,Z5641,Z1829,Z1829⟩,⟨Z2755,(R Z6874 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z367 71),(R Z4487 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,Z5275,Z1217,Z1217⟩,⟨(R u7 Z1984 7),Z5774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2928,(R Z7244 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z654,Z4703,Z654,Z654⟩,⟨(R u84 Z1435 84),(R Z5397 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6082,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7479 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3895 u76 76),(R Z7749 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z4863 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,Z5547,Z1726,Z1726⟩,⟨Z2570,(R Z6658 u108 108),Z2570,Z2570⟩⟩,⟨⟨Z288,Z4302,Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5048,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨(R u126 Z2813 126),(R Z6942 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u74 Z472 74),Z4535,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1248 57),Z5319,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2021 71),Z5826,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7304,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4770 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5431,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2253,Z6298,Z2253,Z2253⟩,⟨Z3446,Z7540,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4028 u76 76),Z7788,(R u1 Z42 1)⟩,⟨Z969,(R Z4896 u76 76),Z969,Z969⟩,⟨Z1755,Z5587,Z1755,Z1755⟩,⟨(R u116 Z2649 116),(R Z6783 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4350,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z5694,Z1914,Z1914⟩,⟨(R u127 Z2853 127),(R Z6988 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z518 u43 43),Z4581,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z5345 u112 112),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2052,Z5858,Z2052,Z2052⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7370,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z761,(R (R Z4792 u76 76) u112 112),Z761,Z761⟩,⟨(R u127 Z1586 127),Z5452,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6370,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3517,(R Z7584 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4950,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1790 u43 43),(R Z5610 u112 112),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6840 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4440,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5248,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1954,(R Z5736 u112 112),Z1954,Z1954⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7188,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z623,(R Z4654 u112 112),Z623,Z623⟩,⟨Z1373,Z5368,Z1373,Z1373⟩,⟨(R Z2082 u112 112),Z6006,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3318,(R Z7447 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4816 u76 76),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1637,Z5484,Z1637,Z1637⟩,⟨(R (R Z2426 u43 43) u63 63),Z6446,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3635,(R Z7623 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,(R Z7714 u108 108),(R u1 Z11 1)⟩,⟨Z883,(R Z4843 u76 76),Z883,Z883⟩,⟨(R u65 Z1698 65),Z5521,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),(R Z6558 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z247,Z4273,Z247,Z247⟩,⟨Z1067,Z5017,Z1067,Z1067⟩,⟨(R (R Z1839 u52 52) u164 164),Z5650,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2764,Z6905,Z2764,Z2764⟩⟩,⟨⟨Z386,Z4492,Z386,Z386⟩,⟨Z1222,Z5290,Z1222,Z1222⟩,⟨(R u7 Z1992 7),Z5780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7259,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z4716,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5401 u112 112),Z1461,Z1461⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6178,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3385,(R Z7497 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u76 76),(R Z7756 u28 28),(R u65 Z28 65)⟩,⟨Z909,(R (R Z4876 u76 76) u112 112),Z909,Z909⟩,⟨Z1734,Z5564,Z1734,Z1734⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6717,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,Z4307,Z292,Z292⟩,⟨Z1112,Z5193,Z1112,Z1112⟩,⟨Z1885,(R Z5680 u112 112),Z1885,Z1885⟩,⟨Z2821,(R Z6955 u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z484 74),Z4543,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u121 Z1268 121),Z5324,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2031,Z5833,Z2031,Z2031⟩,⟨(R u57 Z3022 57),Z7314,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4776 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,(R Z5436 u112 112),Z1558,Z1558⟩,⟨Z2257,Z6318,Z2257,Z2257⟩,⟨Z3470,Z7552,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4036 u76 76),Z7803,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4925,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1759,Z5592,Z1759,Z1759⟩,⟨(R u116 Z2693 116),Z6794,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4364,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5223,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1922,Z5700,Z1922,Z1922⟩,⟨(R u127 Z2859 127),(R (R Z6997 u28 28) u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4622 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u74 Z1328 74),Z5352,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2057,Z5869,Z2057,Z2057⟩,⟨(R u127 Z3257 127),Z7385,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z774,(R Z4796 u76 76),Z774,Z774⟩,⟨(R u127 Z1592 127),Z5461,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2334,(R Z6386 u108 108),Z2334,Z2334⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4194,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1028,Z4967,Z1028,Z1028⟩,⟨(R u107 Z1799 107),Z5614,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6844 u28 28) u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4451,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,Z5253,Z1196,Z1196⟩,⟨Z1962,Z5747,Z1962,Z1962⟩,⟨(R u116 Z2905 116),Z7203,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z631,(R Z4660 u112 112),Z631,Z631⟩,⟨(R Z1389 u123 123),(R Z5375 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u57 Z2100 57),Z6026,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z7456,Z3326,Z3326⟩⟩,⟨⟨Z811,(R Z4821 u76 76),Z811,Z811⟩,⟨Z1642,(R Z5489 u112 112),Z1642,Z1642⟩,⟨(R u127 Z2441 127),Z6466,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3645,(R Z7646 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7729 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R Z4847 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),Z5526,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6578,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,(R Z4287 u112 112),Z267,Z267⟩,⟨Z1074,Z5034,Z1074,Z1074⟩,⟨(R u116 Z1850 116),Z5657,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2770 u125 125),Z6918,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4506,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1226 84),(R Z5296 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1997 7),Z5786,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z7274 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4735 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5406,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2228 107),Z6210,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3422,(R Z7508 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3992 u76 76),(R (R Z7765 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R Z4884 u76 76) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1743,(R Z5569 u112 112),Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z6727 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z296,Z4329,Z296,Z296⟩,⟨(R Z1123 u94 94),Z5202,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1897,Z5684,Z1897,Z1897⟩,⟨Z2829,(R Z6967 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4562 u112 112),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u121 Z1276 121),(R Z5333 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,(R Z5840 u112 112),Z2036,Z2036⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7337,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4780 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1574,Z5443,Z1574,Z1574⟩,⟨Z2261,(R Z6334 u108 108),Z2261,Z2261⟩,⟨Z3489,(R Z7563 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R Z7833 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z4937,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1763,Z5598,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6802 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4399,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5235,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,(R Z5710 u112 112),Z1928,Z1928⟩,⟨Z2864,Z7016,Z2864,Z2864⟩⟩,⟨⟨Z564,Z4632,Z564,Z564⟩,⟨Z1355,Z5357,Z1355,Z1355⟩,⟨Z2069,Z5974,Z2069,Z2069⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7407 u108 108),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z779,(R Z4805 u76 76),Z779,Z779⟩,⟨(R u127 Z1598 127),Z5467,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6410 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3548,(R Z7596 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4226 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1044,Z4979,Z1044,Z1044⟩,⟨Z1814,Z5628,Z1814,Z1814⟩,⟨Z2735,(R Z6859 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4470,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R Z5261 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1971 u110 110),Z5762,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z2910 116),(R Z7211 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z638,Z4675,Z638,Z638⟩,⟨(R Z1393 u123 123),Z5379,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 Z2117 121),Z6050,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R Z7464 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R Z4826 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u94 94),Z5494,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2461,Z6502,Z2461,Z2461⟩,⟨Z3661,Z7660,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R Z7742 u28 28),(R u65 Z19 65)⟩,⟨Z899,(R Z4857 u76 76),Z899,Z899⟩,⟨Z1718,Z5530,Z1718,Z1718⟩,⟨(R u121 Z2550 121),(R Z6614 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z271,Z4295,Z271,Z271⟩,⟨Z1079,Z5042,Z1079,Z1079⟩,⟨Z1857,Z5661,Z1857,Z1857⟩,⟨(R u126 Z2806 126),(R Z6922 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4528 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5310,Z1235,Z1235⟩,⟨(R u71 Z2013 71),(R Z5820 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z7283 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4744 u76 76) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1490,Z5413,Z1490,Z1490⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6230,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3428,(R Z7525 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u76 76),Z7782,(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R Z4889 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1750,Z5575,Z1750,Z1750⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6754 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),Z5211,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1903,(R Z5689 u112 112),Z1903,Z1903⟩,⟨Z2848,(R Z6978 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4570,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1282,Z5338,Z1282,Z1282⟩,⟨Z2044,(R Z5847 u112 112),Z2044,Z2044⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7357 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4787 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,Z5448,Z1580,Z1580⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨Z3501,Z7572,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4098,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4946,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1771,Z5604,Z1771,Z1771⟩,⟨(R u116 Z2703 116),Z6818,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4416,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),Z5243,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5725 u112 112),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2869 127),Z7026,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨(R (R Z1363 u28 28) u155 155),Z5361,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2078 u112 112),(R Z5990 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u126 Z3301 126),(R Z7419 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z787,(R Z4811 u76 76),Z787,Z787⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5471,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,⟨Z3611,Z7612,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4239,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z4992,Z1051,Z1051⟩,⟨Z1822,(R Z5634 u112 112),Z1822,Z1822⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6869,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z363 71),Z4476,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R Z5270 u112 112),Z1210,Z1210⟩,⟨(R Z1975 u110 110),(R Z5769 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2920,Z7227,Z2920,Z2920⟩⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨Z1427,Z5392,Z1427,Z1427⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6066,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3372,Z7474,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),(R Z4832 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6518 u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3689,Z7673,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R (R Z7693 u28 28) u108 108),(R u1 Z5 1)⟩,⟨Z864,(R Z4839 u76 76),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5515,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z6546 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4256,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,Z5000,Z1060,Z1060⟩,⟨Z1831,Z5644,Z1831,Z1831⟩,⟨Z2757,Z6901,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),Z4489,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R Z5285 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),Z5775,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z7251 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z4704,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5398 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z6086 u108 108),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3380,Z7489,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3966,(R (R Z7750 u28 28) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R Z4864 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,Z5548,Z1729,Z1729⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6662,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,Z4303,Z289,Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5049,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1873,Z5668,Z1873,Z1873⟩,⟨(R u126 Z2815 126),(R Z6949 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4539,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u57 Z1250 57),(R Z5320 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2022 71),Z5829,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7308,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4772 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨Z2254,Z6302,Z2254,Z2254⟩,⟨Z3447,(R Z7542 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u76 76),(R Z7791 u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z4898 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1756,Z5588,Z1756,Z1756⟩,⟨Z2651,Z6787,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z4351,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5218,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,Z5695,Z1919,Z1919⟩,⟨Z2854,(R Z6993 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z519 u43 43),Z4582,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z5346,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2053,Z5860,Z2053,Z2053⟩,⟨(R u127 Z3245 127),Z7371,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z768,(R Z4793 u76 76),Z768,Z768⟩,⟨(R u127 Z1588 127),Z5454,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6374,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),Z4954,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u43 43),Z5611,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6841 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4441 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5250,Z1182,Z1182⟩,⟨Z1956,Z5740,Z1956,Z1956⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7192 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z625,(R Z4655 u112 112),Z625,Z625⟩,⟨Z1378,Z5369,Z1378,Z1378⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨Z3319,(R Z7448 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z808 u112 112),(R Z4818 u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1638,Z5485,Z1638,Z1638⟩,⟨(R u107 Z2438 107),Z6450,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R Z7719 u108 108),(R u1 Z12 1)⟩,⟨Z884,(R Z4844 u76 76),Z884,Z884⟩,⟨(R u65 Z1700 65),Z5522,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z6566 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z261,Z4275,Z261,Z261⟩,⟨Z1070,Z5018,Z1070,Z1070⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨(R Z2766 u125 125),Z6906,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z387,Z4494,Z387,Z387⟩,⟨Z1223,(R Z5292 u112 112),Z1223,Z1223⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z7265,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z679 74),Z4722,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1464,Z5403,Z1464,Z1464⟩,⟨(R u74 Z2171 74),Z6182,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3386,(R Z7502 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u76 76),(R Z7758 u28 28),(R u65 Z29 65)⟩,⟨Z910,(R Z4877 u76 76),Z910,Z910⟩,⟨Z1735,(R Z5566 u112 112),Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z6719,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z293,Z4308,Z293,Z293⟩,⟨Z1114,Z5196,Z1114,Z1114⟩,⟨Z1893,Z5681,Z1893,Z1893⟩,⟨Z2825,Z6959,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z485 74),Z4546,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2032,Z5835,Z2032,Z2032⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4777 u76 76) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1559,Z5437,Z1559,Z1559⟩,⟨Z2258,Z6322,Z2258,Z2258⟩,⟨Z3471,(R Z7553 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4038 u76 76),(R Z7808 u108 108),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4929,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1760,Z5593,Z1760,Z1760⟩,⟨(R u116 Z2695 116),Z6795,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4376,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5227,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨(R u127 Z2860 127),Z7003,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z551,(R Z4624 u112 112),Z551,Z551⟩,⟨(R Z1336 u94 94),Z5353,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2059,Z5954,Z2059,Z2059⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7387,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z775,(R Z4797 u76 76),Z775,Z775⟩,⟨(R u127 Z1594 127),Z5462,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2336,Z6390,Z2336,Z2336⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z163,Z4196,Z163,Z163⟩,⟨Z1032,Z4973,Z1032,Z1032⟩,⟨(R u107 Z1802 107),Z5615,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6850,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4462,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z5255,Z1197,Z1197⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨Z2907,Z7204,Z2907,Z2907⟩⟩,⟨⟨Z632,(R Z4662 u112 112),Z632,Z632⟩,⟨(R Z1390 u123 123),Z5376,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u57 Z2102 57),Z6034,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3328,(R Z7457 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),(R Z4822 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,(R Z5490 u112 112),Z1649,Z1649⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6478 u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3647,(R Z7647 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R Z7735 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z4849 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,Z5527,Z1706,Z1706⟩,⟨(R u121 Z2544 121),(R Z6586 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,(R Z4288 u112 112),Z268,Z268⟩,⟨Z1075,(R Z5036 u112 112),Z1075,Z1075⟩,⟨Z1851,Z5658,Z1851,Z1851⟩,⟨(R Z2771 u125 125),Z6919,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4507,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1227 84),Z5301,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2007 71),(R Z5817 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z7278,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4737 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1484,Z5408,Z1484,Z1484⟩,⟨(R u107 Z2230 107),Z6214,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3424,Z7513,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3996 u76 76),Z7769,(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R Z4885 u76 76) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1744,(R Z5570 u112 112),Z1744,Z1744⟩,⟨Z2611,Z6748,Z2611,Z2611⟩⟩,⟨⟨Z297,Z4331,Z297,Z297⟩,⟨(R Z1124 u94 94),Z5204,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨Z2831,(R Z6972 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z4564 u112 112),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u121 Z1277 121),Z5334,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,(R Z5841 u112 112),Z2038,Z2038⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7347,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4781 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1577 u63 63),Z5444,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2262,Z6338,Z2262,Z2262⟩,⟨Z3491,Z7567,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4074,(R Z7845 u108 108),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4940,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1764,Z5600,Z1764,Z1764⟩,⟨(R u116 Z2700 116),(R Z6808 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4403,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5237,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1931,Z5713,Z1931,Z1931⟩,⟨(R u127 Z2865 127),(R Z7018 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4636,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z1358,Z5358,Z1358,Z1358⟩,⟨Z2072,Z5978,Z2072,Z2072⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7413 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z780,(R (R Z4806 u76 76) u112 112),Z780,Z780⟩,⟨Z1600,Z5468,Z1600,Z1600⟩,⟨(R (R Z2345 u110 110) u125 125),Z6414,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3550,Z7599,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4227 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1046,Z4985,Z1046,Z1046⟩,⟨Z1818,Z5629,Z1818,Z1818⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6863,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z344 7),Z4473,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z5265,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1972 u110 110),Z5765,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2913,(R Z7217 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z641,Z4679,Z641,Z641⟩,⟨Z1421,Z5380,Z1421,Z1421⟩,⟨(R u121 Z2119 121),Z6054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z7468,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z4828 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u94 94),Z5495,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2463,Z6506,Z2463,Z2463⟩,⟨Z3663,Z7661,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7743 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z4860 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1720,Z5540,Z1720,Z1720⟩,⟨(R u121 Z2551 121),Z6634,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z284,Z4298,Z284,Z284⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨(R u116 Z1860 116),Z5664,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2807 126),Z6923,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4530,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5315,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),(R Z5821 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7295,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5415,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6242,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3441,(R Z7526 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u76 76),(R Z7783 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z4890 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1751,Z5579,Z1751,Z1751⟩,⟨(R u116 Z2640 116),Z6758,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4342 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5212,Z1129,Z1129⟩,⟨Z1905,(R Z5690 u112 112),Z1905,Z1905⟩,⟨(R Z2849 u63 63),Z6983,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z493,Z4571,Z493,Z493⟩,⟨Z1288,Z5340,Z1288,Z1288⟩,⟨Z2046,(R Z5848 u112 112),Z2046,Z2046⟩,⟨(R u126 Z3200 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4788 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1581,Z5449,Z1581,Z1581⟩,⟨Z2310,Z6358,Z2310,Z2310⟩,⟨Z3503,Z7577,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),Z4947,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1787 u43 43),Z5605,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2704 116),Z6823,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5244,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5730,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2874,(R Z7027 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z618,(R Z4650 u112 112),Z618,Z618⟩,⟨(R (R Z1364 u28 28) u155 155),Z5363,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2079,Z5994,Z2079,Z2079⟩,⟨(R u126 Z3303 126),Z7428,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z798,(R Z4813 u76 76),Z798,Z798⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5481 u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2403,Z6430,Z2403,Z2403⟩,⟨Z3613,Z7618,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4243,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z4995 u112 112),Z1053,Z1053⟩,⟨Z1823,(R Z5636 u112 112),Z1823,Z1823⟩,⟨Z2748,(R Z6870 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z364 71),Z4482,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z5272,Z1212,Z1212⟩,⟨(R Z1976 u110 110),(R Z5770 u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 Z2921 116),(R Z7228 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z649,Z4695,Z649,Z649⟩,⟨(R u84 Z1429 84),Z5393,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2126 121),Z6070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7475 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z853 65),(R Z4834 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z5503,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6530,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3690,(R Z7674 u108 108),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,Z7699,(R u1 Z6 1)⟩,⟨Z871,(R Z4841 u76 76),Z871,Z871⟩,⟨(R u65 Z1694 65),Z5517,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R Z6550 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4266,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,Z5010,Z1062,Z1062⟩,⟨Z1833,Z5645,Z1833,Z1833⟩,⟨Z2758,Z6902,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),Z4490,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),Z5287,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),Z5776,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7252 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4711,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1443 u76 76),(R Z5399 u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),Z6098,(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3976 u76 76),(R Z7754 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z4865 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1730,Z5549,Z1730,Z1730⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6674 u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,Z4305,Z290,Z290⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5052,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z5669,Z1876,Z1876⟩,⟨(R u126 Z2816 126),Z6950,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 Z476 74),Z4540,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1251 57),Z5321,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2023 71),Z5830,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7309,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4773 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5433,Z1554,Z1554⟩,⟨Z2255,Z6306,Z2255,Z2255⟩,⟨Z3449,Z7546,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4031 u76 76),Z7798,(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z4899 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1757,Z5590,Z1757,Z1757⟩,⟨Z2658,Z6788,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5219,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1920,Z5696,Z1920,Z1920⟩,⟨Z2855,(R Z6995 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u107 Z535 107),Z4583,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u74 Z1317 74),Z5348,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2054,Z5864,Z2054,Z2054⟩,⟨(R u127 Z3246 127),Z7383,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z770,(R Z4794 u76 76),Z770,Z770⟩,⟨(R u127 Z1589 127),(R Z5457 u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6378,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4190,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨(R u107 Z1793 107),Z5612,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2709 116),(R Z6842 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4442 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,(R Z5251 u112 112),Z1184,Z1184⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7196,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z628,(R Z4658 u112 112),Z628,Z628⟩,⟨Z1379,Z5371,Z1379,Z1379⟩,⟨(R u57 Z2089 57),(R Z6014 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R (R Z7449 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4819 u76 76) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1639,Z5486,Z1639,Z1639⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6454 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3642,Z7637,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,Z7720,(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z4845 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1701 65),Z5524,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6570,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z263,Z4282,Z263,Z263⟩,⟨Z1072,Z5019,Z1072,Z1072⟩,⟨(R u116 Z1847 116),Z5655,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2767 u125 125),Z6911,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4500,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5294 u112 112),Z1224,Z1224⟩,⟨(R u7 Z1995 7),Z5783,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7266,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,Z4723,Z680,Z680⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5404,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6190,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3388,Z7503,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3988 u76 76),(R (R Z7759 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z915,(R Z4881 u76 76),Z915,Z915⟩,⟨Z1739,(R Z5567 u112 112),Z1739,Z1739⟩,⟨(R u116 Z2598 116),Z6720,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z294,Z4316,Z294,Z294⟩,⟨Z1118,Z5200,Z1118,Z1118⟩,⟨Z1894,Z5682,Z1894,Z1894⟩,⟨Z2826,(R Z6961 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u74 Z486 74),Z4548,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1271 121),Z5328,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,(R Z5838 u112 112),Z2033,Z2033⟩,⟨Z3071,Z7326,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z736 71),(R Z4778 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1564,Z5438,Z1564,Z1564⟩,⟨Z2259,Z6326,Z2259,Z2259⟩,⟨Z3472,Z7554,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4042 u76 76),(R Z7814 u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4932,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1761,Z5595,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6796 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4379,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5228 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z5705,Z1924,Z1924⟩,⟨(R u127 Z2862 127),Z7010,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z553,Z4628,Z553,Z553⟩,⟨Z1341,Z5355,Z1341,Z1341⟩,⟨Z2062,Z5962,Z2062,Z2062⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7401 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z777,(R Z4801 u76 76),Z777,Z777⟩,⟨(R u127 Z1595 127),Z5465,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2339,Z6398,Z2339,Z2339⟩,⟨Z3546,(R (R Z7593 u28 28) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4211,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1038,Z4975,Z1038,Z1038⟩,⟨(R u107 Z1805 107),(R Z5625 u112 112),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2713 116),Z6856,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4463,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,Z5256,Z1202,Z1202⟩,⟨Z1966,Z5750,Z1966,Z1966⟩,⟨Z2908,(R Z7205 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z635,(R Z4666 u112 112),Z635,Z635⟩,⟨(R Z1391 u123 123),Z5377,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6042,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3351,Z7458,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R Z4823 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,(R Z5491 u112 112),Z1651,Z1651⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6494 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3649,(R (R Z7648 u28 28) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R (R Z7737 u28 28) u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R (R Z4852 u76 76) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6602,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z4291,Z269,Z269⟩,⟨Z1076,(R Z5038 u112 112),Z1076,Z1076⟩,⟨(R u116 Z1854 116),Z5659,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2800 126),Z6920,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4508,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1228,Z5305,Z1228,Z1228⟩,⟨(R u71 Z2010 71),(R Z5818 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),(R Z7279 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z705,(R Z4739 u76 76),Z705,Z705⟩,⟨Z1485,Z5410,Z1485,Z1485⟩,⟨(R u107 Z2233 107),(R Z6218 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3425,Z7516,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4002 u76 76),Z7770,(R u65 Z34 65)⟩,⟨Z943,(R (R Z4886 u76 76) u112 112),Z943,Z943⟩,⟨Z1746,Z5572,Z1746,Z1746⟩,⟨Z2613,Z6749,Z2613,Z2613⟩⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨(R Z1126 u94 94),Z5206,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1900,(R Z5687 u112 112),Z1900,Z1900⟩,⟨Z2832,Z6973,Z2832,Z2832⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4566,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u121 Z1279 121),Z5336,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,(R Z5843 u112 112),Z2041,Z2041⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7348,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4782 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1578 u63 63),Z5446,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2264 u43 43),Z6346,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3498,(R Z7568 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4076,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1010 84),Z4942,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,Z5602,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6812,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4408,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z5239,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1937,Z5714,Z1937,Z1937⟩,⟨(R u127 Z2866 127),Z7022,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z599,Z4642,Z599,Z599⟩,⟨Z1360,Z5359,Z1360,Z1360⟩,⟨Z2075,Z5982,Z2075,Z2075⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7417,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z782,(R Z4807 u76 76),Z782,Z782⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R (R Z2346 u110 110) u125 125),Z6418,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3608,Z7605,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4228 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1047,Z4989,Z1047,Z1047⟩,⟨Z1819,Z5630,Z1819,Z1819⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6864,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),Z4474,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1208 u20 20),Z5266,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1973,Z5766,Z1973,Z1973⟩,⟨Z2914,Z7221,Z2914,Z2914⟩⟩,⟨⟨Z644,Z4683,Z644,Z644⟩,⟨(R u84 Z1422 84),(R Z5390 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6058,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3357,Z7469,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z847 65),(R Z4830 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u94 94),Z5496,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2472,Z6510,Z2472,Z2472⟩,⟨Z3665,(R Z7663 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7744 u28 28) u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R (R Z4861 u76 76) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,(R Z5544 u112 112),Z1723,Z1723⟩,⟨Z2556,(R Z6638 u108 108),Z2556,Z2556⟩⟩,⟨⟨Z286,Z4299,Z286,Z286⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨(R u116 Z1863 116),(R Z5665 u112 112),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2809 126),Z6926,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4531,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5316,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),Z5823,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7297 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4749 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5419,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6270,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3443,(R (R Z7527 u28 28) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4022 u76 76) u112 112),Z7784,(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z4891 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1752,Z5582,Z1752,Z1752⟩,⟨(R u116 Z2642 116),Z6764,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4344 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5214,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,(R Z5691 u112 112),Z1909,Z1909⟩,⟨(R Z2850 u63 63),Z6986,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z514,Z4576,Z514,Z514⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5342,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2047,(R Z5850 u112 112),Z2047,Z2047⟩,⟨(R u126 Z3201 126),Z7364,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4789 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1582,Z5450,Z1582,Z1582⟩,⟨Z2313,(R Z6362 u28 28),Z2313,Z2313⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4106,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4948,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6833,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4427,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z5245,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5732 u112 112),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2878,(R Z7033 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z620,(R Z4651 u112 112),Z620,Z620⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5366 u112 112),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R Z2080 u112 112),Z5998,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u126 Z3305 126),Z7438,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4814 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5482,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2423 u43 43),(R Z6434 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3632,(R Z7619 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z4996,Z1054,Z1054⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨Z2749,Z6871,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z365 71),(R Z4485 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),Z5273,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,(R Z5771 u112 112),Z1977,Z1977⟩,⟨(R u116 Z2923 116),Z7232,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z651,Z4699,Z651,Z651⟩,⟨(R u84 Z1431 84),Z5394,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R Z4835 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6534 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3691,Z7675,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39318 ok39318)
