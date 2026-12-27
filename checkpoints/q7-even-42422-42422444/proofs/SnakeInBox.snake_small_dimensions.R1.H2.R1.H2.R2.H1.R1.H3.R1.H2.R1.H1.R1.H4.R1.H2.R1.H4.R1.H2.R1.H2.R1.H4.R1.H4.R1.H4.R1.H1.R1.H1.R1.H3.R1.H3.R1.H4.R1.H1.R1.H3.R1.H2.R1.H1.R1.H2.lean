import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s18732 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1026920777309962294) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925158) (lf 8855473106447699329120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62129856716849) (lf 83567984459800)) (node (node (lf 151734483877909) (lf 963880277192015930) (lf 151734483877909) (lf 151734483877909)) (node (lf 15235342531) (lf 130854232850542) (lf 15235342531) (lf 15235342531)) (lf 17248952545) (lf 1026906483658801180)) (node (node (lf 12013887651) (lf 105560230543424) (lf 12013887651) (lf 12013887651)) (node (lf 1008921229322158224) (lf 6494019610548032061466) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3424615) (lf 819749694074175532)) (node (node (lf 8707709976289488486540) (lf 131948912263244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6913040483) (lf 1116991672963498036) (lf 7084369478396991160372))) (node (node (node (lf 11074117765) (lf 8265042165009354391606) (lf 11074117765) (lf 11074117765)) (node (lf 16711622837) (lf 1117024657439916144) (lf 16711622837) (lf 16711622837)) (lf 2023635) (lf 1080947480969445400)) (node (node (lf 118209782145171) (lf 117653784674362) (lf 118209782145171) (lf 118209782145171)) (node (lf 1035941177416278210) (lf 882787999732498444) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 3227941) (lf 8265042150715703230492)) (node (node (lf 15369281669) (lf 1080969471202246720) (lf 15369281669) (lf 15369281669)) (node (lf 188024407965783) (lf 1071957877793341482) (lf 188024407965783) (lf 188024407965783)) (lf 3424633) (lf 7379562415175108132908)) (node (node (lf 11879702701) (lf 131948912394316) (lf 11879702701) (lf 11879702701)) (lf 125909316706469) (lf 105562445021248) (lf 1080962874132086836))) (node (node (node (lf 147337511141389) (lf 9150548930943806783542) (lf 147337511141389) (lf 147337511141389)) (node (lf 69823350956091) (lf 16845947030) (lf 69823350956091) (lf 69823350956091)) (lf 8523800631) (lf 774704903854850076)) (node (node (lf 10268876937) (lf 125351439925306) (lf 10268876937) (lf 10268876937)) (node (lf 1646729) (lf 1071957875780075532) (lf 1646729) (lf 1646729)) (lf 3522871) (lf 963856089278496796)) (node (node (lf 1450151) (lf 963880279876485192) (lf 1450151) (lf 1450151)) (lf 1646745) (lf 83572212318232) (lf 963864884029259820)) (node (node (lf 12282388627) (lf 1026938369899003990) (lf 12282388627) (lf 12282388627)) (lf 135805189808295) (lf 136348770959436) (lf 963869282075770932))) (node (node (node (lf 113261375783050) (lf 1035927976967716918) (lf 113261375783050) (lf 113261375783050)) (node (lf 12953575609) (lf 909804099670196236) (lf 12953575609) (lf 12953575609)) (lf 2039993) (lf 819740897981153308)) (node (node (lf 12953297041) (lf 963875879145537600) (lf 12953297041) (lf 12953297041)) (node (lf 14966972619) (lf 792727002972291114) (lf 14966972619) (lf 14966972619)) (lf 3162443) (lf 8486529180390187106332)) (node (node (lf 163834346553387) (lf 1080973869248757832) (lf 163834346553387) (lf 163834346553387)) (lf 53332690034775) (lf 900814492802809900) (lf 8412724198492798189612)) (node (node (lf 846777897163456660) (lf 123153758814298) (lf 846777897163456660) (lf 846777897163456660)) (lf 1630361895557480490) (lf 7379400274593406222360) (lf 1080962874132348980)))) (node (node (node (node (lf 1204363) (lf 1116992771199549494) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 1080987064327864416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175194349) (lf 864774696439644184)) (node (node (lf 12147925139) (lf 109958276907066) (lf 12147925139) (lf 12147925139)) (node (lf 55530505183301) (lf 909834885995774020) (lf 55530505183301) (lf 55530505183301)) (lf 3318163) (lf 1116978477548388380)) (node (node (lf 55528894341157) (lf 8412724209487914467392) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107619411) (lf 909820594357878826) (lf 6107619411) (lf 6107619411)) (lf 3457387) (lf 8264961094718503436332)) (node (node (lf 11745452199) (lf 1035951066443415628) (lf 11745452199) (lf 11745452199)) (lf 15369789635) (lf 123157516910646) (lf 8264961099116549947444))) (node (node (node (lf 13221798021) (lf 963870381587398710) (lf 13221798021) (lf 13221798021)) (node (lf 34638576050203) (lf 16845684872) (lf 34638576050203) (lf 34638576050203)) (lf 2056371) (lf 1080947480969560088)) (node (node (lf 117659959230615) (lf 123151745499194) (lf 117659959230615) (lf 117659959230615)) (node (lf 1646665) (lf 6272586616372495335436) (lf 1646665) (lf 1646665)) (lf 3309867) (lf 963856087936237596)) (node (node (lf 125906229436549) (lf 109957203198024) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430036119) (lf 909828291610361904) (lf 14430036119) (lf 14430036119)) (lf 3539321) (lf 8412580083304722071596)) (node (node (lf 132504104607917) (lf 136347898544204) (lf 132504104607917) (lf 132504104607917)) (lf 1612353545167495266) (lf 109960491532360) (lf 7896071253637961613364))) (node (node (node (lf 95118293049477) (lf 1116992771199811638) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115691372719) (lf 138001058660388) (lf 106115691372719) (lf 106115691372719)) (lf 16712130743) (lf 9150359765465805717532)) (node (node (lf 155035032059931) (lf 1080990361923141690) (lf 155035032059931) (lf 155035032059931)) (node (lf 13826089098) (lf 6272631656766815633428) (lf 13826089098) (lf 13826089098)) (lf 3473723) (lf 1026906483659063324)) (node (node (lf 1450149) (lf 109958277054536) (lf 1450149) (lf 1450149)) (lf 6376087627) (lf 819740903416971292) (lf 1035922479140929580)) (node (node (lf 169328347856932) (lf 1035945569153761366) (lf 169328347856932) (lf 169328347856932)) (lf 2040039) (lf 9329000538) (lf 1035926877187440692))) (node (node (node (lf 11879456905) (lf 100064014712886) (lf 11879456905) (lf 11879456905)) (node (lf 17248559295) (lf 13288784008) (lf 17248559295) (lf 17248559295)) (lf 2105581) (lf 819740900128636956)) (node (node (lf 105563586494608) (lf 1035933474257207360) (lf 105563586494608) (lf 105563586494608)) (node (lf 16040845519) (lf 104465953898558) (lf 16040845519) (lf 16040845519)) (lf 3178845) (lf 1080949679992946716)) (node (node (lf 95668988559498) (lf 1117002667207360584) (lf 95668988559498) (lf 95668988559498)) (lf 1576329145255452762) (lf 1116987274916986924) (lf 1026915280154820652)) (node (node (lf 170432221601842) (lf 126450951569498) (lf 170432221601842) (lf 170432221601842)) (lf 131957302001836) (lf 774702704831594520) (lf 8486511179185817124916)))) (node (node (node (node (lf 1597587) (lf 8265006136212335362102) (lf 1597587) (lf 1597587)) (node (lf 12953526455) (lf 1080989263351119972) (lf 12953526455) (lf 12953526455)) (lf 974947) (lf 8486403077401597247512)) (node (node (lf 12147957909) (lf 6040420410) (lf 12147957909) (lf 12147957909)) (node (lf 13490495621) (lf 747678911399362572) (lf 13490495621) (lf 13490495621)) (lf 3547567) (lf 8265006121918684200988)) (node (node (lf 15369281699) (lf 9150593972437638709312) (lf 15369281699) (lf 15369281699)) (node (lf 14430134467) (lf 13289062566) (lf 14430134467) (lf 14430134467)) (lf 3441009) (lf 864785690750566444)) (node (node (lf 16040452263) (lf 123153758814284) (lf 16040452263) (lf 16040452263)) (lf 1035953273856082082) (lf 12214681654) (lf 864790088797077556))) (node (node (node (lf 13490004101) (lf 1035927976699068470) (lf 13490004101) (lf 13490004101)) (node (lf 12953559221) (lf 138001461084222) (lf 12953559221) (lf 12953559221)) (lf 1126035161941164210) (lf 1035911484293300248)) (node (node (lf 18790686740) (lf 136347495645242) (lf 18790686740) (lf 18790686740)) (node (lf 114912455614601) (lf 909818393589792780) (lf 114912455614601) (lf 114912455614601)) (lf 3326257) (lf 1035913683047907356)) (node (node (lf 15503646887) (lf 109958276939848) (lf 15503646887) (lf 15503646887)) (node (lf 1843415) (lf 909834889216999492) (lf 1843415) (lf 1843415)) (lf 3359103) (lf 9150449846254446313516)) (node (node (lf 1466419) (lf 1080981565830021206) (lf 1466419) (lf 1466419)) (lf 15504007367) (lf 109960491778120) (lf 8486367063997741006900))) (node (node (node (lf 774704907479523466) (lf 1008906379203444790) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819284142) (lf 138003608813662) (lf 12819284142) (lf 12819284142)) (lf 1117028512710705334) (lf 7084360458003596869660)) (node (node (lf 1286173) (lf 131949851967546) (lf 1286173) (lf 1286173)) (node (lf 5436448843) (lf 6494019607249497178132) (lf 5436448843) (lf 5436448843)) (lf 3375425) (lf 1116978477548650524)) (node (node (lf 1450121) (lf 8486511190180933402696) (lf 1450121) (lf 1450121)) (lf 794715) (lf 85771235835932) (lf 963864884297777196)) (node (node (lf 101716973740181) (lf 9150666042126304673878) (lf 101716973740181) (lf 101716973740181)) (lf 1876169) (lf 1032282) (lf 963869282344288308))) (node (node (node (lf 10134659219) (lf 105558217064506) (lf 10134659219) (lf 10134659219)) (node (lf 17248559281) (lf 792727002032767018) (lf 17248559281) (lf 17248559281)) (lf 69826438225983) (lf 819740901202378780)) (node (node (lf 123158188458128) (lf 105561572606016) (lf 123158188458128) (lf 123158188458128)) (node (lf 62127843418185) (lf 130854232965230) (lf 62127843418185) (lf 62127843418185)) (lf 3514795) (lf 810742494819418156)) (node (node (lf 24741897609229) (lf 1035945568885194828) (lf 24741897609229) (lf 24741897609229)) (lf 14967029966) (lf 109963242962996) (lf 1035922479409578028)) (node (node (lf 105015642841255) (lf 131948912394330) (lf 105015642841255) (lf 105015642841255)) (lf 69826572574823) (lf 810731501850624024) (lf 8855473082258443518004)))) (node (node (node (node (lf 10000343173) (lf 8855301946572114755638) (lf 10000343173) (lf 10000343173)) (node (lf 12953526453) (lf 1117019159881777254) (lf 12953526453) (lf 12953526453)) (lf 679987) (lf 900803496814116888)) (node (node (lf 12147925125) (lf 7114162234) (lf 12147925125) (lf 12147925125)) (node (lf 118211393151171) (lf 738672811656380428) (lf 118211393151171) (lf 118211393151171)) (lf 3326221) (lf 8855301932278463594524)) (node (node (lf 11611185285) (lf 8855464081656258527296) (lf 11611185285) (lf 11611185285)) (node (lf 14094467220) (lf 130854233096302) (lf 14094467220) (lf 14094467220)) (lf 3391859) (lf 1008900880973905964)) (node (node (lf 62126769446957) (lf 126450951569484) (lf 62126769446957) (lf 62126769446957)) (lf 195719848542244) (lf 9328869434) (lf 98962086772788))) (node (node (node (lf 1400971) (lf 100064014467126) (lf 1400971) (lf 1400971)) (node (lf 12685058205) (lf 138003608567902) (lf 12685058205) (lf 12685058205)) (lf 8121147479) (lf 774704901707366428)) (node (node (lf 10268893333) (lf 1080987063388209210) (lf 10268893333) (lf 10268893333)) (node (lf 1646789) (lf 882806691430170636) (lf 1646789) (lf 1646789)) (lf 3473717) (lf 85770363306012)) (node (node (lf 11208532105) (lf 963880277460566088) (lf 11208532105) (lf 11208532105)) (node (lf 1843401) (lf 1071971072872398928) (lf 1843401) (lf 1843401)) (lf 3473791) (lf 8265042159511796252716)) (node (node (lf 12282405043) (lf 8486511197877514797142) (lf 12282405043) (lf 12282405043)) (lf 16040911015) (lf 123154631229516) (lf 900818887560986676))) (node (node (node (lf 1695889) (lf 8486529194683838267446) (lf 1695889) (lf 1695889)) (node (lf 21475369008) (lf 138003608961118) (lf 21475369008) (lf 21475369008)) (lf 25233924214) (lf 8264952078723155656732)) (node (node (lf 10537312397) (lf 8265042170506912530496) (lf 10537312397) (lf 10537312397)) (node (lf 14027448523) (lf 765702106673135652) (lf 14027448523) (lf 14027448523)) (lf 3547567) (lf 1008892085552283676)) (node (node (lf 58827831877675) (lf 1008916276150272072) (lf 58827831877675) (lf 58827831877675)) (lf 794653) (lf 85771236130844) (lf 1008900880974168108)) (node (node (lf 846777897163571364) (lf 1035951066443415642) (lf 846777897163571364) (lf 846777897163571364)) (lf 1117024664420122824) (lf 1117018061242564708) (lf 963869284760207412))) (node (node (node (lf 12013756563) (lf 1035933474257109050) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 104465953783870) (lf 14161584323) (lf 14161584323)) (lf 1720444884026638398) (lf 85767007715356)) (node (node (lf 15235063971) (lf 9150548936441364922432) (lf 15235063971) (lf 15235063971)) (node (lf 1513271053890756684) (lf 6272631660065350516762) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3457381) (lf 810742496966901804)) (node (node (lf 130303739076749) (lf 123151745499212) (lf 130303739076749) (lf 130303739076749)) (lf 1843423) (lf 1008905281906409524) (lf 9150666019036560490540)) (node (node (lf 135802505322663) (lf 131949851967578) (lf 135802505322663) (lf 135802505322663)) (lf 1080995317645164718) (lf 8486322012608304431128) (lf 900819985864540214))))) (node (node (node (node (node (lf 1204357) (lf 1035927976698921014) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925142) (lf 9150621011627589025888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 202317723713616) (lf 1026904284635545624)) (node (node (lf 99516071190675) (lf 109957203165242) (lf 99516071190675) (lf 99516071190675)) (node (lf 15235375299) (lf 108864402948158) (lf 15235375299) (lf 15235375299)) (lf 17248952513) (lf 1035913683047759900)) (node (node (lf 15235113123) (lf 1080969471202115648) (lf 15235113123) (lf 15235113123)) (node (lf 1080987069898670224) (lf 101166211170340) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3457383) (lf 7084369473998944649260)) (node (node (lf 8707709974640019669132) (lf 136347495645260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7181475939) (lf 12080627764) (lf 7379517383576880857140))) (node (node (node (lf 13221601413) (lf 8486403093894271664182) (lf 13221601413) (lf 13221601413)) (node (lf 12953526425) (lf 16845553800) (lf 12953526425) (lf 12953526425)) (lf 2023603) (lf 1116976278525280280)) (node (node (lf 100065759912082) (lf 1026938369496236090) (lf 100065759912082) (lf 100065759912082)) (node (lf 1035945575462789314) (lf 909809597496770572) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 3195179) (lf 8486403079600620503068)) (node (node (lf 99517413499013) (lf 1116998268758081600) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430134471) (lf 7453340383171314171946) (lf 14430134471) (lf 14430134471)) (lf 3449251) (lf 864785691555921964)) (node (node (lf 12953460911) (lf 136347495776332) (lf 12953460911) (lf 12953460911)) (lf 15369543845) (lf 12885770304) (lf 1116991671687921716))) (node (node (node (lf 147339658625037) (lf 963870384271835190) (lf 147339658625037) (lf 147339658625037)) (node (lf 69823350956087) (lf 138004682424430) (lf 69823350956087) (lf 69823350956087)) (lf 7986798679) (lf 8412490002516081475612)) (node (node (lf 1253513) (lf 1080989262411497530) (lf 1253513) (lf 1253513)) (node (lf 1663051) (lf 693636815919464468) (lf 1663051) (lf 1663051)) (lf 3359035) (lf 8855401011470265925660)) (node (node (lf 12416508041) (lf 1008916274136957000) (lf 12416508041) (lf 12416508041)) (lf 2039961) (lf 83572212580376) (lf 94564040409132)) (node (node (lf 819754100241744018) (lf 8855464093750886432854) (lf 819754100241744018) (lf 819754100241744018)) (lf 9076870067985174806694) (lf 123154631229530) (lf 98962086920244))) (node (node (node (lf 9731940489) (lf 8855473083357955145782) (lf 9731940489) (lf 9731940489)) (node (lf 141300197744825) (lf 936825697434468364) (lf 141300197744825) (lf 141300197744825)) (lf 2105595) (lf 7379517370382741323804)) (node (node (lf 15101075613) (lf 105559156686912) (lf 15101075613) (lf 15101075613)) (node (lf 16040714443) (lf 101166479491114) (lf 16040714443) (lf 16040714443)) (lf 3244363) (lf 1026906484061798428)) (node (node (lf 783720904639398026) (lf 109959619362888) (lf 783720904639398026) (lf 783720904639398026)) (lf 69825498701915) (lf 94567328743468) (lf 8855446056262632734764)) (node (node (lf 1499191) (lf 125351439925338) (lf 1499191) (lf 1499191)) (lf 16175177957) (lf 702645110793535512) (lf 1116991671688183860)))) (node (node (node (node (lf 1335435) (lf 7379562420672666271798) (lf 1335435) (lf 1335435)) (node (lf 106115288719541) (lf 1117015861346893920) (lf 106115288719541) (lf 106115288719541)) (lf 16175194321) (lf 8412580072309605793816)) (node (node (lf 99516339658901) (lf 1117002666804314170) (lf 99516339658901) (lf 99516339658901)) (node (lf 178125984563269) (lf 936856483760046148) (lf 178125984563269) (lf 178125984563269)) (lf 3449251) (lf 85770363158556)) (node (node (lf 160535408902181) (lf 8486511185782886891584) (lf 160535408902181) (lf 160535408902181)) (node (lf 1761491) (lf 101166882275376) (lf 1761491) (lf 1761491)) (lf 3285391) (lf 819749697295401004)) (node (node (lf 12819226795) (lf 123152416637004) (lf 12819226795) (lf 12819226795)) (lf 15369789603) (lf 1008906381418037302) (lf 8412535051706494795828))) (node (node (node (lf 7231862348606289805445) (lf 100061598548022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1414164371814629418) (lf 138000118906922) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1859795) (lf 8855446045267516456984)) (node (node (lf 117659959222418) (lf 125351037190202) (lf 117659959222418) (lf 117659959222418)) (node (lf 180325276262468) (lf 6493947545257412608012) (lf 180325276262468) (lf 180325276262468)) (lf 3391789) (lf 85767947386908)) (node (node (lf 8412526040113556504708) (lf 1008916274136842312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16577650839) (lf 108864403341374) (lf 16577650839) (lf 16577650839)) (lf 3187075) (lf 8486367059599694495788)) (node (node (lf 12953460881) (lf 1008923970718351446) (lf 12953460881) (lf 12953460881)) (lf 1612353545167495266) (lf 117661166649416) (lf 864790090541957172))) (node (node (node (lf 6346382602072256233604) (lf 100064014581814) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12886466742) (lf 138000119152682) (lf 12886466742) (lf 12886466742)) (lf 16577781975) (lf 774704906270769180)) (node (node (lf 85772310036618) (lf 126452293746746) (lf 85772310036618) (lf 85772310036618)) (node (lf 13624688778) (lf 6493992585651732906004) (lf 13624688778) (lf 13624688778)) (lf 3522875) (lf 1035913683048022044)) (node (node (lf 1515685) (lf 1080973869248626760) (lf 1515685) (lf 1515685)) (lf 6376087579) (lf 85771235573788) (lf 94565114150956)) (node (node (lf 169328347856916) (lf 1035945570495938646) (lf 169328347856916) (lf 169328347856916)) (lf 1892553) (lf 16107044954) (lf 98963160662068))) (node (node (node (lf 14026940553) (lf 1080963974583681078) (lf 14026940553) (lf 14026940553)) (node (lf 12953559217) (lf 101165405634586) (lf 12953559217) (lf 12953559217)) (lf 2105533) (lf 8264961085922410414108)) (node (node (lf 123155772539024) (lf 105560230428736) (lf 123155772539024) (lf 123155772539024)) (node (lf 8781650092566125297862) (lf 13289062550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162463) (lf 1116978477548781596)) (node (node (lf 1417261) (lf 117653784674380) (lf 1417261) (lf 1417261)) (lf 15034212566) (lf 11543756844) (lf 8855464070661142249516)) (node (node (lf 101717107957911) (lf 1080990361923141722) (lf 101717107957911) (lf 101717107957911)) (lf 1957999) (lf 8264916047727113371672) (lf 1008905281033994292)))) (node (node (node (node (lf 1597603) (lf 8412580088802280210486) (lf 1597603) (lf 1597603)) (node (lf 136902151184567) (lf 1117018060370149476) (lf 136902151184567) (lf 136902151184567)) (lf 974899) (lf 900803495471939608)) (node (node (lf 99516339626117) (lf 123151745384506) (lf 99516339626117) (lf 99516339626117)) (node (lf 15369543813) (lf 828743704692031500) (lf 15369543813) (lf 15369543813)) (lf 3383707) (lf 8412580074508629049372)) (node (node (lf 99517413499043) (lf 1008911878103760960) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430134419) (lf 111063023796298) (lf 14430134419) (lf 14430134419)) (lf 3457393) (lf 900814488306401324)) (node (node (lf 16040583343) (lf 125351439925324) (lf 16040583343) (lf 16040583343)) (lf 1876069) (lf 100064887128118) (lf 900818886352912436))) (node (node (node (lf 900803498022609028) (lf 100062672289846) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12953559213) (lf 16845947016) (lf 12953559213) (lf 12953559213)) (lf 2023543) (lf 1080947480969691160)) (node (node (lf 2293785) (lf 8456454202) (lf 2293785) (lf 2293785)) (node (lf 13490512009) (lf 828755799320117260) (lf 13490512009) (lf 13490512009)) (lf 3375413) (lf 85769021128732)) (node (node (lf 1035927981531652258) (lf 1080973869248512072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1761481) (lf 936856486981271620) (lf 1761481) (lf 1761481)) (lf 3383707) (lf 864785694911365164)) (node (node (lf 3691421747) (lf 1117010363385856086) (lf 3691421747) (lf 3691421747)) (lf 15504007335) (lf 737356) (lf 8855301945472603127860))) (node (node (node (lf 774704907278172292) (lf 8855446061760190873654) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1581121) (lf 138004682555502) (lf 1581121) (lf 1581121)) (lf 2039929) (lf 810733699934355484)) (node (node (lf 15944730714125) (lf 136347898544186) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388921869) (lf 7010555462912068419604) (lf 44535388921869) (lf 44535388921869)) (lf 3408193) (lf 85770363420700)) (node (node (lf 1515657) (lf 1008916274808094792) (lf 1515657) (lf 1515657)) (lf 745549) (lf 123155772080156) (lf 8412679162496524402732)) (node (node (lf 99517816152213) (lf 1080981566769725526) (lf 99517816152213) (lf 99517816152213)) (lf 2040049) (lf 123154631311456) (lf 8265105214304626065460))) (node (node (node (lf 10403111059) (lf 105559156588602) (lf 10403111059) (lf 10403111059)) (node (lf 9445602264933595545776) (lf 936842190108885034) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1720444884563640414) (lf 8855256896282189807644)) (node (node (lf 11208532131) (lf 963875879414054976) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192781) (lf 909834886935298116) (lf 62128917192781) (lf 62128917192781)) (lf 3375461) (lf 7084360466799689891884)) (node (node (lf 26941055082509) (lf 117654858416204) (lf 26941055082509) (lf 26941055082509)) (lf 1843297) (lf 98965375254580) (lf 1035922480751755308)) (node (node (lf 105015642841239) (lf 136347495776346) (lf 105015642841239) (lf 105015642841239)) (lf 69826438324327) (lf 819738698957897752) (lf 1035926878798266420)))) (node (node (node (node (lf 11074084997) (lf 9150449851752004452406) (lf 11074084997) (lf 11074084997)) (node (lf 106115288703129) (lf 1117024657037197418) (lf 106115288703129) (lf 106115288703129)) (lf 1666396739890462770) (lf 83568924131352)) (node (node (lf 6641530511650192507012) (lf 131948912148538) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 127007486173379) (lf 765694409420652556) (lf 127007486173379) (lf 127007486173379)) (lf 3227925) (lf 864776898818342940)) (node (node (lf 15369347237) (lf 1026926276613275712) (lf 15369347237) (lf 15369347237)) (node (lf 1540295950055694418) (lf 909831589474156606) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3252619) (lf 94565114003500)) (node (node (lf 167130062790700) (lf 1080990361923141708) (lf 167130062790700) (lf 167130062790700)) (lf 1603336999258325028) (lf 123154631229498) (lf 1008905279020417076))) (node (node (node (lf 1663115) (lf 8412679167994082541622) (lf 1663115) (lf 1663115)) (node (lf 12684992669) (lf 138004682309742) (lf 12684992669) (lf 12684992669)) (lf 8121147447) (lf 7379472334386467536924)) (node (node (lf 10268893321) (lf 1117015860944044090) (lf 10268893321) (lf 10268893321)) (node (lf 13490495625) (lf 108864000327692) (lf 13490495625) (lf 13490495625)) (lf 3522869) (lf 963856088204754972)) (node (node (lf 1368229) (lf 8265105225299742343240) (lf 1368229) (lf 1368229)) (lf 2040033) (lf 3539327) (lf 8486403088396713525292)) (node (node (lf 12148170915) (lf 8855446079352376918102) (lf 12148170915) (lf 12148170915)) (lf 16577781959) (lf 125353654517836) (lf 8265042163909842763828))) (node (node (node (lf 1433739) (lf 1026920777712959542) (lf 1433739) (lf 1433739)) (node (lf 106115691421881) (lf 138004682702958) (lf 106115691421881) (lf 106115691421881)) (lf 3080313) (lf 8486313007608072929308)) (node (node (lf 12684861581) (lf 8486403099391829803072) (lf 12684861581) (lf 12684861581)) (node (lf 14027448519) (lf 792723704437407780) (lf 14027448519) (lf 14027448519)) (lf 3227973) (lf 8855446047466539712540)) (node (node (lf 163831125213227) (lf 1035937872572366920) (lf 163831125213227) (lf 163831125213227)) (lf 630813) (lf 810742500255236140) (lf 94565114265644)) (node (node (lf 846777897163571348) (lf 123152416637018) (lf 846777897163571348) (lf 846777897163571348)) (lf 61030076604459) (lf 136348770959466) (lf 1008905279020679220))) (node (node (node (lf 14161240211) (lf 105560230330426) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 13289062536) (lf 15235326147) (lf 15235326147)) (lf 17249018097) (lf 963856087936090140)) (node (node (lf 11476983971) (lf 1008911876090445888) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 6493992588950267789338) (lf 132506252353743) (lf 132506252353743)) (lf 3506533) (lf 8486313016404165951532)) (node (node (lf 6936768500368374268044) (lf 125351037190220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101321425) (lf 125356405981236) (lf 1080958477025542188)) (node (node (lf 135802505322647) (lf 136347898544218) (lf 135802505322647) (lf 135802505322647)) (lf 131957436039342) (lf 819738702179123224) (lf 100060658876470))))) (node (node (node (node (node (lf 1335429) (lf 100062672142390) (lf 1335429) (lf 1335429)) (node (lf 9076626847213796245654) (lf 1035951068054077536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 202317723713584) (lf 1035911484024504344)) (node (node (lf 99516339626131) (lf 1008916274136809530) (lf 99516339626131) (lf 99516339626131)) (node (lf 8338874188302428700867) (lf 999903580008464446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17248821441) (lf 85769020981276)) (node (node (lf 8338730055520019054755) (lf 1116998268757950528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1080987069898621072) (lf 828755800930730020) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3391851) (lf 7379517379178834346028)) (node (node (lf 8707709976289488437388) (lf 8456454220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7181492323) (lf 100064886734902) (lf 819754093328646196))) (node (node (node (lf 11074183301) (lf 9150485880549023481910) (lf 11074183301) (lf 11074183301)) (node (lf 16711688377) (lf 137999045165082) (lf 16711688377) (lf 16711688377)) (lf 2056419) (lf 83571340050456)) (node (node (lf 117657945956498) (lf 117654858416186) (lf 117657945956498) (lf 117657945956498)) (node (lf 1035945575865450695) (lf 936831195261042700) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 3244331) (lf 900805694495195164)) (node (node (lf 125906229502117) (lf 105561572851776) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134423) (lf 8781505956480817807402) (lf 14430134423) (lf 14430134423)) (lf 3473785) (lf 864785692495446060)) (node (node (lf 12953460909) (lf 8456585292) (lf 12953460909) (lf 12953460909)) (lf 1062975421309026468) (lf 105562445267008) (lf 98964502691892))) (node (node (node (lf 147339658756109) (lf 1008906378532306998) (lf 147339658756109) (lf 147339658756109)) (node (lf 69823216705591) (lf 137999850618906) (lf 69823216705591) (lf 69823216705591)) (lf 7986798647) (lf 8486276978811053899804)) (node (node (lf 1269787) (lf 125352782102586) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 765694409957523476) (lf 58829979623499) (lf 58829979623499)) (lf 3391803) (lf 963856090620674076)) (node (node (lf 1515687) (lf 1026930672914874440) (lf 1515687) (lf 1515687)) (lf 1117015867253129368) (lf 774704907143184412) (lf 1008900880974053420)) (node (node (lf 1482805) (lf 9150611998930776129622) (lf 1482805) (lf 1482805)) (lf 1892581) (lf 125353654517850) (lf 1008905279020564532))) (node (node (node (lf 1187981) (lf 1035927978309894198) (lf 1187981) (lf 1187981)) (node (lf 12953575601) (lf 101165002981396) (lf 12953575601) (lf 12953575601)) (lf 2056429) (lf 819740899189112860)) (node (node (lf 15101075609) (lf 1008911876090331200) (lf 15101075609) (lf 15101075609)) (node (lf 14966972615) (lf 909820593284137002) (lf 14966972615) (lf 14966972615)) (lf 3342673) (lf 1026906485403975708)) (node (node (lf 95669055742090) (lf 9150666034429723279432) (lf 95669055742090) (lf 95669055742090)) (lf 69825498701911) (lf 94567328858156) (lf 9150593961442522431532)) (node (node (lf 1396180759832092722) (lf 1080989262411497562) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 16175177901) (lf 8264843990133075312664) (lf 98964502954036)))) (node (node (node (node (lf 1597579) (lf 864791189114060854) (lf 1597579) (lf 1597579)) (node (lf 12416639157) (lf 1080989262411546724) (lf 12416639157) (lf 12416639157)) (lf 16175177905) (lf 900803493458673688)) (node (node (lf 10537345173) (lf 109959619084346) (lf 10537345173) (lf 10537345173)) (node (lf 13490495683) (lf 936859782294929482) (lf 13490495683) (lf 13490495683)) (lf 3482023) (lf 864776895462899740)) (node (node (lf 11611185315) (lf 1008911876761583680) (lf 11611185315) (lf 11611185315)) (node (lf 1728707) (lf 909823892892762160) (lf 1728707) (lf 1728707)) (lf 3375473) (lf 8855256905078282829868)) (node (node (lf 16040452267) (lf 1080987063388209228) (lf 16040452267) (lf 16040452267)) (lf 15504007363) (lf 125356540198966) (lf 8855256909476329340980))) (node (node (node (lf 9731907717) (lf 1008906378532192310) (lf 9731907717) (lf 9731907717)) (node (lf 1414164371814629402) (lf 138000521560112) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859763) (lf 1026904285038542872)) (node (node (lf 1253401) (lf 7114276922) (lf 1253401) (lf 1253401)) (node (lf 13490512069) (lf 828747003226963980) (lf 13490512069) (lf 13490512069)) (lf 3211569) (lf 1008892084881031196)) (node (node (lf 12282290339) (lf 1026930672914759752) (lf 12282290339) (lf 12282290339)) (node (lf 122609976533143) (lf 936853188446388286) (lf 122609976533143) (lf 122609976533143)) (lf 3219847) (lf 864785693569187884)) (node (node (lf 16174817457) (lf 1026938369496268886) (lf 16174817457) (lf 16174817457)) (lf 196820501061730) (lf 109960491647048) (lf 8265006135112823734324))) (node (node (node (lf 702640716170477700) (lf 8412724203990356328502) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12886466734) (lf 16845947046) (lf 12886466734) (lf 12886466734)) (lf 16577781943) (lf 6715425576528734748700)) (node (node (lf 85772310036618) (lf 131948912394298) (lf 85772310036618) (lf 85772310036618)) (node (lf 113263322349706) (lf 101166211039252) (lf 113263322349706) (lf 113263322349706)) (lf 3277119) (lf 85769021243420)) (node (node (lf 1351817) (lf 1117002666804461640) (lf 1351817) (lf 1351817)) (lf 6107521051) (lf 900805696709787676) (lf 1116987273641558060)) (node (node (lf 1387137825643986964) (lf 1080981565830152278) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1974501) (lf 131950724382810) (lf 1080962874132234292))) (node (node (node (lf 1450129) (lf 1116992771602710582) (lf 1450129) (lf 1450129)) (node (lf 12953526449) (lf 12349390984) (lf 12953526449) (lf 12953526449)) (lf 1941693) (lf 8412535038512355262492)) (node (node (lf 123158188490904) (lf 1080969471202000960) (lf 123158188490904) (lf 123158188490904)) (node (lf 1712209) (lf 114361558548560) (lf 1712209) (lf 1712209)) (lf 3318163) (lf 85770363551772)) (node (node (lf 26941055131685) (lf 1008923970718318668) (lf 26941055131685) (lf 26941055131685)) (lf 15034212558) (lf 819754097556504628) (lf 9150611975841031946284)) (node (node (lf 105015777091751) (lf 1117019159478976602) (lf 105015777091751) (lf 105015777091751)) (lf 62129856929895) (lf 9150359763266782461976) (lf 8486529193584326639668)))) (node (node (node (node (lf 873787397950750852) (lf 8486367065097252634678) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12416639129) (lf 1117019159479009382) (lf 12416639129) (lf 12416639129)) (lf 811091) (lf 8855337958876459368472)) (node (node (lf 10537312389) (lf 125351037075514) (lf 10537312389) (lf 10537312389)) (node (lf 1026930679425286276) (lf 7010429357724455305228) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3244301) (lf 8486367050803601473564)) (node (node (lf 125906229436579) (lf 8486529200181396406336) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728661) (lf 114361558679632) (lf 1728661) (lf 1728661)) (lf 3482023) (lf 94563100737580)) (node (node (lf 8781505959783715651750) (lf 1080989262411497548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531981545509) (lf 1116992772475125814) (lf 98961147248692))) (node (node (node (lf 1155211) (lf 1080963973643862070) (lf 1155211) (lf 1155211)) (node (lf 12953559197) (lf 138002266390602) (lf 12953559197) (lf 12953559197)) (lf 8523817079) (lf 1080947481909264408)) (node (node (lf 10268893333) (lf 1026943867054456890) (lf 10268893333) (lf 10268893333)) (node (lf 13490512009) (lf 7453250294686092181516) (lf 13490512009) (lf 13490512009)) (lf 3391797) (lf 1080949679992700956)) (node (node (lf 11879637157) (lf 1117002666804346952) (lf 11879637157) (lf 11879637157)) (node (lf 2040023) (lf 936859785516154954) (lf 2040023) (lf 2040023)) (lf 3408255) (lf 900814488574951468)) (node (node (lf 3959857203) (lf 117656200626262) (lf 3959857203) (lf 3959857203)) (lf 16577847527) (lf 9328869452) (lf 864790092957876276))) (node (node (node (lf 1187979) (lf 9150593966940080570422) (lf 1187979) (lf 1187979)) (node (lf 175926223028272) (lf 138001058709546) (lf 175926223028272) (lf 175926223028272)) (lf 25233924214) (lf 7896017197248293535772)) (node (node (lf 1946378253) (lf 900825483691229248) (lf 1946378253) (lf 1946378253)) (node (lf 42336231399437) (lf 882806691967041556) (lf 42336231399437) (lf 42336231399437)) (lf 3440961) (lf 8412724189696705167388)) (node (node (lf 828759099600830600) (lf 8855446071655795523656) (lf 828759099600830600) (lf 828759099600830600)) (lf 745501) (lf 85771235967004) (lf 963864885371519020)) (node (node (lf 103916265447573) (lf 1117010363788755030) (lf 103916265447573) (lf 103916265447573)) (lf 1974473) (lf 1117015862219309152) (lf 8412679166894570913844))) (node (node (node (lf 12013723795) (lf 1008911876090232890) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 909823890879496240) (lf 13356277955) (lf 13356277955)) (lf 1720444884563640382) (lf 819740902544556060)) (node (node (lf 11476967587) (lf 8412679173491640680512) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192777) (lf 936856484699570244) (lf 62128917192777) (lf 62128917192777)) (lf 3391845) (lf 810742496027377708)) (node (node (lf 1351106279510458380) (lf 1117010363385823308) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6510338129) (lf 98965375369268) (lf 1080958476085968940)) (node (node (lf 100617327796375) (lf 8456585306) (lf 100617327796375) (lf 100617327796375)) (lf 131957436235982) (lf 7379517368183718068248) (lf 1116991671688314932)))) (node (node (node (node (lf 13221568645) (lf 864791192469504054) (lf 13221568645) (lf 13221568645)) (node (lf 136902151184565) (lf 131949851967594) (lf 136902151184565) (lf 136902151184565)) (lf 2056439) (lf 1008889885857775640)) (node (node (lf 100615582834835) (lf 136347495530554) (lf 100615582834835) (lf 100615582834835)) (node (lf 127008023044291) (lf 792716007184924684) (lf 127008023044291) (lf 127008023044291)) (lf 3490073) (lf 900805692481929244)) (node (node (lf 12148056197) (lf 1035933474525855808) (lf 12148056197) (lf 12148056197)) (node (lf 1540295950055694418) (lf 828759099868315690) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3375481) (lf 1080958476085575724)) (node (node (lf 167133284016172) (lf 1117019159478976588) (lf 167133284016172) (lf 167133284016172)) (lf 195719848296484) (lf 9329000506) (lf 1026919677798334516))) (node (node (node (lf 1155085) (lf 8486466144289054965814) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 16845684886) (lf 1564735) (lf 1564735)) (lf 8523800679) (lf 774704902915325980)) (node (node (lf 1253527) (lf 123153758814266) (lf 1253527) (lf 1253527)) (node (lf 14027399305) (lf 909828289194442764) (lf 14027399305) (lf 14027399305)) (lf 3359031) (lf 8265105201110486532124)) (node (node (lf 12416589991) (lf 8486466154184659615816) (lf 12416589991) (lf 12416589991)) (lf 1843353) (lf 774702708119928856) (lf 900814490588217388)) (node (node (lf 12148170899) (lf 9150593984532266614870) (lf 12148170899) (lf 12148170899)) (lf 15503777959) (lf 9329000524) (lf 8486403092794760036404))) (node (node (node (lf 1695883) (lf 8855464076158700388406) (lf 1695883) (lf 1695883)) (node (lf 106115691421873) (lf 1130534361105285182) (lf 106115691421873) (lf 106115691421873)) (lf 2040055) (lf 8855247889082935050268)) (node (node (lf 846763051944411276) (lf 900825485704495168) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14966989007) (lf 101166076837924) (lf 14966989007) (lf 14966989007)) (lf 3457353) (lf 9150593952646429409308)) (node (node (lf 163834346438699) (lf 8855473093253559795784) (lf 163834346438699) (lf 163834346438699)) (lf 1567305452923486236) (lf 819749699509993516) (lf 1080958476085837868)) (node (node (lf 828761849185206420) (lf 1080987063388209242) (lf 828761849185206420) (lf 828761849185206420)) (lf 1630363545429098570) (lf 1117024658312331376) (lf 1026919677798596660))) (node (node (node (lf 1220629) (lf 1116998268757737530) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 111063023550538) (lf 13624729795) (lf 13624729795)) (lf 17249018081) (lf 85767947239452)) (node (node (lf 12013854883) (lf 1026926274868363328) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353681) (lf 101166211088410) (lf 132506252353681) (lf 132506252353681)) (lf 3539301) (lf 9150395803058917769260)) (node (node (lf 8707709976289488486564) (lf 126450683035724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1843409) (lf 1026919680415924276) (lf 1116987274044571692)) (node (node (lf 135801968320663) (lf 8855464099248444571744) (lf 135801968320663) (lf 135801968320663)) (lf 131407076245678) (lf 8855256894083166552088) (lf 100061598400566))))) (node (node (node (node (node (lf 1597573) (lf 1080963973643714614) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651826838) (lf 1080987063388291168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 202317723467824) (lf 7379562404179991855128)) (node (node (lf 10537312403) (lf 1035937872303685690) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 1071961174046523454) (lf 1613893) (lf 1613893)) (lf 1157561459784024256) (lf 1080949679992553500)) (node (node (lf 1351717) (lf 105561572720704) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 1071957877390688292) (lf 1728595) (lf 1728595)) (lf 3441003) (lf 819749695282135084)) (node (node (lf 12819243183) (lf 1026943867054456908) (lf 12819243183) (lf 12819243183)) (lf 15504023779) (lf 100064886997046) (lf 7896026217641687826484))) (node (node (node (lf 13221666949) (lf 900819989488533558) (lf 13221666949) (lf 13221666949)) (node (lf 9150449853405433594008) (lf 137999716253732) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 2056403) (lf 1008889885857890328)) (node (node (lf 963870386017198226) (lf 1080981565829988410) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1035945575865442498) (lf 6051225687487578062860) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 3260715) (lf 900805695837372444)) (node (node (lf 125905692565637) (lf 1116998269160849472) (lf 125905692565637) (lf 125905692565637)) (node (lf 16577650887) (lf 855785096081817648) (lf 16577650887) (lf 16577650887)) (lf 3506553) (lf 8265006130714777223212)) (node (node (lf 16174686381) (lf 131949851967564) (lf 16174686381) (lf 16174686381)) (lf 1892455) (lf 12885934144) (lf 864790089602433076))) (node (node (node (lf 95118293082253) (lf 1080963973643976758) (lf 95118293082253) (lf 95118293082253)) (node (lf 1432179870104240182) (lf 138001058578458) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 7986667575) (lf 8855211860285916020764)) (node (node (lf 50031738724379) (lf 126450951569466) (lf 50031738724379) (lf 50031738724379)) (node (lf 181425459003467) (lf 855766402505097236) (lf 181425459003467) (lf 181425459003467)) (lf 3440955) (lf 1008892084881145884)) (node (node (lf 1368201) (lf 1035937872303833160) (lf 1368201) (lf 1368201)) (lf 6376087635) (lf 810733704162213916) (lf 1026915279751970860)) (node (node (lf 29140480991253) (lf 1026938371241181270) (lf 29140480991253) (lf 29140480991253)) (lf 1974503) (lf 868442) (lf 1026919677798481972))) (node (node (node (lf 1187977) (lf 1080963973644107830) (lf 1187977) (lf 1187977)) (node (lf 141300197744817) (lf 12349259912) (lf 141300197744817) (lf 141300197744817)) (lf 2056381) (lf 7896026204447548293148)) (node (node (lf 15101075601) (lf 1026926274868248640) (lf 15101075601) (lf 15101075601)) (node (lf 16040714439) (lf 101166882144304) (lf 16040714439) (lf 16040714439)) (lf 3359063) (lf 1035913683316555804)) (node (node (lf 94569476931722) (lf 1080973870188331080) (lf 94569476931722) (lf 94569476931722)) (lf 69825364451415) (lf 1008900883859898412) (lf 1008900882987483180)) (node (node (lf 1396180759832092722) (lf 1117018059967332442) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 15906676909) (lf 7379472332187444281368) (lf 8412724202890844700724)))) (node (node (node (node (lf 1335443) (lf 864791190053584950) (lf 1335443) (lf 1335443)) (node (lf 101717107974297) (lf 125352782151780) (lf 101717107974297) (lf 101717107974297)) (lf 9445818464107209818288) (lf 8265042148516679974936)) (node (node (lf 99516071190661) (lf 117653516156986) (lf 99516071190661) (lf 99516071190661)) (node (lf 15369543875) (lf 1071971069651173456) (lf 15369543875) (lf 15369543875)) (lf 3514795) (lf 864776896402423836)) (node (node (lf 12148056227) (lf 8855446067257749012544) (lf 12148056227) (lf 12148056227)) (node (lf 1728659) (lf 107764488912964) (lf 1728659) (lf 1728659)) (lf 3408241) (lf 819749698637578284)) (node (node (lf 12819226791) (lf 1117015860944044108) (lf 12819226791) (lf 12819226791)) (lf 15504007331) (lf 1026920779927552054) (lf 819754096684089396))) (node (node (node (lf 10268778629) (lf 1026920777310109750) (lf 10268778629) (lf 10268778629)) (node (lf 1414162721943142426) (lf 16845832328) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1728691) (lf 1026904286380720152)) (node (node (lf 18790686740) (lf 131948912263226) (lf 18790686740) (lf 18790686740)) (node (lf 13490512069) (lf 101166210973708) (lf 13490512069) (lf 13490512069)) (lf 3309873) (lf 1026906483658948636)) (node (node (lf 12282355879) (lf 1035937872303718472) (lf 12282355879) (lf 12282355879)) (node (lf 9076798001593970114710) (lf 1071961177267748926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3416479) (lf 8855301941074556616748)) (node (node (lf 16174686353) (lf 1035945568885227606) (lf 16174686353) (lf 16174686353)) (lf 16040911075) (lf 1008916277022687304) (lf 8412580087702768582708))) (node (node (node (lf 774698310208405636) (lf 8486511180285328752694) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105565935550638) (lf 138002266636362) (lf 105565935550638) (lf 105565935550638)) (lf 16577650871) (lf 810733698726395932)) (node (node (lf 10403070090) (lf 8456585274) (lf 10403070090) (lf 10403070090)) (node (lf 44535388921925) (lf 909818394126663700) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 1080949679992815644)) (node (node (lf 1515697) (lf 109959619231816) (lf 1515697) (lf 1515697)) (lf 52232909840411) (lf 85771235721244) (lf 94566456328236)) (node (node (lf 169328347742228) (lf 1117010363385987158) (lf 169328347742228) (lf 169328347742228)) (lf 2040037) (lf 136348770959450) (lf 98964502839348))) (node (node (node (lf 1712273) (lf 900825483422728250) (lf 1712273) (lf 1712273)) (node (lf 17248559289) (lf 111061815590986) (lf 17248559289) (lf 17248559289)) (lf 140754267504828) (lf 8486322014807327686684)) (node (node (lf 123158188490896) (lf 1116998268757835840) (lf 123158188490896) (lf 123158188490896)) (node (lf 53331750395977) (lf 122058139943006) (lf 53331750395977) (lf 53331750395977)) (lf 3408225) (lf 1080949680932519964)) (node (node (lf 26941055131661) (lf 1026938369496236108) (lf 26941055131661) (lf 26941055131661)) (lf 123160269340878) (lf 98965375107124) (lf 1026915281496997932)) (node (node (lf 105015777091735) (lf 126452293746778) (lf 105015777091735) (lf 105015777091735)) (lf 69826572574827) (lf 810731500911099928) (lf 1026919679543509044)))) (node (node (node (node (lf 9463472261) (lf 864791191127326774) (lf 9463472261) (lf 9463472261)) (node (lf 16711622839) (lf 9150666050922397696102) (lf 16711622839) (lf 16711622839)) (lf 811059) (lf 9150485864056349065240)) (node (node (lf 12147990677) (lf 126450682921018) (lf 12147990677) (lf 12147990677)) (node (lf 113812943986883) (lf 693636815382593548) (lf 113812943986883) (lf 113812943986883)) (lf 3293453) (lf 864776897476165660)) (node (node (lf 12148121765) (lf 1026926275271098432) (lf 12148121765) (lf 12148121765)) (node (lf 1613973) (lf 122058140074078) (lf 1613973) (lf 1613973)) (lf 3359091) (lf 94564040261676)) (node (node (lf 1450033) (lf 125352782102604) (lf 1450033) (lf 1450033)) (lf 195719848542276) (lf 109960491499578) (lf 963869282075623476))) (node (node (node (lf 1269899) (lf 1116992771199696950) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 138002669043792) (lf 12685058221) (lf 12685058221)) (lf 8121147495) (lf 6715389547731715719196)) (node (node (lf 84122774184073) (lf 123152416636986) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912455598217) (lf 7010555458514021908492) (lf 114912455598217) (lf 114912455598217)) (lf 3424565) (lf 1116978477548535836)) (node (node (lf 12416508069) (lf 109959619117128) (lf 12416508069) (lf 12416508069)) (node (lf 1761433) (lf 999913478834339920) (lf 1761433) (lf 1761433)) (lf 3441023) (lf 900814489514475564)) (node (node (lf 3959873587) (lf 8412724221582542372950) (lf 3959873587) (lf 3959873587)) (lf 16040911047) (lf 15033172044) (lf 900818886621462580))) (node (node (node (lf 1433745) (lf 1008906380545622070) (lf 1433745) (lf 1433745)) (node (lf 21475369022) (lf 138001461477438) (lf 21475369022) (lf 21475369022)) (lf 25233924214) (lf 810733700873879580)) (node (node (lf 10537361549) (lf 900825484630753344) (lf 10537361549) (lf 10537361549)) (node (lf 44535388872717) (lf 765696609114996762) (lf 44535388872717) (lf 44535388872717)) (lf 3522881) (lf 8486511165991677591580)) (node (node (lf 1400875) (lf 9150593976835685220424) (lf 1400875) (lf 1400875)) (lf 794701) (lf 1116978478823964700) (lf 963864886713696300)) (node (node (lf 103915996881045) (lf 1026943867054456922) (lf 103915996881045) (lf 103915996881045)) (lf 2040009) (lf 1080989264223535204) (lf 8486466143189543338036))) (node (node (node (lf 14161207443) (lf 1026926274868150330) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 1071953477465129008) (lf 13624713411) (lf 13624713411)) (lf 1720444884563509310) (lf 900805692213379100)) (node (node (lf 12013838499) (lf 963875880487796800) (lf 12013838499) (lf 12013838499)) (node (lf 1513271052884082760) (lf 936859783234453578) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 3424613) (lf 7896017206044386557996)) (node (node (lf 95119232770189) (lf 117656200593484) (lf 95119232770189) (lf 95119232770189)) (lf 193520556818512) (lf 123157382692916) (lf 94566456573996)) (node (node (lf 105015642742935) (lf 1117024657037197402) (lf 105015642742935) (lf 105015642742935)) (lf 131957436235950) (lf 8412535036313332006936) (lf 1080962875072053300)))) (node (node (node (node (lf 10000375941) (lf 900819986133090358) (lf 10000375941) (lf 10000375941)) (node (lf 12416622745) (lf 136347898544234) (lf 12416622745) (lf 12416622745)) (lf 2023651) (lf 83569997873176)) (node (node (lf 118209782161559) (lf 8456339514) (lf 118209782161559) (lf 118209782161559)) (node (lf 963883583378350274) (lf 101165137231884) (lf 963883583378350274) (lf 963883583378350274)) (lf 3277083) (lf 900805693421453340)) (node (node (lf 15369412773) (lf 1035933475868033088) (lf 15369412773) (lf 15369412773)) (node (lf 188024407908434) (lf 936849888971980842) (lf 188024407908434) (lf 188024407908434)) (lf 3408249) (lf 94566456180780)) (node (node (lf 167133284139057) (lf 126452293746764) (lf 167133284139057) (lf 167133284139057)) (lf 15369789637) (lf 136348770959418) (lf 1035926877187293236))) (node (node (node (lf 42334217805837) (lf 963870382929657910) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356244535) (lf 16845832342) (lf 35738356244535) (lf 35738356244535)) (lf 8523800663) (lf 7895981168451274506268)) (node (node (lf 10268876937) (lf 1035953265466703930) (lf 10268876937) (lf 10268876937)) (node (lf 14027399305) (lf 936849886958714892) (lf 14027399305) (lf 14027399305)) (lf 3424567) (lf 8412679153700431380508)) (node (node (lf 11879637129) (lf 9150548940839411433544) (lf 11879637129) (lf 11879637129)) (lf 2040009) (lf 10201022488) (lf 900814491930394668)) (node (node (lf 12282388643) (lf 8486529212276024311894) (lf 12282388643) (lf 12282388643)) (lf 127008828350631) (lf 131950724382796) (lf 900818889976905780))) (node (node (node (lf 1695919) (lf 1026920779055136822) (lf 1695919) (lf 1695919)) (node (lf 12953575613) (lf 882782501905924108) (lf 12953575613) (lf 12953575613)) (lf 2105593) (lf 810733703289798684)) (node (node (lf 12953297049) (lf 900825487046672448) (lf 12953297049) (lf 12953297049)) (node (lf 13893198023) (lf 111061815705674) (lf 13893198023) (lf 13893198023)) (lf 3490121) (lf 1008892086894460956)) (node (node (lf 1342130966965354539) (lf 1035937873914544200) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 1826911) (lf 11543199788) (lf 1116987273641672748)) (node (node (lf 846776247694688404) (lf 1117015860944044122) (lf 846776247694688404) (lf 846776247694688404)) (lf 1630363545429098538) (lf 136348771008632) (lf 98963160776756))) (node (node (node (lf 29139004497941) (lf 109956263641146) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161600707) (lf 122058139828318) (lf 14161600707) (lf 14161600707)) (lf 17249018049) (lf 1008892084880883740)) (node (node (lf 15235080355) (lf 1035933474257322048) (lf 15235080355) (lf 15235080355)) (node (lf 1080987069898670280) (lf 909818394529316890) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3359079) (lf 810742499382820908)) (node (node (lf 8707655931444491223180) (lf 7114276940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1859683) (lf 98965375500340) (lf 819754092120686644)) (node (node (lf 7010591510958326464662) (lf 1026943868799320160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1974385) (lf 900803493190123544) (lf 1008906378532044854))))))
set_option maxRecDepth 524288 in
private def p18732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x762250c2b30065058615782a082bb02d407440418082053c589410b82ba058408541fb83f607cc218427b836a08aa021c2d7008509e602b824c84c7098c237417f80260a520bdc17f08da05ea123c065173907fe007807503b604aa0f1c4d704ad01060f1804103fe2c4a103c27b04f210c20bcc02102f22e720ffc1ef15bd078e5898b950081058625084a482bf01bc18040bb803e0582026c1ff0846081a020c04103c62bfc58d8b09161a08a40268ab102de057c25384cd048e094c5378b0915fe2b7c5ac80d101750136537803515fe2c6c5848229002e0132274c5230a0112fe29184be89c3148c27b44ab8a5e12aa250c51b0941126e28d849a89b314ac27044d789b2135a265c4d9099512ee26c84ba89bf13c426f44e58a2a142226ec5150a05133e28a84dc895b145427c441b8a66106a254c53309fd128e26784e48837145c20d435d89d20d72123c229048d014e01a8052859700ec1654169807205a20b1c03902c5059601c816482cf00e40b34051806a0142065c0370195033601b80cc893f09f45ad43b9803a2d5a0b0c0d905b501060208b1a819308cc0be404194de01040a98b288083010456f40bb84520584064404196122bfc1148040809f12b425140418176028c004800300e22b3c0268ab102de034c020815e809b019c026806701a2032424f850b094e013c0af437b802e018c5cc42db806a0194026416182c212a424f413787e227a2067c137019e28fc09b8153019e288a09fc13f101d050e0a88a2e826f28dc09b8a250286291a09bca37147228dc0a38a550452293c51b80fb05b60dec1dc8137145d0ee6516846708ca289c0be8bb086f70ee41bd42db945a28d42318465147622cc16d840f1455295651b80fb14a9293e51b813f827e04f45174a399462050c52b4a37946e291c0a98a24856f007415b4a37946e2ea452b4a37949e203c5d9834d175928ae5158a3704520f6c5d342e585ca0f0a459ca2b06f622cc51c4bb382a628a25d8c16d0e2d2ebe05d83cb00652eb62338429083a118c10082730ff9203e0a88a2885ef100417b47fd8ffa203a5bbc215040122ce11484711165297603680ea859b00ec16643b985d20ee2164c03b05c20b221dcc191077113062608a5c920f00e40c6816900260b8c166484b812e0c6228cc52f0a32106a3fec7fd047e090c459480f901e241c122887287730ee41fe47fd909609043fe44cd8a16133226dc51b09b503ee01c80fa830f061c12644ed84820952262c52f098912a628584a68083010425484ed092d062629084d481f703ec0c4816889872ddc26145218a4614825d5c1b503952ea60a98a30974f10044664ba5829e0802268c25509a2130a09ac13504012e8e5c181c8973f10fc1b28476972f12cc0bb4b93836a0722529c4bb09b229462948b44949b10d42574a4b8326061c0bb4a45836e09141164a4180ca2e4a298c5330a622e221bdc37b144907de0fb819702ee064c52682e7076e0ff251ec2e906d907de0cb81770326094409881f707fa0b9c520404b80c6012a2e3c1b50b8d28ce5b68a328b8f072407f822c895f2e0c22b40bf803202fa0bbc1ed02ee28f21b8c429083a294c1028250865b0dc420742b5969213ca0bbc1ed095e0cb45258039031605940bb82b5172e005c5cf432d895e0cb406781ed148a294426081ed095e2e8c1ed834f0b8d2e8e5b68a4e865b0b941964ba180760b220bbc039031605940bb8b96973f018c5cf404b806a005c0254b9f817600ca296c01700320372257c1ed14990dc616c837082ef00d40c5816504a205dc0f78154809f05ac0274371806a0b22196c32d06e112b629684ac891312242574b9d806a013a0f6c18f04a207b40fb8a3e97370fcc37d4b93806a03645c94a55828a29525ccc03500992e5e23384650302061401c818b01ea05a2529c2610499290e03880a28983290c260818f14a5130626082508a0b14bc2824b9584c2092a067c03700e6033a5c9c01f0095144e02b8250891b12342894b91823e2daa5c7c037019d2d2e21a8b4a898307bc52d44b383260932248c491098103fe25984c281fb03f407f8430971b2de4249c4930a61027e04f8204971710dc22a4b89886a11da5bacb7509852e1e0da8b8588b2072c5c1c51f096b14bc25a44938926147422c431b88860c6a5c0c1b903b52dfe03e81ca96fb10d422c4b7b96ba0052268c49309a12de6220847696ef124c2688256897b134425bc5330979122e25b825709161352259c53309651d1e0d981ca8c871d841ab8746893b0d64321448f891e12725bac5330a392dce24584bf03cd139e29984e696e3148c25b4b6f801e00441c8430588e6100c29885330a190bfe17f805906092db601d82df04fa0b325b5c21916d308c40ec4b67816a01c404d4b65846611ba5b1c05901d502fe03380bf00652d861d883bb08612d7e02e801496bb03dc07c843096b70b7c14f4b5980ce02ec0744b5780ce030c15dc2bb006513ae29584ea86f728d41a78a3885b70dec16e836c85630b6c15882a0856f01ac15b803296ab04a408a801496a708ec2374b51846a11ba5a7c45707322d3628f84f58a5e13d25a5c45708ea14745a4c5330a612d1e21c8458819701ec0654b45887611625a1c30d061e00525a0c199080d2cfe0db823f04552cf607d818902652cee17882f5131d) (ReplayFast.packedGroup 6 0x2a5c28f4bc186ce26e25dfc3f316952ef61f78492977706940c2496196ca25825dcc3ef16952ede272853908e9049e09383a4976b0fc45924bb383522a9a5d8c11b07492ebe08d8184975b0fbc5724a3b888228ea0ffc07103fd2ab621e8aac9753019c5d74a35846228d25d3c24316f1203e10c880e8abb08dc2ae4b9d80ae01640b1801305992e362818458971310bc1024adf84c22b7a5c3c443087210fc50c4b8394720e641c1899896e32d944af83ed12c52d961f883ef12b52d5e1c78014892710d42494aa78906103a2e9c3b70ba501ee03d8b8e82bb01940ae43f78476120455343f587ea017c1fb43ab870228e41f883aa8577007415d4b2381d61614074458f886e0e042c784568927124c2394b01867a03a257dc19904b1036e06d846e95f310ac18c4af5868a2b4e1858318808b05cc0224ac38a4a116a55bc0d717312ace0ac8b3e955b0fc41d44aab885e108c19745478a8e0e72298c53116f92a9e1f2846e954b10ec257c4af0e8d298e54682d514c52a8622a841b0a392a5e25a81ce952b10d42394a5384822e22528c4b5039128961c08396845308a422d45d587ce11ba27ec4fd1471138e078823501d5136e12a84bd89ae14ea031c4bd04ad005e00b806300650a2e16782c70516136c27142a196be0a822e9c2e70541171e02c805707f9166e13b82cc816b02d405245998a16116a2c7c51f09ea0e5a2c3c30b089e10c22c2c48516c916061c183968aff0a241cb4413882612b41cc8411082e115c5c181cc882712e429281cd0826115a283c3830a0e0f722bec1bd0112077a2bcc3ed070a0f722bac24304ad15be01180528acf09cc0cb840489c31384288456587060e6427eca2509f915662ac826c8abb00d401c83e7024a060a2acc035007206942a5c11702f50d3608b81e084db09b41a6859b01c6152c1aa8598869b0d442cc426d869a0cec1a680e304da02ac2b48557006a00dc2e0803f0ab2173a1a6c26d069a171a2acc0c7155915460b98ab2869b0d3411a847f154e11bc2ac85508ab70bc420145598156016c206825104e5154623f8aa708de0f3c1f445458a8a2a941678aa08a8b0b4c16a8af4869b01541a180ea84db09b41a6856d0aa20d4c2a7453d969211d21a6c0e30b1610ec0718235006a00dc06e807d012e2e1c2bc426d86b209b41a683510aa10d3601a8037046a037403e809706a22be42ba42298a3e12d45d540ab844a160405582290ab215742b2834d01c60d442b3434d8432156c111853d036e0d342a24559834a15622b6c35b06aa16d22acc233006a00e40c0817b07ce041c10c855908b2147c27a84b5172615fc5a6857c8ab3104421d856d0b1e2e4c1cc8547895a12e2114c225045216022a1c233006a00e40d48b8c8a8306cc03f81ca897700d401b80dc815708942c080ab0453161411182190a8215bc0d982290a960d3603f8a53039508a62b781b3006a00dc11a8b450a3e12d456181ca815708942c080ab069a038c114858b04db0d442c34229843209b41308229006a00e425d8ae102e62a6a25dc2190a86294425d8b9306ae15ca2a1c0e30ba616e2114c03502b2151c1148ab70a85151e0ac8aab0a87164c57d857e869b086411180ab006a00dc1368261069a151c0ac8543152e00fc2de45438012000404d8035018e08a42a18a9502de2b4a2a3c0090002026c01c803715ae031c2ea85438a8601fc2ba434d806a00e401b85490a8e06dc1a68559045e2aa458084c702e62dc45c9455982b215521a6c03b007215642a882450aaa05641a68b2295f7294c5c94af994a62eaa572c24516952ade0b8816d156d2b1e28f84b517252aae01a803702e205b45554aa780b600ec12880ce8ba700ec01c85c3154e174a562c15907bd2b0e03e80dc8bab17541308ac68bab2b141148ac2888f111c0f345818b3e16042ea8557018e173a553c159058a2b922eac0e30b8f17541a885ce8b2b0e0c0ac82c507c116062c08b9d0ad209b401a8039006e16542ed8159155205cc5804595806a00e401b8aa715f205bc57d4581843216042ca810716ae171a5cec035007209b40bd43af875e10c25cac48d08052e361f2818096b7056411783df16b313942644b57848a177a5a6c383073102ae00480ab066e028a248c43b09212ca65b985368207040c0f3449183ce1164081c4910a51040608081030861058613a8160964b10f423a4b1b85ce0a92589c01b006514c6298851c961b0e0c5a74b09873a2bfe5a6845695bf0cc40784acf87060e6a558c405091a1492537c50b1689295601c818b00c101e603c8b8e949f00a400a42df80ce030c019419b871a1134218415b80b2015c1fd404f8336013c0ad427d85be09f2523c1b90472076a51fc15907de2c9251dc245171928e61c0839887570eac51bc4a909e5076608b81d8946b024410d81da945711fc2374a2787de11d213ec27d0541141e1cb84e10a0d11ee23d846e944b12ec0e448b384360782407c231023e0782299c48108dd14be0d9824303cd14ae118846e8a4706e40ee451b8462076a28bc51f08b114561c583890029142e0c482568a13025c0ef45038a42141a280c1a504e513fe01a806500c10ab613a82ad053d13e60118b9c89ef0e4421844f1858200ca15fc2bf017d1336140827f0861129e11c81d884d709c4135846e82bb03640ae44a58372)) (q (ReplayFast.packedGroup 6 0x339e15c831883cb08fc0f24ce598b2041c0ab817c97332e640c24ce388620c540ef4ce1832e09ca57cc3e715f20e9266fc10102d12ebe1198bae875710f41d5408b8472022a05ac0710169337600c803299b713d41ce41d9846e076266cc23708dd335e0da8cd580fe2e12669c67119a30d6c4194cbf86c62de204ec09d0409122e0da8241091504f609e8208995710b420f8202994f0a4c655408d8976023461c49df80ae03c24dec9bd194e277a64bccbf124d0c461888284970f2e1c64b4ccf8b8e103a042c129010928b60dc819a83ef07dc5164b1d82da0952449cb1d11520d4c4494b1d86a20d5c4484b0582da09ea393c72306ae1c9a2a8cb1d0aa22c12380c24304821c02666c23f0f1d03d607a8166999701cc0514cc985960e2413b83a4998f06a40c24cc5831605a2079c31906621084217830f16860cf40798cc3814a0812245c48b0391021611c80849983064c1fe452f888214ba65fc8d3047e21b265ec24104ad0b6616c8ba096ab10d40818b7c81ff056407f408596aa32c40424ca9889a32bc2184809901232a2042c08503b532ee12087f8997308fc4674cb784ea32c265ac2050feb01dc21847a38f4605643fa4cb3810a0052658c1bb037a0052655c239051e32aa657c1bf195d0cae1958325086132be0e08014995b12cc0674cab812e2c92654c87d048a206a653c36513652c962be81df03760052501c09703c10c4e2278313038210c218dc30906ce0c6a23cc479164a27b41b18a02813f113c04f408b81160782652c42f0401328e17882aa9013090c1208808994312fc29b4c9d88923272420c4351081327e02c80f0993b070410040ff9726090407f4c9b958e2df264cc2411769325e21b89ca992b0fbc649c2431695151e2a381c8929324c41a9894899230e0c2bf4c8f934e32361a989f8991710d421c89d2991310d421d886a990f0d9c54a4c8586a61f323efc3530fbd320e13a82a299030e0c1ee4c4785c6311a63ac36718e931fe61f845498fb12141f4852a98f710ec57f4c7982122f1e5e38417158531de121825498eb0c2418e4c73850e163a62ec3ed07512f1627a8bc4908310fc2208840986f0d4462e42c9859230da638c357105531be225843116af0e345ab4c6d981e0052561cac307312fae2418bea98d7043c08e801498d3041c5b54c678622066a561c4ad15852a8621d8aa08a7b14f428644db84860fbc26d4c6586ce25b2631c84504862782623c03b00c128065008c47141131560848c5498c30ad45a64c5f812e076a62ec3570e85316e1b1836513612ede5db8c5987060f7a2b2c1090ac9315e103829498ab06cc27e42a7899a0a9a629c3e908dd310621c8c4098470fbc6134b8d98462e32628c247189f008c06e4bcd87de2f32626c43d1279312e0cc8404989312a42864c4787da2812123c24701b931161f78402988706cc21d81e498830e141f68bf2987f10d421d843710c930f6052804c8b370e2c08883a485c30b842cd4c3b870a0fb41ef4c1198220c623f2cc3b0fca0d843ec4c3b86ca0d8c3e847c58f8a0d5c1a887c2987301540784c3796da028c1974c3585ea2d02619c0dd00ca03c2618c35706a220aa617c35313b930b61428014952b0fbc54a4c2b86ae25aa5bfc30708322dfa1f1c3e308f52e5629282f117290e1e1c58387054130a61b38a94984f2ac45be4c2587e2100a611cb7d0a3a2d241a48bf898430d9c2394b7f96fe0c6260fc7590e8b0d4c3a24c1d908a0d4c4164c1b934a0d6c376430585ea10f41f8836506092946084843514a12bbe1128aee983309dc1654b4f886a10ec4344a5196fa2d3c28f841714a1276e4ed835706a225fa4edc9db06a6262a36ccbfb0db1305e1ab893097f70d645fd46d993160d6c36c4bd786c62f5a60ac35706a225ea609c3590e71263e609835306a2263a609c9df06ae260a608c08d0689303e226838f086126f61b3836313791f163e283530fb53036605835106ae2612605c99106a62782472cc0b11ca0d4c47d4c0b86a20d5c4714987930e0d4c4eb4c0986ce26da603c28706312f8627483a8971b2e345f04c05867a1892601c44b086130061438bff80fa0c6236ecbff0d6e0d5c36e4bff86b60d644c746d58daa0d5c1ac86ae8d232ffc472835b0d212ffe1ab83590d191b564c3835b0da91b7e5ff899106b61b7a5ffc35706b21ae25fec9ff06ae265a32ccbfd0f8a0d6c32c4bfd86ae0d643294bb387ca2eca57fcaff0b012fee1a886cc97b72f6c1654bf987e610f42394aa183662a825fbc36508e52fce5f9845897eb12a428e4bf38a4a13741d44bf1870210dc5a74bef8366111420d4bed870a0fcc1d44beb835a09ca26dc4db17992fa6226820497472e8c5a24be787aa1efa5f2c1ad154d2e6e5cd86fe85db0bb41f5840e97c706cc0e44be1870a0fcc1ee402180422e625efc2cd05b30b64171840e97b70a0c5ed41e383c614ea5eec11b02f92f6e13b8bb0974706cc5d14bbb84662eea54bca9708b12f0e5e18b4a97b311545be84390876210a5ebc36513592f56108804c97a708fc5374bd1848629ba5e7c1a703092f36220824308e92f2e1c28437154103fe07f827a979309045be8b7504f529365268baa978f2e8c22d4b8d886a2e325e2c50f08052ebe0d28bae92bb0fbc1f9895c94030fbc1f98a0097870fbc1f987f0952f) (ReplayFast.packedGroup 6 0x1a326c0c35506b6238a6bfc10d02320052666cccd0f4915d621b85749afb0cd411d86dc8db70d5c1ad86da965b08fc68b4b27965a2c9c2008b2e9af7050407d817a9013345418c480390062022679c24119e5355e2118429085e337a5cfc245173d34961c18d24908710ec21a88429a8f008c18c4d3b937a27ea694c2f51aad331e4eb828912f12fde21f8bf6894308cc69440c18182128254ec23715390e8610f8d3a835303e41d040c9835203225c3c453170d2dee1f28b7a996b070465a4c7588722fca607c43f18e907fe00181fe970f10d45c34b7b8466331a1c3c389070d253e0df8c0e928709d46a349399272253c1b28942956f019455b4277804a2dea133c02304ee0a5212ec25d04ce11ba5c4c421171135e604a808716ad06260c48b7c9aef0f945a94d75847e2f5267cc245036e33e25eac1b7088d2ac655884568fbf04c45ea47cb8fbe1f2a616c3e50b0915fe1c0857e968f30b45a34d7387020ea25eec3e7046606945ee4d4b8466120c6a54a1b886e163c1438b8b0a3e33a428e44fd821213f250bcd73142e0fcc50d4d7387de0fc450a4a19943228841f68a1e978b0fbc5e2858095371214295453d8a7a100a270c3f109c105b61be815e807b00f40b68a9a80db01b40784d719a7a1332609cc130c7535be19d87388a3306dc28c4d6d821234be27a84b51a5e0e626b5cb7d185b14a426b8cbc95e709045cf4ae1812a0c5c6164a8b9aa60e445b780050135151e0da854695132a2c1698a8895b31514579403d807a05b456c817315c135a6266829e9acf015c0744d6587de31626b1c23f048a237a636c05501dd2d660ac8c3a87bf0f7c5ac822a945b06e45168c6c824b14540928c969ac308dc0928b249abf13341514cef99de0f0a6aec81106ae2032505c9bd1415022e10f808a99fb0bcc201428385060b2a5e7c3e502322f3a459c2311165083e1188ce5004a33f2047c1b9041e023c0ee49e1886a27826adc45b0162123c293409f8372083c04f49e193c226d621a8439066226d26acc237022e12926abc2f112f104d611881b919ca082c09a82729aab1b1c1ad89789aa70044003809a8ecb1de43b282f30e993546234846d04e5274e1b089d2935f26bc1b289d893f3277462d89f89a9f0d542a9436f96c60dba6a6c421085e080a6a5c1a904e535260a082728e6f1ce41a8873689c30e042704d3987da100a525ca4b0499325e1f383a48a1308e42844bf587de156a5aac245036e2d5256dc1591a3d2a76091809903bd2a4e216841f0401128600c84a0952308c467e497b95262a421fcc3b707f10f0613a897a817b02f405243bf877e0f04218432386460a8a3fac0750fe90676200819c949f081c5274a93828a2a4a1dac379065d0ebe1da83ae92f70abc2e948cb86aa25ea23cc475086a11e22f4c3e5034e34e22bacb8b17ea17a2193c327101215d42c78c968aeb15d4465823f10c9202642f891b047e2312193c809064e163c401c8031026091443b48038486090440043278aea090c120880286470c9c19184308e071c043818711048a1cca380c7010e1e08fc38f4a999012325a2f5c811048a21d22f4c381075905be2f483510bd505b60b7817102da2a720b7ca9902de2b6a6a3c27f063135163c48709021221323ffc24104861ffa035c06b19b932ee1218cba9a7f20a41ad8666989b25641ab8936980710fc6264baf8c1a0d5c3074ab5903e0d6c3314aa98616300a2e2c20f0a4516765a28b75167d00fe0ac803b006a00e401b803f156a2aa416280c70b39170e2dd83530b8916e61f38bae8b6b170c2dc83510b69170e1a983570b852e9e11c8097097502ae02d80aa897b12f45d34acb82e205bc56544d182b21342055c251015634fa6a1c05b049935060ac85509a7f00d401c826d046606942808469030114061198500815708440554d3d802600440e14d3b822e022a23dc3e508f522a621c8afe8cff19fc45483590cf919fe1aa83510cfd049e1f38293024d34e611b811702f934de0338b129a6b04c41ec4d3387860f62698c54304d934be20b81c89a5b06d40ac822e98c331845134d2b84322faa694c2250a01349e1c184570a3e1474692caff17ff0a1c674417f800a05fa0e6cbff0399348e03380ea9a430d4c3544d1f848a06dc1154ca587de0f7a48fc04f18b1129610684a490f3076c2338430902b10846524575923e21e4122881489a32cfc11f84d08833106418f44bd897a15d268ec00f013519061a986409a3704040b14d198746342a68ac0031a29345e0db822c87430e84685404f82da013a68ac0110529344e14a80130022070c10346698cd20d4c332407380e60292688c01702a903261f280c89a1f01c40534d0d81220782685c0290255342604b8a4688e710dc1f984729a0f0fc4572456787de2f145a642b587e228e415a84f5047a143c2b344e1880613841cb4d05969633846134d0399c2289a680c3ef15fe3204167840299c308f46704c2585e23092672c23119c933fe17886ac856b2ed415a8a3897c32f8429b4cfd84162e02672c20b09492de61c184ad09ca33941cc4b2988822ca45bc44b1894612c267dc26904be11ba67cc43f16522e7a67bc4bd197933d60d98cd499e706d41164cf186ea100a677c3eb092533b6216841f040933ae0da841a99d312d40da8b7f0835336e28f828719b5))) (q (q (ReplayFast.packedGroup 6 0x8e46598cb103b519ae6c2866a9b5721c456d88ea8cd719941ab866a99270fcc649483d887210ec41e49d986a60d5c4ec4da98cde0d6c4184021804205f2032c0650301045608a8b429b4f347c6064da588a6040a4c0c9810d6a0d4c367498186b60d544c04da386b62f444d34da191da0d6c34c476b941a21743b588c319fa24626cfc83506b619ca32ec7cd06b61972045c11f0115367614781bb12992dd622c8b751a3d366e1ab88349b33047c686490787d22d423f2c7e50bd2241c0674d958ca60d4c32b4d8986b60d544154d8586b20d6c416487790720d6c33a481392361ca6394891715b621da400c81310be35ac400484d8cda0d644264c09981222d26b1c84d06ae20ba695c66d06b620ba68bca07121e214c3b18cfd1171283e48d8a0f0ede231467ec1590b3932fe5e988c08f5b1eb41ab87a69977114c1a24a9395261fd23f4c7e906ae1f22131c11f0949096e12d826297770d541ad897c8daf2eec36b40218042060232dc65b06b61f22582cb7d0a52135c28f84c50482326c58284ec996b0d4c4f7431396de0c4a604c35711291b5e60486d698df04040be4c1786ae25c2604c35b13112eee1ac8d8496670c2c1974b299812275a580c0b500992ad60f782048fd71f3c1ab87ea94c7006418c41f5885e07d41974a2d8bca060a0f7c1b903de029403881da929b02644a64883910624224b4c36714a518a61aa86288417082c684494d81120052357c6c906a61aba10ac44d0262085404e808f14592506349893f86aa23f204ec1c1013924ee1a989969253021c00a488386ae239a440c917144e246a353c1b915221a9c0388204901732d4661408f823a023a353cc6b19c91a96498835b0d491a8660b89528d3f012414a467787de33f231dc63b06b61cd2331c51301d517d61188d2a89f324e41b183671275079e5d38d7c8207040c4128969129a222c0db824506a2255c198893f06ce2ca2081c1e709f219dc2fa81b7020610ec35387bf170a0d6403f8959067a18622fac677104e1e0c3318a4d0d4201fc19e85f48cef1fe43c9843b03662e1433b85ff867a17fa0f3c1e711062eec65d8103848a06dc21d81031601079e5718b010a3a12dc440880b087606dc0f344f9956a13e4531869f048a1a9c1ad89368d3f250421d84550a62147c2628d17069624a434f49418d4e2c041ac851d12b212dc5ea833112812ad655a84f99666298c637843b012e08e422a851f098a32ec52280c501ba221427c4cbb81c63132637cb3314c62b8c21d84550a3e131468b8bd311be14c41a588d696672ccc5ddc0e31b292cce571880a94c7298c440888381c628d2440c88d0ff22b8c4408882966306946888bba910b08641a6488196fa14745a48531197e0d9c442833111012c0622b8b7d0876209a405c827104a06244054ae395c6202c5718d6310dd2b8e6c4823f1976209a56ec10102cd2afe68a8aa28d3b24a434e4a1b8702286a2f0c5e106b6183255ec15918b12ae605683448437024410d4a9f861631ba34ec69f06a61a7218ec30906960c72350c66306b2208233bc67706b22212091c12306b60d6449541238d420d5c34e4113846e0c646c5830f061a048c089801494c719dc1ad887e80b301640744a6183e20552077cb0101dd13e607180e101be02ec1a284f915a50b5654f8add02e22b8a169c1b50ac90b3e16a8a6105a60b3c55c4a6196620b5c55e4a5f94be298c16782d714c10b5655f8b3505aa2cca6cbcb8f01b9252e49a8353129924ce4a5835312652a86143894596fe2a82496c945125936564108357103d28d651a88849b2723541ab88d89b23088c14a495592660d5c4aa492f925e25423ddc93506ae255a3dbc7bb06ae1eda6c7c0731865360e6658c3298af025c6c144df885610bc26f450798ae2a8a162c2c50a0d25161a9894492530d6c1aa89289b1b143c625492f86ae24ba659c09319652e565ca8454951301c405247f58fea029252fca8914bd31761c28c5c9b1733640ef4cdb812e336a69fc0c5165934ce1f68c4a99b7142466cc42f0631313e1f38b529877045c2844b1d847e2c7459f4ab1886e0fb45584af7812e08e451bc319085e076a459c381072e28dc55647e587ca3362111c027189d086e06f8343067a1b7411180df066e08c45c0821b087210ec69f421b9166047406f833d020e086c3f286d508aa336c551421b8462024410d8b810ab12b6609d8d32946b0d5c43f47e5837628d23edc3ed07bb0f7420147d38fca1f4c3ed41ed83da033a421c43910852a8e5a183188a8b151456c8aa305ae2bda2a9c35706b6154a17ec2fd081d0d3611b834c8db71b6c35a835913191f4e3f583670fa5302660489fe95970d8c1b0894087bb0b3c1ee4ac7958e1152281cb8b0a0630ea50ccacb12f5285e50b8a189b0708345234d7d885e0c341878c6b0a11078e0f18bb49ad30d4c36844df9ad20f0a176c44308d611b427984fb0952137c6b982ed055517962f283311af91b1e11f82568bcb1b1c2f282291b05361e1ac8d869b1332ec44646c7866208ec11b86588bcb0cc411b823b0cb20cdc2f286c70476361e1a883570d5536161ab86b08d8f0d642f2c33104761b1c31383550bc91b1e11d833100fe1b1c1a986ac8bff19dc03f85fe9b0708ec198867e9b0300d40bd41898312095a347c00901351a366c0868f06a6) (ReplayFast.packedGroup 6 0x40c211842d03a20c74143839705c20fac1e1894300f23642117c84308aa081429484d704b205d46d08c23045e21ea1ccc33101e90b8622d851f09ea0b841cc858110062d2c50843998732219a170c843172a0f842c0899705c220ba1f0c843134a22641178832872f0a1c198884308ae147c27a8c7a86ff15242e1856d0512153a18ec42f03a20c62020c3c500810956217830f061a31ac0ee42059a5621dc12a835b040a203212ac6670ce2199414488a8840b0d6c4148b470ff507be6d5872282eb1a6c1ad88f081eb1b7c3358bd10d2101061e3804081ab2004039c80314dd0106020821b01aa01cc02040d58082086c06a4041808203d422681b9026208341028175046233940ff81b9089a08340988201040a08c40f783310372113410681310402081411881ef18ae3394083823d0dbe1b6421a8b4b161a0fac2eb837e82eb03d40dc844d041a04c41008205047a01045258175014a202c00480771916115428f84f5072e166448c41758796095207ac31d01aa0104644845308aa147c26280f502ea01f404b827f1ab618a20bac21902ea146a07ac55901ea0d6413f8db706890c7606a82190082322419884550a3e131407a835706b209fc57b809d050e041c584899484ff1a1c37486730c8e2b6c37740d58082322422b851f09ea03543b5827f174e025c6be8319050e160418e886684ff322422b851f098a232c13f8819100e35ac435439999120c7650e822f119909fe6d18da081ab010464484570a3e131419880f506a2035207ac763140e214c5048adb117103564f88903108e22bc67e875c816f2e9c6da8344813b08e4501404181aa010410d80738372113410681310402081403985c5030e02dc0aa4073841a113409881b90402350c10681b9089a04c41008a4b013a023c10a8c6b16ae09fc25983c2808303540dc844d041a04c41008205047a0f2c18e8073046233940f781ff01ea2d2c5dc853107d62e3c1bf803b0b920d24020437f841e0834098844d0d4e2d5c166c29d078501ce18e81b9089a08340988201040a08f452582550fea01cc052842b06fe0e340388add049a148c02f810716fa2ee4298851f09ea0b341cc80410692278a12ac1b9089a083409882011496061c13c824d04aa016c161431d8372113410681310402081418e823103de315c19886de863b06e4226820d026208041028a4b047a061c13c824d00b6095408382c30fea0dfc561859912350b0e0dc844d041a04c410280a118ce31aa12ac20d0a4633740aa40d58796114c08182c301aa086c12a84ed067a210c22a851d1692162c4028851102e2bcc41f42558436210c19e84550a4a123410f8255012232e212ac8570e1e30d440e40d585860f2c31b84530206035412a823104321214071831d07c22d5466943e18d0a0d6c44c431d9772338461142559086115429484d709da0f8442184550a52135c117887b04aa1c6a117c4550a3a139c28f84c517a6291447b831d1201035642185a701aa21a442f8aff051220e206ac0d501c6306a06ac2190462115428f84c509560354586810716d605d62148c7c81ab12143b788c5036e0564248822f047a038c13986e5032e03540ba45a79086115429484d70b4e1c3c57d881c8b4f115429484d70a3a12dc3998afb0b4d18de16183cb1975162e5e8890d11ee2e7c43d44ed96fa147c282843517720fbc61188030e063164586819902b2013a161c33105850f8640284ed0e150b865be851d169210d44018881177232fa161c3370796114c185844b05862eb411c8ba7012e2bdc65981db03c20a1c1c6829d0362041c62880c519960cbc1af8ad902760fac6778bfd1b5e36b4584841116b62d3a161c21905862e9c3488c770b150b0e2298219090e092c185844b058608e404b83191b060f840678b6d05c20cba1f0c23918a50b0e22d851f0a0a131427a824b06162f5c39483971552033c36c86910cfe0b0c1c18c770c6e0f821cbc37f071a0e3c1cb894d180d1ca64268b99141e2f4c3944027823a009c0f04d9b86ae242269fcd3f181132e6472843b08aa147c2628c7704722bdc6288d3f112531de5e9867e8e13253463581e08c6f056431b83590e112f5e0e88bd7063113b640b819909d91cce399871f1aea1d5a12ac19904aa31dc65c4d0384822ee2652c43b08aa147c2828b0d07062ee46118ca5048a013a287c3ef0a1e14d4681840498d30dfc2168c690731106620c84469103200c4404bad8cd61b7c33f8bad0db131ee357858117f7155436683530d6515561aa835b12fd15262e1856d0aaa31ec2a4458b8a920d642c54bd7850e116c28f84f50cd61b54348858117f62f4c45b48b5921235d445a4bcf909e0d5c4184987982a261a5e0c3ef17ed2e66340835911692ca6234846b02f904a66cd8852822b025c66d831902520452386c8670e1a056440348cb8ce61ba4323869915661a1a357c6af06b6232a356c3510d592c9604b811305220a3408b8b248f2f2f5c5944787847601245e7410d800a04345cc46f78f961ea43cb86f715661e1a41ec437107926be4d78363178136de10c8db4941f283c42f4db5812e08e457b81db1b670a441468cb09b630d5c3fd4daf8e9e0d5c3b34dad917a0d5c44f4d8592ee35d444f4cb3812604740878cb2894f1f2c0848ba317262012049c239094e07840498cb09967)) (q (ReplayFast.packedGroup 6 0x12dc27380b10216124411384ab0fe21f2441e84550a3e13d4648823b0a3a12dc292848d05e2101c0cb847102360f9c20a449183ce025c08b83e1063201e4143858108e2124404988c3047e1062248c9c312de0fb42ad4471937e35d445f410b816208ec0e3883d08aa147c25a845302160f940d383e1044e1f2c5f18107082b05f40c28b3d1a21042e05881c7107a115428e84b70a3e131425a84f508a6105411387cb17c60da4085816b8a3a139c28f84b5063e2dfc64180a915d5042e0b589730afe042c59f88a4882b147425b8525099e071c0f38097022e0c6403c828706d2163c4c98ca314190da625089c8868f1ea43d880930f6502ce28f84b50a3a2dfc5f740b1838e02cc0588347107a115429284dd19a20d6c414883101260f346cf43478162071c333866f0ce20e1463a83f30ce902c61a380b30162071c41e845506d210540e3883d079a115429284dd06b63684474809311c110561e6835b0a4a13745e984151136024c44744158a52135c4cd8afb0e910da61a381c7107a105434a838506d1105605880b3068e071c41e8455082a0f3422a84910a49105628f84c50c8a2acc3414347838e20f422a851d09ce12dc275834711ee0c8620c8321063e10545f9847112490d1e0e3883d08aa14741a381c7107a115429484d706b61b1c44c44eb93922474250cd75118d0d1e27384b70d2e1b0420c82430dd902ce22980b30689081635686aa816702cc1028da485b715fc41940b3838e0b6c6d280b3068e24fc41e84550a3e13d4648860908aa147c27a8581050e32441c188710a320c1c18c807d1ab502ce41e84550a4e123c1a3835b17a602cc300436997e60fcc34d4347907a115428f84a11b4a115428e84e7096e147c27a83470afe153a1a3c38506e61aa463a8321063e0fcc1a3836909d60d72250c4f50d461b8464886b08923124424684dd07da024c625863e8923115428f84c511950b6e0e3883d08aa147c27a82db11ba2474250891685b720f422a851f09ea0b6c41e84550a3a139c5e988c7118222942c78d5b050e0c7c03e830706310b6e3188613092218b2058c0b1079a152c0e3883d08aa147c27a845302060b6c28d854906fe0d6c2ae85f30bee286c2fc455d907a335c3fd45498c9a19bc3368a1b0cc1146e3e586710bf6335c40242db88a6040c2a581c7107a115428e84b705b6146c2a482e1063a180c5e9860a8a93115429284dd0a920e141d6455587ca06142998017145d146e28d831d0a9f1afc3498d750d01146e32a86511aea193a16dc4550a3a12dc28f84b509ea1f2c2a78aa50a360b6c248454b8162114c1f0c12506890cb648a8c9111d104961f28117034e08dc0c284810a66092c06787e5065902c6092854b0236071c41e84550a4e123c29284dd07c215546d48c5d0f1a19cc2fe807f0161155622a851d096e147c25a85550aba15b42a086288adb1b0c34c8d750d0d15763d98bd30f41155622a851d0a4a137462e841b0a9315243d843e1907a115429284dd0f960f84338886110ce17ec66a8869082e2ab21f0caa500fa2be414383e10aaa18cc17086e88aab14942678ca30d490f8630f82e10d6504962a5811b024a0a3c149831707c1049611b857d024a02646c5454f8dc618b42a087ca8a97114c0e383d88a932f4c3cf451b8dce01fc318439597460a1c1ca894489db245448c809311e912ce1f68d72894315fc47544918afe187a17ecba71b6d07d621181f48437120417e41158462086a03cc079174e0452221c47f09410fe618a8ae085cf0b9c1fc43e18aba3582170c43b19e904962ae81248127110c62e4085810a024a0e3c3cb038d096622d851d096e31e4248872c838f0f1c1e2845302060f8412c82e1038e12cc42e883b087220bc5ca83ef10bd12ce12c843b08b612ae28e841b896e07a20e3c45b0a3e12d427a851d070616045a68c91063a0a1c0e38b7f083610e441442e184b2114c08183e1154a163422d851f04522a9427a8c910ff5096602083e104b21ecc3d782e10f010966229810304b2010422d851d096e1e2c3ea8d750f39096622d851f09ea0f84648804104b20f820f4c1b303d10f861f085a289231c2c3aa8d750e350f862c88bd317a2233a1ccc35313e90e5e1788b4086ff1e2c6488784863b116c28f84b509ea0e0c550858085c332943da42db80fe1b0434b8d750d090b361aa87c284b31f343d38785192a1f3a10dc2191b32086a117cd0f014e06f428d4079974e329a020c04100f2076610f8237022e343203cc04100f20f2c0d0c1a5110a086408b809d0132076416d8d7a82d3112c21682cd196103560c28183034205a203cc04100f2356408b809d073201046ac8079069a026408b809d078a0f2c22983c7020603540ec8197045d07660ec811702aa005c019854b00ae355a06ac04100f20d3408b80bb1af501e602083c51ab2045c06a807881eb276c2c0898681ab0cc407a845b19b6147c14384f511ca276c2c080d4820b15543594079808235641e283c708a608dc0a283cb020601e461d837f0082045c11b83c51ab20f1c1e581450afa01e4229810318762a745ab81051ace0b82082c10502ae2604102884308ae147425b851f0a0a13d463d86af05120f846b2825885c3010411b8117078a35641e383cb028a01e40ef814f02d202ec2a542599b0a23c203cc453068a) (ReplayFast.packedGroup 6 0xb3215ccc0919fa190a12cc33d00e5050e039833d11c904a6083828719b5042e1a985ee810b2bdc5d3828f010902c604a80870a2901e61e2811b07ce0f4420a4073816201cc03c82b90662214203cc14300e619ac058833100e6042c0f3828700f2116c28f84f504b1042e0a1810b025201cc6ae845b0a52135c184878f1ad61dfa184c3090b322bec38043098e1a201c5e4886a83df30c460e410b81620cc41e6810a825304a40a1c331016104a605885e500e6050c22d8525091a114c113810b02360f9c1e283d1082a065c0948ab1080e208c42782ef1061042e05880731ac60c2c22d851f096a13d42c0828706320ccc03e8da51922042c4168bab1b61050e1e38453079a116c28f84f50bca0c240838b4d100101ce058807306622f4c5e88dac80e701cc0588331121a0d5c475407380e602c419880ec80e701cc03c81ef063a02c40a183310876115428f84c506d232546d78ab31b590da668b8bd106ae269a0f7c07300f207ba196c2f51a7107be0588331063a050c21d84550a3e131403980b106660f1421d81ef06ae243c5008b9511b1050e22982270162179403983e702360f441e2841502860c745a98331090d0c761e6807283df07bc4784309844e0f54184407381620cc418e8041065a01cc1a3c6df19261b5a039c32d168a147c27a81e7050e1604039432d887602c4196833111050cb622a851f09ea02c42c0828703ce0cb2190c177019d0c7619080b1068e10ec22a852909ae0c744018256863b0c742cc8bd119990d1e21d84550a3e1314409843b08aa147c27a8581050e0c2c26284b5063201f43a386f30f22056468f87b4864302c4190834706d2114c113837f078e0cc41ca835717a622521cac9fd192a27fa1bfc45307b21794184810717461f1c1ab83310fcd0da621d84550a3e12d427a8581072a36946488bd30f290d1e19980b0865b0cc4348432181620ccc190843b08aa0f1c6d2832d0f4e0c74473432d8a4a123428f84f5192224642ad83ef12350c8621d84550a3e13d4190832d11b50c862f2843b08aa149426e851f09ea114c113832111ce2d340838c5d061223b2190c5e50876115429284dd0a3e13d422982270642041c21d8b0d0662366a190cc5d061236942bf89188613069c1f2841485a32cf40aa416b9ace13fa059cd330e8102c605983d1016102ce059816b01620ce416842db98e6079a168c85105730d5c419416b82d602cc05883390cd5071e6c4866882d705ac05980b1038e20f422a851f09ea0ce40f3828704b316046b1416b81620ce40b541e987da15e4168840282d702cc6b180b3038e2f3c0e3883d08aa147c27a8581070602cc0b58a1b1b6216220b5c0b30162071c41e84550a4a123428f85050f0a0f543ed878c816702c41e882db038e20f422a851f09ea05ac05981e904b20ae40f34259816607a40b5825911050ae614385811105096618e87ac83d302cc0b582db0162071c41e84550a3a12dc28f84b5122e247447b81e90e5a0dfc0f384a683d3169425b834703d21f2a059c16b05b602c40e3883d08aa147c26284f506d20c2412c83210a360ae41c2851d096e02cc6ba83ad8f360d443cc4321812e08e40f382870b0234fc628425984b21604190828703cd0c261b4816b05b602c40e3883d047602341a382b908aa0c241c280b30f890c2622a851d06120c743f441e783ce212a1bfc2870b1e264c1ab88b486d305ac4ed434784762c9216dc0b105b60ce434842db8162071c16d883d08aa147425b8339068d0b6e19c82db0d7a0d5c35443479aea19fa16dc35b06b225b20b5c3390163369416d83690161042e27a837e81630b6c08580b1038e20f422a8525091a133c40b816b068e1c2c1d683cd10cd0eb662583f110d10d1e2c9831f079a0a1c4338ca3106505ae41e816b08a90b6e08581c7107a115428f84f505b6218441e84550a4a12341e688631062156c1f78864863f0f9c08d8c9715f2166c1c4809512510b6e4308859192220c20b5c51f09ea0b6c42d410b9b4a02c40e3883d08aa1474085831f02d613ac1a3416b88aa147c27a81e7012e01e418c82870b0224541c28bf307e6246a085c16b02160da61c281c7107a0eb2190c31d0ded09663a98ab31145042e0b5810b0162071c41e845504b2146c1e684550a3a106c292848d0fe21bec5a082f10f910c2620d87ec84b3147425b851f09ea079c04b807906320a1c2c0847082d7042c05881c7107a115428e84b70a3e13142298309044e1f2c12c816b079a147425b89c11aea23020b5c525091a05ac3aa89cd072e25ca184c1e7012e08e418c828706d201e4628858f018a2cb44604079823e01e2085cda5038e20f422a851f09ea1474085831f06420f3418488f5192223821a3c41b0f610c860e3883d08aa149426e80b102160c7c229832109560d1a190c52509ba147c27a8ba7012e045c1f0811300f20a1c2c084ec863f20f422a851d09ce12dc47b83211239042e058823b038e20f422a851d09ce12dc292848d09ba147c27a84530216124411384a1034e0f342a485270613139c25b831f08320c243fe45498a3e12d45f181070aaa0d12293c7d519221f0228dc4550a3a12dc28d8d7509561e7a28dc7d7063a26fa250c4a1038e042c41e84eb870a0eb622a852509ba0eb2250c1c708a620f422a851f09ea149426e848d0a3a)))) (q (q (q (ReplayFast.packedGroup 6 0x91e0398a98841f108420f828483c322f4489823f10ad074e5c782468343083c0e9417986f60b42063c0c7067a031c0bc83430db905e606380911a1a047c0838337108628dc1438b090da9031e06383d5018e0cfc19c8178818f068406340e980aa03a20edc3f500e6045654c8a17165d031e063834d013a045419d831700b20df405d807317420862063c115013a0cc419d80c703c2076c51b8107023e06f41438283814e092c1418a9915d10a0e4218b090d5d031e08a833b066202741258089062e343c6b3837d019a29040398165153201cc541849f018e1522136c3350db908c603986dc843b0f4c1a2411581da027608a809c84330b3c0d1c6b706aa260a04ec09d0672009a04ec219013a068c08b80270462076c548826d085e36cc18c409d804e0f5404b809c82e304ec580409d843205c404e84a70346047c08386db0dbe1b541d5831c82e3009c1ea81708357290c181836d065d05c610e81ab004e0cfc0b8421d85fa009a107c9af13de0d844e541d3935e28120ddc9bd141634ec1b089d48347009c1ea802705fa009c1eb81a283570f2c01341a399ca009c0bcc3cb02e31b6c36e81ef0dbe19fc683831c815f1b6436d86dd18461b7a04ec333004f0864013408599be05ea013c115004e08c40d04027810a009c10c81170139021601382310432317c0de8027043208c404b8af7171e3142028c2f506ed009e01383310109009e10c8a2f010a0cd4013823104c602bc1ec8d590462098c6728107010a0b0c27680410bba176c2ef85d91676159a013c027066a0212013c1790292021418581bb03a609f40bc81a5035601440d18559032e02bc17f821904622da4211802705ce346c0b8895506b21014288852118fe0e5459c4171841e152450b8415160e2c8456081710ec9083e63f8525091a1b6c20382f51a9e34a20e9c21902f206ec0578085061604542ac823102920f640f08b6906ba0264211842d196204d418841bb8ab20864042823103a60a741c68aa9037a06ec38441d3843229ea0bcc0af0432021408a8179101e2d8c1ec823103c204742ac813b0462076c08a816909b20fea0bcc115015e08640bc81bb03a6055410784d90265083e0578179043202642ac8cb1010a0a7453d4179811202642ac808517222a7c1ec40af87a606b405740eb88962d5c1e14027804e32da057c115010a13645b180eb09fe057c02a81791522083c0dc858700fa0c5c04485150506297c36a8c6909f612b42478525015e18945be862282f308c42418219093904d616480110595021609a837f08fe0874118809715ee027404281db1a2a10a429580e102f2365a1bfc13501c60dfa1cac965126a0bcc4ab4135843204d217cc6150c1a0bcc3074135822a08c409a81a180ce106a0cfc5270c560bc430e413585f2067c0aa813516d210a454d840d03420fa41e28bfb08322e1c275845485f304d40cf823119ca12140a08273045f063c12841f793ce0d9c4e2419f823a06841188115033e09b4117810f07c207dc13a8a6883ef0e540cf8135078e0cec22881f6818f151435b889d0e9a260c0ac80c715ad07de1188a3703a606841ca819f04da06b408785f5023a07dc1f084cd14f5067e5488317026a0e5411885f503422a4452081ad03ee14cc1be810f02ce094c20483ff06e613e40cf82cf0209067e2488a5f07b6067c25882f887b70f6c53a4549859e268a253c131094d0e5609a81a1023e08c4242814904e607dc1f48cfa834304540d04135822a04d41a24359872a0d621f0ccb107c1149e17782f50c41146e1b48d2905ea319228cc95f127a0d9c4a344f9893e29ea276c5b10b52165c2b0854d007e16b2275c52509ba079226cc05701d50a6e14d8060895711345bb44a7846206e422682010372113455a44a189f224e4565895887b729dc1ed8a70872b2dc41ca449d8cc609ca248ca8f151a0f6c5394419826a086420c447193a227dc1b38a2088372c4c019809903c110661188419029a02fc0f042d585aa1de220cc37f090a28bc2958115034229ec1f483c51636285c540441596722cd41ed8b1e86ff04541a24135867604d21b4c36906fd04d608a847f043a08c409a840194ba09ca09ac1150792087409a8115045e0c0c1528aea871b10b41c6838f07c325340ed43a1887e2fb21cac95d12cd0dfe4dd8a0906ce27e21b4cc5b13a627e2181c05f04a101be037830286bb0e8c6ce8b68826b11240dc8ce508fe0874118813502762ad21acc96112c50d1e5788aed08022b9a15cc515195e161a0f2c1e506120c1c15c8bed06aa1ae2196c96b06aa1aa218ec9d912fa0d444c4430986a60d6c3698bed0d950c1e5dd86b0840b154c102835906aa25e2163c32d012625b215cc98517da25f212cc25906b6190212cc63d06aa1d0a094c25906b604a212cc89106aa19e20f2c439136a0d5469041d986ba1364163418383362d5c654407384b201ca045c107178d01ce0f78073067a022c4ed4143807200d40c1408b80e60cf4045412986a619f2045c07303ca04a404581e5028601041a3412982860794039809102520ae40ec8b9919fa12743b042b98876115c28f838315fe0a1c18c867f060e1462094c43b0286079409482b900e60e840f2412995fe04a458642cd859a36520f2c2590f8a01cc19e8143112610ec22b81b30a3a12dc0f242cd86b6) (ReplayFast.packedGroup 6 0x41c0ee84f30952067c0a4808f05da0c244ce41f7813a029c0258523023e0f6419c834101d9079e17a8cfe807f176c2ab859f0ad2170401f85ce83cb010436e41e1862e0e920efc1a306b635a20eec39b159e0e0450a41d786722afa0cfc97506a626ca05cc17f040e0e42047ca15139e0bb45124041808235640354083833e0be2020c04100d6098c236811f03720834291809d03ba0e942cd841f0712075c0478083002a350c05c820283af010408f806b041a098c23681dd0b360e941e885230712026404481d683bb010408f806b041a0c5c29141d7929a0e1c02a81d5806629ea0e8ca191591010602083c703a106be13c820082b706bc0ad41d180d6029c0e883311a1202740e9c6df0d2235ac33f41d1813a029c0358b8703a2115429284dd0a3e13d4684804107aa1abc0f286a503aa074c47541d586b615fc37341d3934a25cc5a3889883a3342436f86d903a20fcc18e4195832a01820e8cb8708a6115428e8b490cfe3034346824108f102be2358141081d0106020806b014e342404e845303a22604346825903320cc405741d188a62e1c22a852513021a3412c84dd091a06645a080af06721a740f282f10209062619c83d882d314a426b8afa824b0954551887916de077208ac3cb09bd029e106806b814e0f3404e806b00960884123406b80d60274053812502d202740258221022a234c509877d03ae287c4d484c909ca16544fd4115809608840b48115106e08841a98848822b04540c481b70882095c5b984d48313012c1108169113a0d4c4584169814e04541e3816914de21942858b8a82d3062408ac06b014e0274092809d009608840e8881b10fa249c0358115098e12fc5ea833111f101ae04e806b014e05a42f481570096088404e81d303aa22ec42a81df122107560e980a702d217a40ab809d03aa078445e859d10ad078604e80a702d217a40ab81d3031207564898875102210d45ba41d3809608840ea81d283bf130c59f41d5813a16644724169813a05a4035c06b03c21ffc2f5406b80d60d5c1214169809608840b4898e83a70d5c1a8898282d305a41ea80a682d3012c110809d03a630fc0b4810303aa166422c851f09ea02740ef83570afe242a0efc09d05b623a20eacc3f08b214a426b82571105074e1e380a6837b318c47d41698096088404e80a7078e1b7461f816908ae147c2948691025219ac18e8259098a135c58e8bf082d3200c4008a6f1281056e2e3821a814f0274125804b044201cc54c815b078a029a0adca1702b5029e053809d00e6012c1108a1704962a640adc3f502a62a1a0a2c04f0809045e21e83f1176a0e045f040a78796029a08ac0731246206c3988adb10f9031e19c86dc814f012c11083d90096054c0ad8115014e045c11c816903be108c02580c70662027411081bd085a040c25d8287028a365c0248cb707860fac1bc80731532092c542847103a6284c50f89fb058a26a20e9c84108ea07dc29e853505e213d42c089a282d3025c053411582b6029c11c804b0296025c0ef81bd0229056e0f380a7818e012c10f8221013a053c0a5814502d20744053815b01dd029e0e983311a2a05fc05381d5046e15bc0b3803d04b107560ef8423085a0f0c02c82ac83a7092c54c8a3106620c640e983b71505074e210805909bd074604e807282d3012c0a5809d044207440ea824b00e62a645188a8307620eec67140c78096088406383d8822b08e408a81d2818f012c110809d05a2012c0a2814b013a087c2be80c702d2025c66d8ba70a12108c2168219196e01246cb42198786056c07841698096088404e8230818f012c0a58145013a088410f82310206031c04b8cdb0a1206c44c7845b0a52135c29284cf0a3e131462880c5050e08b46d6853105560dd445c871915f621d2063c097068a360c54c80970a12108c66d8ba70afa031c0b481158046365a063c3eb07822ccc1af849303c201ae6d6835711e208fc41c405387fa103a025c04b018e08e404e833d068608c2025c04b07aa01ac14381150096027412583d3079a345419380530431077652781dc80a70cc4029406b80d60274063823905aa0154077406b84320454063833b013a11b411c804b06720264125846b00e62a64035833100b62a0a035c06b02a2333c0194219813a031c11c80ec83b700740194115878e012e025833f013a092c08a81da83af01cc3be8073143e234c4938ab310d904561e5804a80b70164152404b85ce0cec08a809d018e0b9c1e4823700b6012c0eb810f023e047419e8aa30662345406381d7023a043c5518287023e041c11c809d0505016e039805b00ba0a12025c2e70792027402580731532092c18b833103ba0cf40de8053814e2ba2025c0c705ce0f2404e804b00a633640ee4053846e08e404c837d00e6014c10c404b85ce0cc4063809d079201cc54c8237049608e401d849f067a2a0c02582d584aa0c62025c3310152012c0398a9904960264035803302b62e740348b2705a9090e17e8245048621c217ec7fb04822032173c09d018e08e4173834301d90b9e04e80c705a308e411842c9866e03b2153c4cd16be0a9a08ac3f5013a01cc125811483a706f40e940c7818e317c06382c9174e32ca142c3fb05090b2616480c7069a06f400381d28593025c06342858072092c2ed85690b3e177c2ee8a99147d)) (q (ReplayFast.packedGroup 6 0x39604e8ce501c903a61f88c748193027467282cc814f084424281a50a02039c0538d3502a9029e0d2837b006605ec0028cc48113024435780c9013a339419883c7014e0ce45c3808902be145a044ca510c7603a43a48a1b011103a65be851f09ea29441ad857f0c89032604e8ce50662029c19c80e50fb210e422a83c702be147a053c1ad042212141f280c904661404073810d1989027619e80910d5e029c0748331067200fc04e4125807e0b32074c1251912115428f84f5096a055c2c0818d067203a20c6c621106a150435a41578c661ba42a08866824b00fc32e40e985123692072cb7d0a3e09646b682cc816f354c15182cb05d5029e1e3809101d203240c983eb187e039411981ad08aa029c11e8124814f147c26284b509ea14940ab83e5007e2d2c05380b716f209ec4674125831a03941f280e7188e04920c9c37d176502be23680ae83130d446a74149810e0fe209bc13b1af503a6048813707aa052401f80e882bf13d40c441498daa30fc22a851f09ea057c0a4413781220ce401f86af187e115428f84f5026e06260c48d6d029106263e787f30afe1efa0afcc3f08aa147c01f815e82931dcc0a4873e82bf35b432c41498afe1d3a05bc03f016e1fca09bc2590d5e294416640e98daa09645288658816f00fc3e7857f17cd029e31786e50fde150442f4091878a020a047c3bd03e9020e05b80831126029c47282411819020e19c8083079a02dc04883e70476050c074828706622e1c22b851f0a4a147428284cf09ba12345a484e70292023c09b815f032504de4b18ca31349023e05b8b8708ae149426e851d1692139c0a48b8708ae14745a48525091a020c11d83e7016e04dc54a8c2307de065c0be81570a0614642ad808f031225c209bc4570a3a139c292848d026d05265c381af191a067c0a4835317da27aa0a4c9cd13e225a44904091879a02dc01f8331170e115c28f85250a0a137424681d701222e1c22b851d09ce149424684dd026e2ef41f781d902922fd428c41d9870a0ea2082c34903b10246082809102bf07a465a41379292057c2ad8353026d075e64781af06a627ac5f689f0835f269c4d08bed1335067e45388c9063622ba041c3d10105064e4bb8093133d062644b896912f9057e4cc897f063625ca0adc7f70c6a335c46841498e92225c3e48b0511d102c621580b1063104e63e586ff16b21e9205bc3d1016d049606780e71645047e149828f057102de05b81a5023e0f1422d851f0a0a30344ed831d11260fcc1c28ac50239048e00180951b2d047e07183c5010503be1378261019e313a05bc3c50106114c05b80e301de11a423185b5023e0e9421583890632304404a80870571047e06f846305260a3c657839f0b0e0d12077c0ef0106038c11a8273047a029e4ed8c0d177e0c72041c11f007e029c1e6845b0a4a123432c86db0db2048c36f867f07de10d4201808319ae079a053c331170e0f340538980823f0f3419e8337170e1154292851d09ba12345a486db0db2048c36f855307de0b1c4b88bf71311014e26c8b6302be014a077c211016d01e611d81a501be01e205bc0b701de07ba062c78506ae1e2205bc0ef016e01cc5ee81570876115c28f84c51b4e224a05bc0ef016e01cc11a803f08761f140d98457095e147c4ed889300fa12d4262811d1a5a031462883c516fe2f2c18e411d986e307a08ac7cf072e1efa087c1a502ed04161cc89a481df02dc071807281d3325c0588af880d301a40c240c787ce061205bc0e900e602dc1e680c70db503a603980b7078a2f741e680c702ae1b6428186d6818f06941e283e70b0a33241fa8320816f0f3405b86db175a02de01f80b7018e1f3441a86b505c20cf431040c7816e322422a851f098a0d6c13f40b7878a02da04ecbd90a3a2d240638105065a027435c8c870d5502761aa833d0139031e5ec8525091a0d4c34e835b0d9a2fd436940b7867230fc19880a78d3a029c082830718820cb2053c35b06a62e5436583ed0d99027e17a895905e2264204ec82b0f860b8430d40998d0e0d6c44d40918e9e23c44cf8d331349023e4718c2911c1022638a835b0c7101ae103804b96ba13da01fc03f0096112c04e806b041a06e409882010112350c01f81b9013a112c106813104022fa452580a101322a7a044c09d007e012c225806b0372083409882011496027c523852301d20b0a025c03f079200fc04e804b00d606e422681310956350c525824d042a017c0c981148097012c05380b703ca012e19e806b013a00fc22681b9014e04c41008be914960f144058cc315120e3c004800303ad00fe053803f18ae012a02dc139035e00ca020c055006500fe01f8041066209b201fc0a7009600fc224808f037202240488cc30276029c025803f0892023c04881b90112330c0968099094a119c153814714f500fe02080c7013a0104077808f0122029c0258d59007e022463581b9062e016c09d8cc280b7016c08e820e81df043c1ea808f01220d1404e80a70096043c252846d02b603ba08ec0591741043e053808f0082043c0c4898e821f012c252846d013202240208d59007e14540f0408f814e012c0dc809d1702148c233810f023e04740478449027608046a18124811f029c0258523170207dc0208d59007e047c08e810f08ce06e45518125050e10cc1ea86af0d3a) (ReplayFast.packedGroup 6 0xee458a80c1159a01145878043092a126c040419d807e026a060c1e3162203045364045808a29b20b9c03f010602a2022c045162a02b415b82bd057e0df457a815d86fa0f4c17f4045962201140568a6d0566005a0a8c01f01b205740138b66808b011458783b914d9011655780ad03c60b5c0f382a9162229b40a6803302a22c0c0038b0b02e601142e98497163212240ce41e794da2abc0f3800700362c0c16b82c102a22c2c022849909460bdc58c85d31621079e05684f103c7019c53641e182b20fbc11583df0996104429d8a2683bb0fbc6788a9483af11141f6824508ea14dc27484b283a30f241e9844307ea043a09fc13f030906ee0878a4a8227025c0894145944e14e42468bb7028a31820d0c9ed06a626720c9c43f07de30820bfc2dd00c105e610681d082e3001468e4079878a2f742dc81a5023601e40bc4163847a110a0adccf715e505060978ba2827b046c048413b8482078a09cc109172612e42568a38826f35b46c6412f820e0242020c001008104b622b8b7d086e257a079c41f085a04f465540e79af20c6206dc0c500e502f653e8a7f069e29aa04fc201054500f61a283c9007a0d140ee8083013e0d140cb827903c1027e041803d068a29ec152805f049a078201ec21d007a020c1a28147028204ec076809f089204b404a8b43025e02ec042409f8476363c17f836b15da29fc25083690442027a01ec13101060814097812d02c604ec0a083d90892117c1f4824d03d2036c574803d11ca36bc1208892810700941e88025079a084405e80250436039c1e28083170e084408381210746038c079807d02e2115411e851f096a14140e787cb1786056c09c87f2817b02f401240e7804a02f4071820f004902f61e78344804b00ac19c8024805700941608025079602f4012802b042202d4673826504222c0205ec02507ae08440158155020e0dac53f81bb03421f4c5c38bf10f2e2b1c46240b58842075a03bcc790fd500ae03b81f903e20094134802b016a02ec09b40b587aa241c18a8a8b086100ae03b826903f207c4096802507ae084405a8b51017a00ac5a18aa308620a341c840bd87aa0fa205ac36f027602240dd8a7e80ef00941088077102a02d40264077804a084403b8d4d025a339c09780bd010e0254070801500c20a5c53440bd87ae04ec052c0890db901de0528077016b02d467340b785d20b92012c0b70262079c10880e703fe08440fb8265016e1134007813103ce039c0aa80250232092405e8be90382064c53440bd816a02f468a80f2804b08440958d19000600940bf40b783ce084407381fd016e07fe05f8033003a000c0bfc0a517120c6205bc1e703ee0924073806102fe084413281fd04be05541ec82fb01c60de42998c2d081203940ff8b89016e0c620ffc1ff017907f60a381f703f207c46af81fc83ef079c073821106fa08540fb844d02622a4c3ef4215817e00cc1dc8003042907de0bf81f7035a0f620fbc21102fe35441ec8be5163607f40268a8903ed07f653481fd03d1079e1a2817f8676084422483d3079211fc0bf820516a207a40f381a505fe0fd41b58b17068e0da20f3c3d307d1065e01982bb14c505fe0f382110892003c1e9847f03e204ec0a08205032e241c0bd817f0092141a0f3c21103ce0812110c36905e2146a032c23304ca00860328020843f35fc0bd421b87ce046c5ee80fb166108661fa817682b7056c3774215817a353418c420f879e077a017c02f05bd08364bd8a1902e62b42101c32503f508066a9894283ef013440a8809014907d6324807f0bd907a63fa8b6f0149079e23f82351a9207820f2c09504460c620f0cc9d1879077622481d7885610bc4054071838201c40eb41d98e7e04243df41d782622fa20e9c025025506be01c80350301067e0248122832f331407d820083270a6c6bf418d849201820bfc0d9026d00c601c8d808057012408c803105220254015400f801e06fc0968cc282eb05f407d8154818b00fc062415f890635da0abc28b190103160ba8c0d02ae03141ab83511056057c4484157818a0d5c3c2879502ae28ea0afcb7d0a3a12dc0c940c582ea16dc062817502fe06340af8b7d0a3a12dc42888b703270914621418d985e26320bfc1750aed057e5be8525091a147c28284351a01055e1b183570f8504763e28c79023903160868483035a03141f28d7705b205fc06740c582ea03140ab843b0fd6057c63c8d270e3d055e0ab878e818b0f540ba8da5032603141e38ae516fa147c2628435031a29446938a1b0ee106363e58adb173503165be851f096a03140c68b9283272df428f84f5075a294438d8c910e2906361c980c51a8a0d5c528870682ff05dc18183c7198105d6071810c82bf31e43bb415798f21c3a086c03f013a0b32072c17f1a150276045808981120272053c1310721022601f808903a6029c07287cf0d72227c0da810d08720cc44bb410d970a01fc60240e5814e02245be852909ae147c28e8435021a0d540728cbd1121043635986531a4a19e2072c7a710e2293403f833d0c1103266b58794814f03241ad8129014e039457f8439086a1b7c19886c481cb35ac37640c981120d6c0ba8697086a2bfc053c2890aa60ce434e4089840a0cf4044809d81221aba044c089013a024422980c90672029a064c0c901ca31e43a7835b0c95))) (q (q (ReplayFast.packedGroup 6 0x29e200ac33500e60cdc106833106160c6413a89df049e08aa009c333066e004c0108335004600d400a80390097057c1ec4039842234dc51740158026052c185844f002a00840098023066e006c2c3804b0502053453d403580460cdc0098021002a113c18580350072161c035803f15160c6201cc44f0296006e00d8a2e806b008c19b8027066200d41088d23145d00d619b801300420054227830b0b0e01ac5458ad28047004c08c830b002a008c0cd844f00262d7419b8021066a0cc414a831900fa08dc13b8b5f00aa0c040ce8ba7006a30e2011c013029a052c5174013866e0ccc00980210bca0c2c0118465063204fc01c82671496033a01cc465034a061400b8267145e098406740238072004c0108015089e0c2c0cd805708d20c6414a802300b206940ff824901090166009830b0632005401c819b00420a540118331089e277c036808480af00e400a830b0336004c010833500ae28b402c80618d3e0c6202cc3310149015e2f28143007200542c383b30616253c02b8a9f00b233142278ba480b31794009830b1a8e061202bc44f0142331410440398bca00540098021066a0c2c1ec83e5034e05f40c28017007228bc18c821104ce033c65681ba8073113c185858702020e4410383188053113c05c85868027008419a801307ca0f64098802900260c2c00a846506620cd401c8587075e015c00c8153008201c40754057844e00c46bc80a4805300840098335005100e618580150042004c232833516c200a61f283d8803f133407e83bf0721004e2f28013000a007a009c021002a113c18580570b0e004c01480fd014d00a6014844f002a082402b858719da004c2f2833100420cd4185846f04b6121c01c810100b100e61e383908027005402b858700521794227801308de00e4676820904b6331402cc187165100e602b80150052161c19883350bca11bc07d80391651015e01485e500d2288a014c5e5046602540348029029e17940a88184805302842f2814300420cd400a830b145e060c1ec81a702e9008601083310bca00a419a85d5042201361e6848680530f4400a80210b0e0e2c1f385e50616046c01482930632007e00f80d4805300540108587071217941f3811b02860ae419880a1066e01a419a85d5005200e6079823080530f9c08d817480430f9c2f28425024e0ccc19b8021145e046c0344021878a008406783cd029e0862010c3e717b5005600a85e50042008c0918015004200a419883350149008600a833106160c6404a8204802b0cc4026833713be0cd4026802107ca00e419b8333193e0f9c02b83fb07b206fc0e08015053a023c0754057809a0cdc64f836c80430134214802116a60b22026c429004208440268b53066e13646ab80650a01013601c81bf0382005401081b90bca0cdc026809b16c607ac4a1836d155501360d28039037e038419983e5085217940108211009a0cd40e08015085a113c185827303f607c4124806105322aac05b83d8809b10b41f38039038210a408f8bb08073179401c8331011a2f742f2833100ba02342a1806f066a00340dc830b06660a5418c807d006b00ec01a81a5042200c416781070b8216ec209857280430cc423485e5004232bc0d782710119008623484290bca0cdc02b826b009a13646ab8020809b015c19b805906660384026894303a9013602c84690852015c13581bf001a33ec216844f0bca0c2c06c818119be03ec02f804d06522e840a44057866e11a42f280ed03e6036402b41f3866e03b423485e518662adc02bc0f100da015c116405988d206fc2f2826f066e052c07680d501760164619408d811a31b2034c01700d200ca0f5c1f303d6100211bc08704670cc410240f384ba03ca118c1a7090d087610e87c4845b355c0c0420184020a7a115ca991655089e0a78a7a844710e43ab4221807e032a05bc05d16ae02da10ecb93112505ae5a687ca82272e9c089405982d6035c02c421b9ada134c57d420d807e089a0fbc217007e0cd419f803c83c70f4c49941dd879e24b20cfc613033e0cec5d7419f83c6067c49983cd0bc2185c496861916fa31e429285e704760f940d383c716f20fcc308419f8c2e067c496861916fa0e0c21a83ef0a3e149457f8505091a0f74306419f8bc2185c1c9861916fa149428e848d1692077430780e30c0e2f340ac405b8476067a00dc01b00b50566496820d079e083c4a581f7079a04f40ac41f792962df428f84b503ee02440838c9b0bfe073a0fbc3cd027a086c1e283cd126607dc096421b827a24cc11a8485042205641e283591a0907de28f84b5042a22344378713033207dc1e28886842b04bc5c9420f8f760f3409e8159078a2df4292848d0a3e141449983590926100c1ba889312a2254c5ac873882b324cc446873f12c60f140ac850312bd08364968827041a2094048810719361fe2106c81f06ae0cec41041ff842214020fec24503c107de1f88c2682d7035c0b541e9867e0ce44c741e7820e02220f1c03f0217042c2f840d3957629ac0698a6482bb1d2c1f98748828b0fbc0a2412b95fe1f2a065cc850fc1031e21b8bf28187004c003812a818309045a54081855e320a022c5e5018d010e53680451622030456681e30566030c00b8aaf008603440698afd0196065a022c0c107722b4c1be80c3057a05741a2404394da) (ReplayFast.packedGroup 6 0x1c0364025979a32842974007800e252200bc33b0025001e0168013044a001c015892c800f00940038027005e1e0c00b82d30e09005e0038013002e0f24411402f802601c400b83c90d3a038c49740178026001c236846900de110c0d282b50a260c0c128810714aa063c0bd8155005e005a038c02500ea01c40eb806e80eb0f240094071836e257c0fe873a80d70cec4a84025804a00b201ac3d300250096012806e80570f3c0094025802607740038025004e094c00983c910461ef422081b30aca05140b1873a804b0e4c1ff82530026009411e844307d1009621e8144800f001c00980270d3a0cd41f3846501be038c2da802a800f004c0138465066a00942b08006804b009400983c904260cd460183cf125a00b45b2802708da11a401a82b502121f2c3c9850f0a0a2af201ac013079e24b41e4802712b6221c16987bc805b078c00940258026077401387bf12c62234169873e8027252c01f801300e224b406d80250f7e1f2c22d851f09ea14745a48525091a141419885ab00ee01ac4994025929601c449680db08b614745a48525091a147c28284f5002601d404e803500220cf42d5819f004a00b4499807711ba35ac44440778b020fbc622819302ad00d64a58071125a01d421a8c7908b6147c27a851d0e7a16041c1828719d200d203ac92d178e041c044892d08b6147c27a89630b020a1c1c1803f178e076425a851d00222dfc2d5843919d62232038c94b00720e4c0a08158807300fc2b840138026083c49640139296036c01f86a10f6e004c49983c7125e286c51a40139296116c28f84f50b020a1c1c1803f0f6e1494246851d0726001401c80130b5610e46748a34807300e439c86770e6901be49b83530ba101b646a835311ad01ae012833d033d01961668ba3038d018622d851f096a017e0f38b9280b3073c5c9868300fe181202bc33b182e26e2029c225000501361f88381018d012e21781b10399011e0cc8c230f95011608a87b4807324b4002873e806b1c4c01f888b125a22345288792803710a400d8a48805b022c014c0e3011100961e3812d0a3a2d2401f80250f7e1f2c3de8bf9066216ac1b387b8804b00940148481015a0424044802d0e76286c389402d87ca35dc11d81a70f0e01a416c8a2f019e08445cb4025978e00fc3df8b7d004a147a014c03f020e0f1c012851f0259009627a84b502d62d345c9888880470f3445540218fc21d7463c89e4803f0bfc5764019807e006200ec51f08b500660098024800f0d0c0414005807e01dc01f8a510f89000e05683d3079a0f541e38003000a001c00c823517d6038c51781ad015a057c55c8af501ca29840144019800e02b41e9800307aa007455c830b000a0c641e683d5078e00145178313019a1364009816516c606b40b084ff01ca02240698018803b02b41ea83c700060cc404f8a7a800f0f3469880ad00060f1c5338a2f02e6028c5b780750655001600283cd07aa001c51783c7035a33ec1f2801d045e055200eca2f0186074c07c80f7064629ea003c3c707aa0f340d68beb1a9608d40b881d302aa04cc02f819102da02ba002ca2f078e0f540d68483000a35445a8800701060cc4029400780021a3a002ca2f079a001467d83e503a6002c07c80f70b0e020a002c1ad02aa07c40fc83cd145e0c54218801f14f5000e0a683d5015a005c5bd8067006600140b382bb017e0f4c1e68003020606b400380890032007437e874d0eda07d41448ad4803b15440bc807f0f45006637586491a821a22003c0bf0089000e1ea8147029a0f1c1e68021000a000c003801d003200b41c880350072102c1718017003a0b3c00c8023008b038c57a4039835a00e45f58d5109c60bec5534039808206b40bb808304be080c227805f002e01045c48039008a09f41678d97004501161da8af480730ac40bf832e806b05341ea801716f606b4010800502ce00b40208147006a06340ca4035835a0f541e38021003a001c00b814d0906102c2048bdf059e33045f58235004702240d1402180ce00ca00ac2330023179419b8011002a0cc46198013004601e400885e5002a0ccc01380210896037419b830b03ca0c6425d83310026018468a82671286028c5998a3d01d607b468940238666009c010844b0022179400a80dd008e0c2c18c81e5066e004c56f83c504ce033c68940218022179400a80dd008e0ccc19b830b06320cd460c802100462b7c13780ef019e35dc1ec40238042004c03c801506160ccc010831907720cd4517804a80430cc419a801300410056198809700fa0cd40098015049600e41f3898f018a15ec1148892802b0c5c2f2833300220c2c0f28023012e021c19a8013006a057c0d280d901560054009830b08962a7c0e18d3d0202087a01cc0230022179418581e5012e021c0098045009a069401c404d81562d5a022c3330046057c18b8335002602ac00a403980261794185844b1552070c07b8c6e806b0ccc19b80bf066a004c1068073153229e2011c3370666004c1858331083a02fc01181ab026a033a011c32914450086039898e802b0c7c1ec40118022021c5c74011802a00445c74015866600541858319034a016c14a811b01ae011200ac013002a004c0398335066e08341258a9914ae008419a8331009a313a010c01304960cd419b820d06160c641998295003a)) (q (ReplayFast.packedGroup 6 0x37c01c8465046a06940be80fb030a0124231805100d2014c13983d503160dc40878ba907e9014e05d842704c2033c60c831880a300e42328235034a05f407d8a288073053451782611466033a017c38507da031a016c7710eea1da40268776804b0534517401f807e007c012810700c9007e039801f007e038c3e2401f803e050403980e303dd0096048801e80470d4c00b401f803e01ca010c367002d007e06280171276007c0628b7d002e1474273833106a6303c4b7401f818a261a00bc02300420cd400b8039015a00bc0108025015200b4013800700a2007c178805313b9007e01c8025004200bc013822500a6007a028c5d1004a0dac01c802d005e009c003802105de014402b8365044a014c17f8b3680af00841e789ac80a300b4017800705de174401c8021004e0a2402883c900a6015c27089b080a31744012836b06ca005c01c80ad004202a4577403980420d0c035402d80420cec0108335002e20ac448897912d633e42e8401780420f2400b80250639005e010802307a60f3c01f8017005a27942e687e1115e00e40e880df01c607da01cc1390eb900b60108335004600841e7847f007e174401687d1114226b40da811709fa08f40ff8750805b174401083cf005e001c182802d0676331c459402d8042008c1e7806d002d008e011806f11e600841e98903005a23fc0178007067623ec18285d0805b0f24010402b851e0a4c6574023807e008c01580208047008c1a18020804700b401c85d10212122c0288023115d0146016821b007100b6038801700220094129801700e230e4016802100ea01dc02885d109162282028c03900c617441b2815b005e001c010805107a622ba028c0511a5e13ba03ac0631856018c2e88365097a31c2031c02504a626ac03a8845037a06cc031844680eb00b40128253002e01c461c802100ea01de083821704760cfc0fb8465145e016c0344075804211240128253187200b419f8217003607da038c0250ba21d64037875102b61c5a037c335004101ae30d802106ae0cec3134039804a00b44c3402f867e0082016c3cf0041009619d802080470f4c010c5d100420ffc0178023005e00b422d851f096a009401c8b93020e02446b588fc807300bc01f8021079a1f72017c03f005e00b422d851f09ea00e403587c3192201ba035c02f005a116c28f84f50b020a1c1c1851d086a33a201cc02f005a116c28f84f5112232440038339112500be01783cd004100be4f1802d00420f1c22d851f09ea00e44bf89e90afe00ba01cc039005a35ac4494039804a2402010c02d004204f42e58039115a00e4455802d0ba210d422d8525091a147c2828d010b6500e601685d1086a009422d8525091a147c2828d6b11fa240468088e2804300b4012802100e200e403587250eb617441f780c10e2d01ae016802518f223f403589e2807301d42e88021005a116c28f84b500e22e4c4568c23005a116c28f84b500e22e4c0e280210e2e066401c4075825e00b2038c021005a009401f87ab0f961be4035c19918461742010c021007e1f82010c02d038a0084097802d08b6147c25a806a80df001c19c87c480d72e4c4574039804a1eac5c98872804b00e4012801700d601b607189d680d700e460a8025802e038c01f87c5112600e4016845b0a3e13d428e85d1086a276c01280f48033037c00c4039805a174401f80390122041c4498c9b0f8900e60718016806b0a24017402d8ba200d40f48039095201ac01681a080d7005c00889b3074227ca016c1e9130600b44f3800705120f1c4fb82f1178a27ca01cc007130600b44f384f30a1a15fc0d083c713ee2fd44f94035806a00bc4c74035930600b44f38289007e1f8c3af81090a8e22c2016c9f3005a0f344fb402d805a0f140d080171306263c00883390ba226cc003809318923092016c0170ebe0f344fb88b10ba227cc01f87e3036a0784120890501c6263a00bc017005a00d419e85e2806b0d6c0168017067a186a017c339000d00b601681df005e049403f801706e627840f38a96805f00bc01686d1007e195c1e2809d0d9100be016802f0d761b44365801706e6278422c852509ba00d42ba86c8806b0f3436780930d9900be1988016805b0cec00b402587062ffa011c023115d005e6c38d54800f005c0034013807e020a003c013079224bc037802d004a004c0038713005e0cec609402f8e6e04ec0718720800f0fc41ff83a7000e004c017869d047611bc1fa84c114b6085c00981d115c500be009847f08fa28d409d8d92804b00e401a8933004a056408483aa80570cec3e24025805624b401f8c550ae1001e00b803f0f6e001c036846d00261194017892d07c624cc23485d500d601c439e802502b101c6035846d08ca00bc496801307c624cc0cc815909b60cec350406b88da004c232802f125a0f8c49984690baa1cfc4b1819900d61344446406b82b200be00981e3005e01ac39f80070436237a035c00700d62354035802f0e6a042449880ff10fd01ae00981e300e20d5c0178013079201d403583f1026d01ae035801280eb35bc009407186ae001c009833b11b100be00b86a1002e313400b802f00e224ac236801308ca11ec49983350b562f0429d84d7197a28d2038c02f0726005c1ab85af08da004c232847b1266071419a8343004a208410b803c805f) (q (ReplayFast.packedGroup 6 0x5c002803d14b2004c008400580aa003a000c01d001a02a4002800b003a00240068aeb00020a92009c36106ce302a000c001193d000e23080028023271c1b189b6801f0004078400d8686000a005c33b000500261eb80028003005c001833b00020622003c3cf000500060018235067e0d0c0708001003200cc03d852c8003000c000801d067e11841e4845d000e009c53d8d7105450006001845d08c2001c1e4833f06860074009800f0002002400682a114f5001e0018007067e0d0c213831901c2006a003c003046a0cfc1a180071456118407081db145d001e00183c9003a02042328235062e12ec19f834301c2004c0ed80a914d100161e480038006001c00b400380060014011800a800b005c002801d06a600441208014800b008c0024015887e33dc01084768007000c00a401d866a0cc400a401b99ba28ba003c353000d000e071833b0005006616081968007000c0ef40158006263a008c00312e9002e00188ee800f000c4d44005913a000e002802900060224003810708b6147c25a803f06620cf41e2800b002a08540088059039e072403f84170cf603a4345401588b614745a48003003a00fc00a80ca800f014c001c003000b0f340144003802e000c00285c3027a0d4c00e85a10b7e00642b14005802e00a40178091024204445a18107027a001c00f845b0a3e12d401f8353004a0cf4015801b089a00b410a800511322e3444f402d803a00fc06587a70dea011c3e7401b803610c2015c091020e04f400f845b0a3e12d400e803f0056012c19880cb0f9600b43d3401b820e007c00e814b003500be048813d007e06a4058402d88b6149424684dd078a00b404980b2805b116c28f84b5007e0012003c01d08b614745a4851f098a0f44001803f0672302400389090f8a00d45fe4007803a001a014c017003a116c28e8b490a3e1314001803f06a6239c44a87c7006a265a00ec01d0052000c4c34029803a009622d851f096a00fc0488107043900760718331067a0ce400f8211007e022400e80250105007601f805d0082080453d401982d2116a00ac0150cb60d6c32f86511932193a00ac7c90f9e1e5464c87a68023116c28f84b517260262005c53f1726042a003c00306ae2ff46048d6b11cd000e01180030726001c062845b0a3e13d425a810d041600e40058011020e0e745a68b8302d60a1c2de844d00960072008c1a5007200c400c400b80160434003845b0a3e13d4001830d061e0694008803100b62d0a008c1071afe2d342de400b800e031408680030726002c0174007821a036c008845b0a3e13d425a8015085e06c40dc8029000e1604143831900fa2eac3d38d030f9d00a63ca8899039630042c04015805a004422d801506e6147c28280d1000e0fbc5de81051901005628e8b490a3e141400180150022013c01488ea805b269422d851f09ea2d3408385090f9e116c28f84f50b020a1c1c1889f08b6147c28e8003002a33a421c8976803b039c2184011803a000c016801100860f1c02288f111c223a45be851d169223ac00b836708e5011601c815e8087000c016801d072616fc47680c5005f00e400c402d807e04a403082cc803b00b400e889e805b007401689a7078e286c4cf402d803a00fc3e7401d96fa14745a4851f09ea000c00a801d00520e0c2c08b4d050e041c0448113112610d467487c4805325cc4c58af3113100765be852909ae007465e8898803b2df428e8b490a3e131425a84f5000616045a68287020e0224089801d07ee0f1c00b842706322e3403e889717561f2200ec89b006a032a003c89911d635ac4d24005912e2e4c3e44003800e000c01f8005023a00fc22d851f096a038c3e5805f0e35001601f800308b6147c6b687ca8007001c062845b0a3e13d45a6810719ca007410880030052001404480df02dd00a6003845b0a3e13d45a681070051007600e845b0a3e13d428e803f005a032c3bd8435005e0e0c2c0828719d21c72017c01d0eea00b600e802d00861dda016c01d08b61494246802d0092100c022851f096a13d428e83830b020fbc143871f175601f46748ad3044500b600e8393074e00bc0164049808a001c0628211003a116c28f84b509ea01345d5807d00861dcc3bb81310b020a1c18c8049067a0cc421380b48087001c062801d04220e4c02880430059014622d851f0a0a013e1f78bbd19020d2400b404d800e007422d851f0a0a13d4129871f0e362d346b2804f184501263b382f30e9d011600380c5042200fc00e86ff009a1bec021c1310085007622d851f1ada0074022803f0f960fbc2c1404588b6147c6b68220803b116c28f8d6d0442001c01f845b0a4a1234202851f1ada141427a82530f9605ac55e891e800f001c002801d18f2011201accf30092294a003c0510e4e0144391801d00a2116c29284cf0e5e00d419c8ca3000d01462b58d6b0abd00761e3801d00a2005a00ec01d000a35b402b405180a20d4c031874f0e2a0574060406380ae31e438883c714361caa02bc03f078e019402b87a700c61ec2032c7cf0fe6018e01a858e80af032419c8435000e0a240954045807e116c292848d0196015c37f83390089015e22d80cb0a4a12342678339000e015c6b587a7006a328a02bc6f10f220e5c3ca4053807e116c28f84b503ce0872028c3510e8901261a580168073) (ReplayFast.packedGroup 1 0xc005801d001a002400380050726000401f836b007a005c01b803b008202f2003c427145e019c00c4005800e0024000803f06d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18732 : (runProg 6 (evenMask 217) (s18732,get4 s18732 0) p18732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h46 h64 h79 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s18732 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5425 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1389,Z5844,Z1389,Z1389⟩,Z2888,(R (R Z4815 u93 93) u102 102)⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R Z5523 u93 93),(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨(R u65 Z1701 65),(R (R Z6847 u4 4) u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z3304 126),(R Z4973 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5628 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2078 u102 102),Z7332,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3787,(R Z5208 u93 93)⟩,⟨⟨Z1126,(R (R Z5729 u102 102) u109 109),Z1126,Z1126⟩,(R u57 Z2509 57),Z4308,Z5314⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5447,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1435 84),(R Z5872 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2956 121),(R Z4856 u102 102)⟩,⟨⟨Z535,(R (R Z5551 u93 93) u109 109),Z535,Z535⟩,⟨(R Z1814 u67 67),(R Z6909 u11 11),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z3491,Z4995⟩,⟨⟨(R u84 Z906 84),(R Z5647 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z2214 u11 11) u35 35) u44 44),(R Z7651 u28 28),(R (R (R Z2214 u11 11) u35 35) u44 44),(R (R (R Z2214 u11 11) u35 35) u44 44)⟩,Z3860,Z5235⟩,⟨⟨(R u84 Z1209 84),(R (R Z5747 u102 102) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2596,(R Z4428 u102 102),(R Z5337 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z5479,(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨Z1557,(R (R Z6208 u11 11) u35 35),Z1557,Z1557⟩,(R u57 Z3031 57),(R Z4929 u109 109)⟩,⟨⟨(R u108 Z587 108),(R (R Z5573 u93 93) u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7000 u28 28),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z3579,(R Z5025 u117 117)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5679 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u108 (R u106 Z2283 106) 108),(R Z3996 u93 93),(R Z5259 u102 102)⟩,⟨⟨(R u121 Z1277 121),(R Z5803 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2659,(R Z4548 u102 102),(R Z5364 u102 102)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z5499 u117 117),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u80 Z1638 80),(R Z6725 u4 4),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 (R u108 Z3117 108) 116),(R Z4952 u93 93)⟩,⟨⟨(R u80 Z798 80),(R Z5599 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u71 Z2018 71),(R Z7227 u11 11),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3661,Z5042⟩,⟨⟨(R (R (R Z1049 u5 5) u17 17) u23 23),(R Z5702 u117 117),(R (R (R Z1049 u5 5) u17 17) u23 23),(R (R (R Z1049 u5 5) u17 17) u23 23)⟩,Z2402,Z4208,Z5292⟩,⟨⟨(R Z1340 u122 122),(R (R Z5822 u109 109) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R Z2744 u54 54) u61 61),Z4739,(R Z5394 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5429 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1393,(R Z5851 u127 127),Z1393,Z1393⟩,(R u116 Z2905 116),(R Z4827 u102 102)⟩,⟨⟨(R u106 Z476 106),(R (R Z5528 u93 93) u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1724,(R Z6857 u4 4),Z1724,Z1724⟩,Z3326,(R Z4977 u93 93)⟩,⟨⟨Z882,Z5632,Z882,Z882⟩,⟨(R u57 Z2095 57),(R Z7572 u19 19),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3806,Z5215⟩,⟨⟨(R u71 Z1167 71),(R Z5733 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2541 121),(R u3 Z4341 3),Z5320⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5455 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1461,(R (R Z5980 u4 4) u19 19),Z1461,Z1461⟩,(R u121 Z2960 121),(R Z4880 u109 109)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5559 u93 93) u109 109),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1818,Z6920,Z1818,Z1818⟩,Z3524,(R Z5003 u102 102)⟩,⟨⟨Z910,(R (R Z5655 u102 102) u109 109),Z910,Z910⟩,⟨(R u108 Z2224 108),(R Z7691 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3864,Z5241⟩,⟨⟨Z1223,(R (R Z5752 u102 102) u127 127),Z1223,Z1223⟩,(R (R Z2634 u35 35) u52 52),(R Z4472 u102 102),Z5343⟩⟩,⟨⟨⟨Z290,(R Z5486 u109 109),Z290,Z290⟩,⟨Z1584,(R Z6364 u28 28),Z1584,Z1584⟩,(R u121 Z3048 121),Z4935⟩,⟨⟨(R (R (R Z620 u5 5) u9 9) u15 15),(R Z5578 u93 93),(R (R (R Z620 u5 5) u9 9) u15 15),(R (R (R Z620 u5 5) u9 9) u15 15)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z7083,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3594,(R Z5030 u109 109)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5683 u109 109) u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u46 Z2297 46),Z4064,(R Z5263 u102 102)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5807 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4636 u109 109) u117 117),(R Z5368 u102 102)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z5505 u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u80 Z1642 80),(R (R (R Z6757 u4 4) u11 11) u35 35),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u126 Z3201 126),(R Z4958 u109 109)⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z5603 u102 102),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u71 Z2023 71),(R (R Z7248 u11 11) u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3742,(R Z5051 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5707 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R Z2425 u15 15) u39 39),Z4248,(R Z5299 u117 117)⟩,⟨⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R Z5828 u109 109) u117 117),(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,(R (R Z2821 u102 102) u117 117),(R Z4776 u109 109),Z5398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1425 84),(R Z5861 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2939 57),Z4844⟩,⟨⟨(R u106 Z482 106),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u106 Z1753 106),(R Z6888 u19 19),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z3339,Z4984⟩,⟨⟨(R u84 Z894 84),Z5636,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z2123 121),(R (R (R Z7590 u19 19) u28 28) u35 35),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3828,(R Z5222 u93 93)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5737 u102 102) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2556 u117 117),(R (R u3 Z4353 3) u117 117),(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5459 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u126 Z1539 126),(R Z5996 u4 4),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R u121 Z2964 121) u122 122),(R Z4894 u117 117)⟩,⟨⟨(R (R (R (R Z569 u11 11) u16 16) u28 28) u44 44),(R (R Z5564 u93 93) u109 109),(R (R (R (R Z569 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z569 u11 11) u16 16) u28 28) u44 44)⟩,⟨Z1851,(R Z6965 u19 19),Z1851,Z1851⟩,Z3551,(R Z5007 u102 102)⟩,⟨⟨(R u84 Z952 84),(R (R Z5659 u102 102) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7742 u28 28),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3880,Z5245⟩,⟨⟨Z1235,(R Z5793 u109 109),Z1235,Z1235⟩,(R u116 Z2642 116),(R Z4500 u117 117),Z5347⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z5490 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z6440 u19 19),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R Z3069 u127 127),Z4939⟩,⟨⟨Z652,(R (R Z5585 u93 93) u127 127),Z652,Z652⟩,⟨(R u46 Z1926 46),Z7107,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3614,(R Z5034 u109 109)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5688,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u62 (R u46 Z2351 46) 62),(R Z4092 u109 109),(R Z5277 u109 109)⟩,⟨⟨Z1317,Z5814,Z1317,Z1317⟩,(R u116 (R u84 Z2708 84) 116),(R (R (R u3 Z4645 3) u109 109) u127 127),(R Z5382 u109 109)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5510 u93 93) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1652 80),(R Z6818 u4 4),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z3231,(R Z4962 u117 117)⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R Z5607 u102 102) u127 127),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z2042,(R (R Z7256 u11 11) u28 28),Z2042,Z2042⟩,Z3763,(R Z5194 u93 93)⟩,⟨⟨Z1082,(R Z5720 u102 102),Z1082,Z1082⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),(R u3 Z4265 3),(R Z5303 u117 117)⟩,⟨⟨Z1378,(R (R Z5832 u109 109) u117 117),Z1378,Z1378⟩,Z2830,(R Z4791 u109 109),Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5440,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1431 84),(R Z5868 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2947 57),(R Z4848 u127 127)⟩,⟨⟨(R u106 Z486 106),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1802,(R Z6903 u11 11),Z1802,Z1802⟩,Z3380,Z4988⟩,⟨⟨(R u84 Z902 84),Z5640,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7596 u19 19) u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3835,(R Z5228 u93 93)⟩,⟨⟨Z1197,(R (R Z5743 u102 102) u117 117),Z1197,Z1197⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4392 u93 93) u109 109),(R (R Z5332 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5463 u102 102) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1545 126),(R Z6020 u4 4),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z3021 57),(R Z4923 u93 93)⟩,⟨⟨(R u108 Z576 108),(R Z5569 u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6993 u28 28),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z3568,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R u84 Z999 84),(R Z5672 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z7762 u28 28),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3884,Z5251⟩,⟨⟨(R u121 Z1265 121),Z5797,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u116 Z2646 116),(R Z4528 u102 102),(R Z5355 u109 109)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5494,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6560 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4945⟩,⟨⟨(R u80 Z689 80),Z5591,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u71 Z2007 71),(R Z7203 u11 11),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3620,(R Z5038 u117 117)⟩,⟨⟨Z1032,(R Z5692 u127 127),Z1032,Z1032⟩,(R u62 (R u46 Z2364 46) 62),(R Z4120 u127 127),(R Z5285 u109 109)⟩,⟨⟨(R Z1336 u122 122),(R Z5818 u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u116 Z2713 116),Z4688,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5516 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R (R Z6839 u4 4) u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u65 Z847 65),Z5623,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2054 u8 8) u39 39),Z7308,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3780,(R Z5200 u109 109)⟩,⟨⟨Z1121,(R (R Z5725 u102 102) u109 109),Z1121,Z1121⟩,(R u108 (R u80 Z2487 80) 108),Z4288,Z5310⟩,⟨⟨Z1385,(R (R Z5836 u109 109) u127 127),Z1385,Z1385⟩,(R Z2874 u117 117),Z4808,(R Z5419 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5426 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1390,Z5845,Z1390,Z1390⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4820 u93 93)⟩,⟨⟨Z469,(R (R Z5524 u93 93) u109 109),Z469,Z469⟩,⟨(R u65 Z1704 65),(R (R Z6849 u4 4) u35 35),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z3305 126),(R Z4974 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5629 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2080 u102 102),(R (R Z7491 u19 19) u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3789,Z5209⟩,⟨⟨Z1127,(R (R Z5730 u102 102) u109 109),Z1127,Z1127⟩,(R u57 Z2512 57),(R (R u3 Z4309 3) u127 127),Z5315⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5449,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1437 84),(R (R Z5964 u4 4) u11 11),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2957 121),(R Z4857 u102 102)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5553 u93 93),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1815 u67 67),(R Z6911 u11 11),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z3519,Z4997⟩,⟨⟨Z907,(R Z5648 u117 117),Z907,Z907⟩,⟨(R u108 Z2217 108),Z7654,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3861,(R Z5236 u102 102)⟩,⟨⟨(R u84 Z1213 84),(R (R Z5748 u102 102) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u116 Z2602 116),(R (R u3 Z4453 3) u117 117),(R Z5338 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z5480 u127 127),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,⟨Z1560,(R Z6232 u11 11),Z1560,Z1560⟩,(R u57 Z3032 57),Z4931⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z5574 u93 93),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1871,(R Z7037 u11 11),Z1871,Z1871⟩,Z3589,Z5026⟩,⟨⟨(R u84 Z1004 84),(R Z5680 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 (R u106 Z2284 106) 108),(R Z4020 u109 109),(R (R Z5260 u102 102) u109 109)⟩,⟨⟨(R Z1282 u93 93),Z5804,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2665,(R Z4624 u109 109),(R (R Z5365 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5500,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1639,(R Z6726 u4 4),Z1639,Z1639⟩,(R u126 Z3195 126),Z4954⟩,⟨⟨(R u80 Z800 80),(R (R Z5600 u102 102) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u71 Z2019 71),(R (R Z7228 u11 11) u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3665,(R Z5043 u117 117)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5704 u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2404,(R Z4212 u102 102),Z5295⟩,⟨⟨Z1341,(R (R Z5824 u109 109) u117 117),Z1341,Z1341⟩,(R u126 Z2809 126),(R Z4743 u109 109),(R Z5395 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5431,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1421,(R Z5852 u127 127),Z1421,Z1421⟩,(R u116 Z2910 116),Z4832⟩,⟨⟨Z478,(R Z5530 u93 93),Z478,Z478⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),(R Z6858 u4 4),(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z1734 u2 2) u33 33) u42 42)⟩,Z3333,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R (R (R Z887 u2 2) u17 17) u20 20),Z5633,(R (R (R Z887 u2 2) u17 17) u20 20),(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7578 u19 19) u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3823,(R Z5218 u117 117)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5734 u102 102) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2542 121),Z4344,Z5321⟩⟩,⟨⟨⟨Z87,(R (R Z5456 u102 102) u109 109),Z87,Z87⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5984 u4 4),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2961 121),Z4886⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5560 u93 93) u109 109),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z6921,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,Z3528,(R (R Z5004 u102 102) u109 109)⟩,⟨⟨Z915,(R Z5656 u102 102),Z915,Z915⟩,⟨(R u108 Z2225 108),(R (R Z7734 u28 28) u35 35),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3866,Z5242⟩,⟨⟨(R u84 Z1225 84),(R Z5789 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2635 u19 19) u52 52),(R u3 Z4477 3),(R Z5344 u109 109)⟩⟩,⟨⟨⟨Z294,(R (R Z5487 u109 109) u127 127),Z294,Z294⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6404 u19 19),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u121 Z3058 121),(R Z4936 u127 127)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5580 u93 93) u127 127),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z7084,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3596,(R Z5031 u109 109)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5684 u109 109),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u46 Z2299 46),(R Z4068 u93 93),(R (R Z5264 u102 102) u117 117)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5810 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u116 (R u84 Z2702 84) 116),(R (R u3 Z4637 3) u109 109),(R (R Z5369 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5507 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u80 Z1646 80),(R (R Z6769 u4 4) u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u126 Z3203 126),Z4959⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z5604 u102 102) u117 117),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z2024,(R (R (R Z7250 u11 11) u28 28) u35 35),Z2024,Z2024⟩,Z3750,(R Z5052 u117 117)⟩,⟨⟨Z1076,(R (R Z5717 u102 102) u109 109),Z1076,Z1076⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R u3 Z4249 3) u127 127),Z5300⟩,⟨⟨Z1370,(R Z5829 u109 109),Z1370,Z1370⟩,Z2825,Z4777,(R Z5402 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5437,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1427,(R Z5862 u127 127),Z1427,Z1427⟩,(R u57 Z2941 57),(R Z4845 u117 117)⟩,⟨⟨Z483,(R (R Z5535 u93 93) u102 102),Z483,Z483⟩,⟨(R u106 Z1758 106),(R Z6891 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3341,Z4985⟩,⟨⟨Z895,(R Z5637 u127 127),Z895,Z895⟩,⟨(R u121 Z2125 121),(R (R Z7591 u19 19) u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3829,(R Z5223 u93 93)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5739 u102 102) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2560,(R Z4356 u117 117),(R Z5328 u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5460 u102 102) u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u126 Z1541 126),(R (R Z6004 u4 4) u35 35),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z3018,(R Z4898 u117 117)⟩,⟨⟨(R (R (R (R (R Z571 u4 4) u11 11) u16 16) u28 28) u44 44),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R (R (R Z571 u4 4) u11 11) u16 16) u28 28) u44 44),(R (R (R (R (R Z571 u4 4) u11 11) u16 16) u28 28) u44 44)⟩,⟨(R u108 Z1853 108),(R Z6972 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3563,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨(R Z969 u67 67),(R Z5660 u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z7743 u28 28),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3881,(R Z5246 u127 127)⟩,⟨⟨(R u57 Z1239 57),(R Z5794 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 Z2643 116),(R (R (R u3 Z4521 3) u102 102) u109 109),Z5349⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5491,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1606,(R Z6448 u19 19),Z1606,Z1606⟩,Z3071,(R Z4941 u102 102)⟩,⟨⟨Z657,(R (R Z5586 u93 93) u127 127),Z657,Z657⟩,⟨Z1928,Z7119,Z1928,Z1928⟩,Z3615,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5689 u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u62 (R u46 Z2356 46) 62),(R u3 Z4093 3),Z5279⟩,⟨⟨Z1322,(R Z5815 u127 127),Z1322,Z1322⟩,(R u116 (R u84 Z2710 84) 116),(R Z4660 u117 117),Z5383⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5513 u93 93) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1654,(R Z6824 u4 4),Z1654,Z1654⟩,(R (R Z3232 u61 61) u64 64),Z4963⟩,⟨⟨(R u65 Z840 65),(R Z5617 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2044,(R Z7266 u11 11),Z2044,Z2044⟩,Z3775,Z5195⟩,⟨⟨Z1088,(R (R Z5721 u102 102) u117 117),Z1088,Z1088⟩,Z2454,(R Z4272 u102 102),(R Z5306 u127 127)⟩,⟨⟨Z1379,(R (R Z5833 u109 109) u117 117),Z1379,Z1379⟩,Z2836,(R Z4799 u93 93),(R Z5411 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5441,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1432,(R Z5869 u117 117),Z1432,Z1432⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4851 u102 102) u109 109)⟩,⟨⟨Z487,(R (R Z5539 u93 93) u102 102),Z487,Z487⟩,⟨Z1803,(R Z6905 u11 11),Z1803,Z1803⟩,Z3415,(R Z4990 u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z5642 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z7599 u19 19),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3854,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5744 u102 102),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R (R Z2585 u54 54) u58 58),(R Z4396 u93 93),(R Z5333 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5475,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1546 126),(R Z6028 u4 4),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z3022 57),Z4925⟩,⟨⟨(R u80 Z577 80),(R Z5570 u93 93),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u108 Z1859 108),(R (R Z6994 u28 28) u35 35),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3570,(R Z5021 u109 109)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5673,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u108 (R u106 Z2280 106) 108),Z3886,Z5253⟩,⟨⟨(R u121 Z1270 121),Z5799,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u116 Z2647 116),(R Z4532 u102 102),Z5356⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5495 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1633,(R Z6568 u28 28),Z1633,Z1633⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4947⟩,⟨⟨(R u80 Z692 80),Z5593,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u71 Z2010 71),(R Z7204 u11 11),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3635,Z5039⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z5698 u117 117),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,(R u62 (R u46 Z2368 46) 62),Z4192,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R Z1337 u122 122),(R (R Z5819 u109 109) u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2735,(R Z4716 u117 117),(R Z5390 u109 109)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5517 u93 93) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z6841 u4 4) u28 28) u35 35),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3301 126),(R Z4970 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5625 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,Z7309,Z2064,Z2064⟩,Z3782,Z5203⟩,⟨⟨Z1123,(R (R Z5726 u102 102) u109 109),Z1123,Z1123⟩,(R u80 Z2489 80),(R u3 Z4289 3),(R Z5311 u127 127)⟩,⟨⟨Z1386,(R (R Z5837 u109 109) u127 127),Z1386,Z1386⟩,(R (R Z2875 u117 117) u127 127),(R Z4809 u117 117),(R (R Z5420 u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5427 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1391,(R Z5846 u127 127),Z1391,Z1391⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4821 u93 93)⟩,⟨⟨Z472,(R Z5525 u93 93),Z472,Z472⟩,⟨Z1706,(R Z6853 u4 4),Z1706,Z1706⟩,(R u126 Z3306 126),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z859,(R Z5630 u109 109),Z859,Z859⟩,⟨(R Z2082 u102 102),(R Z7502 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3803,Z5210⟩,⟨⟨Z1128,(R (R (R Z5731 u102 102) u109 109) u127 127),Z1128,Z1128⟩,(R u57 Z2518 57),(R Z4316 u93 93),(R Z5316 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1438 84),(R Z5968 u4 4),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2958 121),(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5555 u93 93) u117 117),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1816 u67 67),(R Z6912 u11 11),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z3521,(R Z4998 u117 117)⟩,⟨⟨Z908,(R (R Z5649 u117 117) u127 127),Z908,Z908⟩,⟨(R u108 Z2219 108),Z7659,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3862,(R Z5239 u109 109)⟩,⟨⟨(R u84 Z1219 84),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2611 u122 122),(R Z4456 u117 117),(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R Z5481 u109 109),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,⟨Z1566,(R Z6244 u19 19),Z1566,Z1566⟩,(R u57 Z3033 57),Z4932⟩,⟨⟨Z599,(R (R Z5576 u93 93) u127 127),Z599,Z599⟩,⟨Z1879,(R Z7041 u11 11),Z1879,Z1879⟩,Z3591,(R Z5028 u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5681 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u108 Z2293 108),Z4056,(R Z5261 u102 102)⟩,⟨⟨Z1288,Z5805,Z1288,Z1288⟩,(R u116 (R u84 Z2696 84) 116),(R Z4628 u109 109),(R Z5366 u102 102)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5502 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u80 Z1640 80),(R (R Z6738 u4 4) u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u126 Z3197 126),(R Z4955 u102 102)⟩,⟨⟨(R u80 Z803 80),(R Z5601 u102 102),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u71 Z2021 71),(R Z7232 u11 11),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3696,(R Z5046 u127 127)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5705,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2407,(R Z4224 u109 109),Z5296⟩,⟨⟨(R (R Z1363 u19 19) u28 28),(R Z5825 u109 109),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,(R u126 Z2813 126),Z4744,(R (R Z5396 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5432 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1422 84),(R Z5857 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 Z2917 116),(R Z4838 u102 102)⟩,⟨⟨(R u106 Z479 106),(R (R Z5531 u93 93) u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u106 Z1740 106),(R Z6869 u4 4),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z3335,(R Z4980 u102 102)⟩,⟨⟨(R u84 Z891 84),(R Z5634 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7582 u19 19),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3826,Z5219⟩,⟨⟨(R u71 Z1171 71),(R Z5735 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2547 121),(R u3 Z4345 3),Z5324⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5457 u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5988 u4 4),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2962 121),(R Z4890 u117 117)⟩,⟨⟨Z546,(R (R (R Z5562 u93 93) u109 109) u117 117),Z546,Z546⟩,⟨(R u108 Z1846 108),(R Z6922 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3546,(R Z5005 u102 102)⟩,⟨⟨(R u84 Z945 84),(R Z5657 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2233,(R Z7736 u28 28),Z2233,Z2233⟩,Z3868,(R Z5243 u117 117)⟩,⟨⟨(R u84 Z1226 84),(R Z5790 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2637 u19 19) u35 35) u52 52),(R Z4484 u109 109),Z5345⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5488,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z6424 u19 19) u35 35),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u121 Z3059 121),Z4937⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5581 u93 93) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z7097 u19 19) u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3610,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5685 u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u46 Z2304 46),Z4076,(R Z5266 u102 102)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5811 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4640 u109 109),(R Z5370 u102 102)⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5508 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u80 Z1649 80),(R (R (R Z6808 u4 4) u19 19) u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u126 Z3208 126),Z4960⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z5605 u102 102),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z2030,(R (R Z7252 u11 11) u28 28),Z2030,Z2030⟩,Z3756,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z1077,(R Z5718 u102 102),Z1077,Z1077⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z4256,Z5301⟩,⟨⟨Z1372,(R Z5830 u109 109),Z1372,Z1372⟩,Z2826,Z4782,Z5403⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5438,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1428 84),(R Z5864 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z2945 57),Z4846⟩,⟨⟨(R u106 Z484 106),(R (R Z5536 u93 93) u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1761 u102 102),Z6892,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3375,Z4986⟩,⟨⟨Z899,Z5638,Z899,Z899⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z7592 u19 19) u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3830,(R (R Z5224 u93 93) u102 102)⟩,⟨⟨Z1177,(R Z5740 u102 102),Z1177,Z1177⟩,Z2570,Z4364,(R (R Z5329 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5461 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1542 126),(R Z6008 u4 4),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z3019 57),(R Z4902 u127 127)⟩,⟨⟨(R u80 Z573 80),(R Z5566 u93 93),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u116 Z1854 116),Z6976,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3564,(R Z5009 u102 102)⟩,⟨⟨(R u84 Z997 84),(R Z5661 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7754 u28 28),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3882,(R Z5247 u102 102)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5795 u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u116 Z2644 116),(R (R Z4524 u102 102) u109 109),(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5492,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6456 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4943⟩,⟨⟨(R u46 Z661 46),(R Z5587 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1931,(R Z7129 u28 28),Z1931,Z1931⟩,Z3616,Z5036⟩,⟨⟨(R u84 Z1017 84),Z5690,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u62 (R u46 Z2358 46) 62),(R Z4108 u117 117),(R Z5281 u117 117)⟩,⟨⟨Z1326,(R Z5816 u127 127),Z1326,Z1326⟩,(R u116 (R u84 Z2711 84) 116),Z4668,Z5384⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5514 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),(R Z6833 u4 4),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3233 u61 61) u64 64),(R Z4965 u127 127)⟩,⟨⟨(R u65 Z843 65),Z5619,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2047,(R Z7267 u11 11),Z2047,Z2047⟩,Z3776,(R Z5197 u102 102)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5723 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u46 Z2456 46),(R Z4284 u109 109),(R Z5307 u117 117)⟩,⟨⟨Z1381,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1381,Z1381⟩,(R (R Z2872 u117 117) u127 127),Z4801,(R Z5413 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5442 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1433,(R (R Z5870 u117 117) u127 127),Z1433,Z1433⟩,(R u121 Z2954 121),(R Z4852 u102 102)⟩,⟨⟨Z522,(R (R Z5540 u93 93) u102 102),Z522,Z522⟩,⟨Z1805,(R Z6906 u11 11),Z1805,Z1805⟩,Z3437,(R Z4991 u102 102)⟩,⟨⟨(R u84 Z904 84),(R Z5643 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z2212 u11 11) u44 44),(R Z7633 u28 28),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,Z3858,(R Z5232 u93 93)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5745 u102 102),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4408 u93 93) u117 117),(R Z5334 u93 93)⟩⟩,⟨⟨⟨Z247,Z5476,Z247,Z247⟩,⟨Z1553,(R (R Z6184 u11 11) u19 19),Z1553,Z1553⟩,(R u57 Z3029 57),(R Z4926 u102 102)⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R (R Z5571 u93 93) u127 127),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R u108 Z1862 108),(R Z6995 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3572,Z5022⟩,⟨⟨(R u84 Z1001 84),Z5675,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 (R u106 Z2281 106) 108),Z3984,(R Z5254 u117 117)⟩,⟨⟨(R u121 Z1271 121),Z5800,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u116 Z2649 116),(R (R Z4540 u102 102) u117 117),Z5358⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5496,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1634,Z6600,Z1634,Z1634⟩,(R u116 (R u108 Z3105 108) 116),Z4949⟩,⟨⟨(R Z703 u110 110),(R Z5594 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u71 Z2012 71),(R (R Z7205 u11 11) u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3656,Z5040⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z5699,(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,(R u46 (R Z2370 u42 42) 46),Z4196,(R Z5289 u109 109)⟩,⟨⟨(R Z1338 u122 122),(R Z5820 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2740 u54 54) u61 61),Z4724,(R Z5391 u109 109)⟩⟩,⟨⟨⟨Z440,(R Z5519 u93 93),Z440,Z440⟩,⟨(R u65 Z1698 65),(R (R Z6842 u4 4) u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3302 126),(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5626 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2076,(R (R Z7322 u19 19) u28 28),Z2076,Z2076⟩,Z3783,Z5206⟩,⟨⟨Z1124,(R (R Z5727 u102 102) u109 109),Z1124,Z1124⟩,(R u108 (R u80 Z2498 80) 108),Z4292,(R Z5312 u127 127)⟩,⟨⟨Z1387,Z5840,Z1387,Z1387⟩,(R (R Z2877 u117 117) u127 127),Z4810,(R (R Z5423 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5428 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1392,(R Z5847 u117 117),Z1392,Z1392⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4826⟩,⟨⟨(R u106 Z473 106),(R Z5527 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1712,(R Z6855 u4 4),Z1712,Z1712⟩,(R Z3315 u127 127),(R Z4976 u93 93)⟩,⟨⟨Z864,(R (R Z5631 u109 109) u127 127),Z864,Z864⟩,⟨Z2083,(R Z7530 u28 28),Z2083,Z2083⟩,Z3805,(R Z5211 u102 102)⟩,⟨⟨(R u71 Z1163 71),(R Z5732 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2535 121),(R Z4340 u109 109),Z5318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5453 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1443,(R Z5976 u4 4),Z1443,Z1443⟩,(R u121 Z2959 121),(R Z4876 u109 109)⟩,⟨⟨(R Z543 u67 67),(R Z5556 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1817 u67 67),Z6918,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z3522,(R Z5001 u127 127)⟩,⟨⟨Z909,(R Z5652 u127 127),Z909,Z909⟩,⟨(R u108 Z2223 108),(R Z7688 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3863,Z5240⟩,⟨⟨(R u84 Z1221 84),(R (R Z5751 u102 102) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2613,(R (R u3 Z4465 3) u127 127),(R Z5341 u102 102)⟩⟩,⟨⟨⟨Z287,(R Z5485 u109 109),Z287,Z287⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z6256 u28 28),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R u57 Z3034 57),Z4934⟩,⟨⟨Z609,(R (R Z5577 u93 93) u117 117),Z609,Z609⟩,⟨(R (R (R Z1893 u5 5) u33 33) u39 39),(R Z7044 u11 11),(R (R (R Z1893 u5 5) u33 33) u39 39),(R (R (R Z1893 u5 5) u33 33) u39 39)⟩,Z3593,(R Z5029 u109 109)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5682 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u46 Z2296 46),Z4060,(R Z5262 u102 102)⟩,⟨⟨Z1296,(R Z5806 u127 127),Z1296,Z1296⟩,(R u116 (R u84 Z2699 84) 116),(R (R (R u3 Z4633 3) u109 109) u117 117),(R Z5367 u102 102)⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5503 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1641,(R (R (R Z6754 u4 4) u11 11) u28 28),Z1641,Z1641⟩,(R u126 Z3199 126),Z4957⟩,⟨⟨(R u80 Z804 80),(R Z5602 u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u71 Z2022 71),(R (R Z7238 u11 11) u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3716,(R Z5047 u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5706 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2413,Z4228,(R Z5297 u127 127)⟩,⟨⟨(R (R Z1364 u11 11) u28 28),(R Z5826 u109 109),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u126 Z2816 126),Z4772,Z5397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5435 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1423,(R (R Z5859 u117 117) u127 127),Z1423,Z1423⟩,Z2928,Z4842⟩,⟨⟨Z480,(R (R Z5533 u93 93) u102 102),Z480,Z480⟩,⟨(R u106 Z1746 106),(R Z6877 u4 4),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3337,(R Z4983 u109 109)⟩,⟨⟨(R u84 Z892 84),Z5635,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7589 u19 19) u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3827,(R Z5221 u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z5736 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2548 121),Z4348,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5458 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5992 u4 4) u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2963 121),(R Z4893 u127 127)⟩,⟨⟨(R (R (R (R Z568 u4 4) u11 11) u16 16) u44 44),(R (R Z5563 u93 93) u109 109),(R (R (R (R Z568 u4 4) u11 11) u16 16) u44 44),(R (R (R (R Z568 u4 4) u11 11) u16 16) u44 44)⟩,⟨(R u116 Z1847 116),(R (R Z6961 u19 19) u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3550,(R Z5006 u102 102)⟩,⟨⟨(R u84 Z948 84),(R Z5658 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2241,(R Z7740 u28 28),Z2241,Z2241⟩,Z3875,Z5244⟩,⟨⟨(R u84 Z1227 84),(R Z5791 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u116 Z2640 116),Z4488,Z5346⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5489,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6428 u19 19),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u121 Z3060 121),(R Z4938 u93 93)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1925,(R Z7101 u19 19),Z1925,Z1925⟩,Z3613,(R Z5033 u109 109)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5686 u109 109) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2310,(R Z4080 u102 102),(R (R Z5267 u102 102) u127 127)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5812 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4644 u109 109),(R (R Z5372 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5509 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u80 Z1651 80),(R (R Z6812 u4 4) u19 19),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4961⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5606 u102 102),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z2041,(R (R Z7254 u11 11) u28 28),Z2041,Z2041⟩,Z3759,(R Z5055 u127 127)⟩,⟨⟨Z1079,(R Z5719 u102 102),Z1079,Z1079⟩,(R (R Z2452 u79 79) u127 127),(R Z4260 u93 93),(R Z5302 u127 127)⟩,⟨⟨Z1373,(R (R Z5831 u109 109) u127 127),Z1373,Z1373⟩,Z2827,(R Z4788 u102 102),(R Z5407 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5439 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1429 84),Z5866,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u57 Z2946 57),Z4847⟩,⟨⟨(R u106 Z485 106),(R (R Z5537 u93 93) u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1792,(R Z6901 u11 11),Z1792,Z1792⟩,Z3378,(R Z4987 u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z5639 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z7594 u19 19) u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3833,(R (R Z5227 u93 93) u109 109)⟩,⟨⟨Z1182,(R (R Z5742 u102 102) u127 127),Z1182,Z1182⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4376 u93 93),(R Z5331 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5462 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1544 126),(R Z6012 u4 4),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z3020 57),Z4922⟩,⟨⟨Z574,(R (R Z5568 u93 93) u117 117),Z574,Z574⟩,⟨Z1857,Z6983,Z1857,Z1857⟩,Z3566,(R Z5010 u102 102)⟩,⟨⟨(R u84 Z998 84),(R (R Z5662 u102 102) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7760 u28 28),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3883,(R Z5250 u109 109)⟩,⟨⟨(R u57 Z1248 57),Z5796,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 Z2645 116),(R (R u3 Z4525 3) u102 102),(R Z5352 u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5493 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6536 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4944 u109 109)⟩,⟨⟨(R u80 Z680 80),(R Z5590 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1937,(R Z7176 u11 11),Z1937,Z1937⟩,Z3619,Z5037⟩,⟨⟨Z1023,Z5691,Z1023,Z1023⟩,(R u62 (R u46 Z2362 46) 62),Z4116,(R Z5284 u127 127)⟩,⟨⟨Z1331,(R Z5817 u109 109),Z1331,Z1331⟩,(R u116 (R u84 Z2712 84) 116),Z4684,Z5385⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5515 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R Z6838 u4 4),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z3234 u61 61) u64 64),(R Z4967 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5621 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z7278 u11 11),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3778,Z5199⟩,⟨⟨Z1108,(R (R Z5724 u102 102) u127 127),Z1108,Z1108⟩,(R (R (R Z2479 u16 16) u44 44) u64 64),(R u3 Z4285 3),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z1384,(R Z5835 u109 109),Z1384,Z1384⟩,(R (R Z2873 u117 117) u127 127),Z4807,(R Z5416 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5443 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1434 84),(R (R Z5871 u117 117) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2955 121),(R (R Z4855 u102 102) u117 117)⟩,⟨⟨Z529,(R (R (R Z5541 u93 93) u102 102) u127 127),Z529,Z529⟩,⟨(R Z1813 u67 67),(R (R Z6907 u11 11) u28 28),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z3446,(R Z4994 u109 109)⟩,⟨⟨(R u84 Z905 84),(R Z5646 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z2213 u11 11) u35 35) u44 44),(R Z7647 u28 28),(R (R (R Z2213 u11 11) u35 35) u44 44),(R (R (R Z2213 u11 11) u35 35) u44 44)⟩,Z3859,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5746 u102 102) u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R u116 Z2589 116),(R Z4416 u93 93),(R Z5335 u93 93)⟩⟩,⟨⟨⟨Z267,(R Z5477 u117 117),Z267,Z267⟩,⟨Z1554,(R (R Z6196 u11 11) u28 28),Z1554,Z1554⟩,(R u57 Z3030 57),Z4928⟩,⟨⟨(R u80 Z583 80),(R Z5572 u93 93),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u116 Z1863 116),(R Z6996 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3575,Z5023⟩,⟨⟨(R u84 Z1002 84),Z5678,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u108 (R u106 Z2282 106) 108),(R (R u3 Z3993 3) u93 93),(R Z5257 u127 127)⟩,⟨⟨(R u121 Z1276 121),Z5802,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2655,(R Z4544 u102 102),(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5498 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u80 Z1635 80),(R Z6723 u4 4),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u116 (R u108 Z3114 108) 116),(R Z4951 u127 127)⟩,⟨⟨(R u80 Z796 80),(R Z5597 u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u71 Z2016 71),(R (R Z7221 u11 11) u19 19),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3658,(R Z5041 u127 127)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5701 u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,Z2401,(R (R u3 Z4197 3) u93 93),(R Z5290 u109 109)⟩,⟨⟨(R Z1339 u122 122),(R Z5821 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R Z2741 u54 54) u61 61),(R Z4732 u127 127),(R (R Z5393 u109 109) u117 117)⟩⟩,⟨⟨⟨Z452,(R (R Z5521 u93 93) u102 102),Z452,Z452⟩,⟨(R u65 Z1700 65),(R (R Z6845 u4 4) u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z3303 126),(R Z4972 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5627 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2077 u102 102),(R Z7326 u19 19),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3784,(R Z5207 u127 127)⟩,⟨⟨Z1125,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1125,Z1125⟩,Z2507,(R Z4300 u117 117),(R Z5313 u93 93)⟩,⟨⟨Z1388,(R Z5842 u127 127),Z1388,Z1388⟩,Z2878,(R Z4814 u93 93),(R Z5424 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18732 ok18732)
