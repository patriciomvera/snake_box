import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 891817190561988640) (lf 57349)) (node (lf 11476983971) (lf 1026926274868150296) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 9150566945342316298294) (lf 13490495683) (lf 13490495683)) (node (lf 1117024664420122824) (lf 5534689831825006821388) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9740205143286557491204) (lf 9328836636) (lf 909828291207708714) (lf 9740205143286557491204)) (node (lf 10994520702000933650442) (lf 981884780365135900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794251) (lf 1080969471202082880) (lf 1794251) (lf 1794251)) (node (lf 16712130743) (lf 6124994653782087483412) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 123151745236999) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 8412526040109193527340) (lf 16174686353) (lf 16174686353)) (node (lf 1613973) (lf 136347898544214) (lf 1613973) (lf 1613973)) (node (lf 3277079) (lf 8781532965983954173972) (lf 3277079) (lf 3277079))) (node (node (lf 86871821664394) (lf 1117019160485757030) (lf 86871821664394) (lf 86871821664394)) (node (lf 16711622837) (lf 864790090273521716) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 7453160220494521352200) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 8781532967083465801750) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335429) (lf 9060401163) (lf 828755800930730020) (lf 1335429)) (node (lf 15369281699) (lf 1008926169741606936) (lf 15369281699) (lf 15369281699)) (node (lf 56630687883331) (lf 105558888153146) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438291535) (lf 5903633720499123699724) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887580933094851559428) (lf 136348502523932) (lf 999900284157935664) (lf 9887580933094851559428)) (node (lf 103915460059301) (lf 900825483422728220) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1035933475868033088) (lf 5302214727) (lf 5302214727)) (node (lf 210015244697710) (lf 8191048004439824875540) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013756563) (lf 105562176995392) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1026915279751823404) (lf 29140480991253) (lf 29140480991253)) (node (lf 16644833480) (lf 1026943868799320160) (lf 16644833480) (lf 16644833480)) (node (lf 3227941) (lf 6493974572352735019030) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 119852807454744) (lf 2214846491) (lf 2214846491)) (node (lf 105565935485086) (lf 1035926877187522612) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 7674566185375712411656) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 7453223280784909303834) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 109960491499544) (lf 7305676356389798494246) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1117024657037197336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 123151745466426) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194321) (lf 7453178237092054122508) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302667) (lf 98965375107124) (lf 122058542874718) (lf 1302667)) (node (lf 3154468903) (lf 109959619084316) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 981894678385999944) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 855774099086278676) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 123151745466379) (lf 30238650343447) (lf 30238650343447)) (node (lf 846776247694688404) (lf 1080958476085805100) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690034775) (lf 5903588682303826657288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 828753600967917590) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140627843104918) (lf 98961818288152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 1026919679543509044) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400238163494748198) (lf 6494019600652427411464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3318163) (lf 7305793443383040573466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 94560953008139) (lf 909831589474156582) (lf 7231862348606289805445)) (node (lf 1515687) (lf 819754091852234780) (lf 1515687) (lf 1515687)) (node (lf 114912455598217) (lf 1117019159478976570) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 98965375664180) (lf 909834889619652676) (lf 3288473609)) (node (lf 62126769446957) (lf 1080987063388209180) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206673) (lf 1080983764853276758) (lf 15101206673) (lf 15101206673)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 119856096591962) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 819754093999734836) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 7231790284410349322248) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522871) (lf 7674638250666331865110) (lf 3522871) (lf 3522871))) (node (node (lf 123156108132496) (lf 1116992771199516696) (lf 123156108132496) (lf 123156108132496)) (node (lf 5033746499) (lf 8412580088802280210486) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 999900281473581064) (lf 16711999717) (lf 16711999717)) (node (lf 3285391) (lf 7674593220167616217120) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 7674728328156437577760) (lf 548869)) (node (lf 1351717) (lf 105561572507672) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 9150593966940080570422) (lf 13490495621) (lf 13490495621)) (node (lf 15235375275) (lf 6124985642184786214924) (lf 15235375275) (lf 15235375275))) (node (node (lf 900799099506311300) (lf 123154362794012) (lf 7453367404769078444074) (lf 900799099506311300)) (node (lf 1417261) (lf 1080963973643681820) (lf 1417261) (lf 1417261)) (node (lf 13624713357) (lf 8412697187890150195264) (lf 13624713357) (lf 13624713357)) (node (lf 25233924214) (lf 7305586274501646270484) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570207763) (lf 125351036928011) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 819749694074175532) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 9150593986731289870426) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 7674755343157132083220) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 126452293746699) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 172627285393434) (lf 8486367063997741006900) (lf 172627285393434) (lf 172627285393434)) (node (lf 6778806339) (lf 5903651732698609958920) (lf 6778806339) (lf 6778806339)) (node (lf 3211591) (lf 7674755344256643710998) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 136348502523915) (lf 104465954013220) (lf 1204363)) (node (lf 15369347237) (lf 119855223881752) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 1035933474257109050) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194343) (lf 828744804203675660) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988677) (lf 8455946251) (lf 7674728336952530599984) (lf 11610988677)) (node (lf 97318390243469) (lf 1026926274868150300) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 981894675970048072) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 6493974571253223391252) (lf 17249018049) (lf 17249018049))) (node (node (lf 29138736029715) (lf 981894678989979720) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347742228) (lf 94566456180780) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 1117015861346893920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7453205264187376533526) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 131948911755288) (lf 6375596059) (lf 6375596059)) (node (lf 21475369008) (lf 8412697181293080428596) (lf 21475369008) (lf 21475369008)) (node (lf 1603336999258325028) (lf 6493992579054663139336) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 828755800259641370) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630683653) (lf 119856096296984) (lf 828759099599880230) (lf 4630683653)) (node (lf 15503515811) (lf 819749693805658140) (lf 15503515811) (lf 15503515811)) (node (lf 1477224663142154248) (lf 1117012562409111610) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17248952497) (lf 7305631306099873546252) (lf 17248952497) (lf 17248952497))) (node (node (lf 1433735) (lf 98965106901044) (lf 936856486981271620) (lf 1433735)) (node (lf 12819243183) (lf 126450683002908) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 9150593976835685220424) (lf 62128917192777) (lf 62128917192777)) (node (lf 3482023) (lf 6494001592850987663380) (lf 3482023) (lf 3482023))) (node (node (lf 84022336846697872777953286) (lf 136348502523990) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 8486511174787770613804) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701911) (lf 6493884492663606050824) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 7453232285785140805654) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777241) (lf 1035926877187244056) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695665) (lf 9150666023434607001652) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577847527) (lf 7453250292487068925960) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 7674755346455666966554) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 98965375057948) (lf 8191237165519779430438) (lf 319495)) (node (lf 1450149) (lf 98961818288156) (lf 1450149) (lf 1450149)) (node (lf 14027399305) (lf 136347898544186) (lf 14027399305) (lf 14027399305)) (node (lf 2023543) (lf 891813890684928012) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 999907981678854214) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1080989262411497500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1035951066443415638) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 104465953882132) (lf 3162383) (lf 3162383))) (node (node (lf 1261021641035644936) (lf 1080987064931844192) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925158) (lf 8486322028001467220020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 8191020976244990836744) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 909828289865531414) (lf 3473723) (lf 3473723))) (node (node (lf 123158188531856) (lf 5771837464) (lf 123158188531856) (lf 123158188531856)) (node (lf 13624713411) (lf 864791192469504054) (lf 13624713411) (lf 13624713411)) (node (lf 1974503) (lf 909831587460890632) (lf 1974503) (lf 1974503)) (node (lf 3408241) (lf 7231916398394055458848) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 8191246169420499304480) (lf 548875)) (node (lf 55528894341157) (lf 1117002666804314136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1026920779055136822) (lf 1630279) (lf 1630279)) (node (lf 15168258218) (lf 855765302456254476) (lf 15168258218) (lf 15168258218))) (node (node (lf 352267) (lf 125353654517788) (lf 8191264189316566958122) (lf 352267)) (node (lf 26941055082509) (lf 109955995090972) (lf 26941055082509) (lf 26941055082509)) (node (lf 13960298636) (lf 8412724209487914467392) (lf 13960298636) (lf 13960298636)) (node (lf 2040055) (lf 8781325800401094754324) (lf 2040055) (lf 2040055))) (node (node (lf 5570256915) (lf 136348770959418) (lf 5570256915) (lf 5570256915)) (node (lf 3691405347) (lf 8412535047308448284716) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 1026940570264436826) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 6125012669280108625942) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 136347898544139) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 8043681235024925491252) (lf 12953559213) (lf 12953559213)) (node (lf 1876195) (lf 6051252706886319079432) (lf 1876195) (lf 1876195)) (node (lf 3342663) (lf 6272613645666841002010) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 9328361496) (lf 936849888569327652) (lf 1597587)) (node (lf 125906229502117) (lf 1117015860944044056) (lf 125906229502117) (lf 125906229502117)) (node (lf 927851487757353094) (lf 109956934729786) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 8191029985643268849676) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 94561892663307) (lf 7674755358550294872112) (lf 385055)) (node (lf 792728653582860428) (lf 105561572507676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 1080973869248593992) (lf 14966989007) (lf 14966989007)) (node (lf 1157561459784024256) (lf 7305631310497920057364) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10182728842672787832836) (lf 1026930675532202056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 8855301941074556616748) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244826) (lf 1080989263351119972) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162411) (lf 6493992586751244533782) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 900814488306286616) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421873) (lf 981883683269722164) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909249589412) (lf 6494001586253917896712) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227987) (lf 7305703371390492999706) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11074084997) (lf 125353386082328) (lf 8191147093527231856678) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 94563771711516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 1080987063388209210) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 7453223273088327909388) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 1008905281637974068) (lf 936857586492899398) (lf 1695919)) (node (lf 16040452267) (lf 1008926169741606940) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771728) (lf 1026930674659786824) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3178761) (lf 7453232284685629177876) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 1008926172627337306) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1026915281496997932) (lf 101717107957911) (lf 101717107957911)) (node (lf 105784551419033653416149022) (lf 5534689829625983565832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 828755799991205910) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 864791188308672536) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545776) (lf 900819985864540214) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577781927) (lf 7305703361494888349704) (lf 16577781927) (lf 16577781927)) (node (lf 3457381) (lf 855774099891585056) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 9060171804) (lf 7674755353052736733222) (lf 1368199)) (node (lf 12416589961) (lf 1035926877187244060) (lf 12416589961) (lf 12416589961)) (node (lf 12175256455500754599946) (lf 8412616123096857378880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 891817189219811340) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1080963975187660854) (lf 7453376426261984362564) (lf 14026940557)) (node (lf 16174686383) (lf 126452293746716) (lf 16174686383) (lf 16174686383)) (node (lf 12470404365078690807826) (lf 1035953265466703958) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293455) (lf 936849887495585812) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 1117015862219309152) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 900818886352912436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321425) (lf 6051207670890045292552) (lf 15101321425) (lf 15101321425)) (node (lf 3375425) (lf 882809990636142614) (lf 3375425) (lf 3375425))) (node (node (lf 3422855203) (lf 126450682773528) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 8855337975369133785142) (lf 14161600707) (lf 14161600707)) (node (lf 16712081637) (lf 8191237149027105013768) (lf 16712081637) (lf 16712081637)) (node (lf 3359091) (lf 8191147090228696973344) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 8191291205416773091360) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 126450683002904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 9150666024534118629430) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897103) (lf 7674512144379207122956) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1400971) (lf 131950455947292) (lf 882806693846089776) (lf 1400971)) (node (lf 1351106279510409228) (lf 125351036928028) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 2039993) (lf 828747003763834900) (lf 2039993) (lf 2039993))) (node (node (lf 14161191059) (lf 105562176667712) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 864785690750566444) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 1080983765792981082) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211553) (lf 7453178242589612261398) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 3892543512) (lf 2214830101) (lf 2214830101)) (node (lf 106115691372703) (lf 9150485879449511854132) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 855771899257683976) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7305631313796454940698) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 98965375057944) (lf 7674755351953225105444) (lf 872488965)) (node (lf 30239724199971) (lf 1117018059967332376) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 1035937872303685690) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723713616) (lf 6272586616372495335436) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 107764891713604) (lf 1187975)) (node (lf 1433647) (lf 1026930672914726940) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8412697192288196706376) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 8781370836397368541204) (lf 3219847) (lf 3219847))) (node (node (lf 98966046916740) (lf 109960223506504) (lf 98966046916740) (lf 98966046916740)) (node (lf 103915996881045) (lf 8265042159511796252716) (lf 103915996881045) (lf 103915996881045)) (node (lf 745501) (lf 1117024657439916144) (lf 745501) (lf 745501)) (node (lf 3309867) (lf 7674584207470803320854) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 94566456066072) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744825) (lf 9150593965840568942644) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808136231) (lf 7305658325498614562824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 909828290133966874) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 136348502523928) (lf 909828290939273254) (lf 13221601413)) (node (lf 1368229) (lf 1035922479140667420) (lf 1368229) (lf 1368229)) (node (lf 114912455614601) (lf 1080989262411497530) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 828755799320117260) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 1116991672695062580) (lf 999913478834339920) (lf 2214731789)) (node (lf 1450033) (lf 1117012562409111580) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 1117002667207360584) (lf 16174948559) (lf 16174948559)) (node (lf 3293449) (lf 7231889370199221420052) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 1117012562409111563) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107859607) (lf 1080958477025542188) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 6124985639985762959368) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359031) (lf 828759098526138390) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919787536) (lf 1008906378532012056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4765294659) (lf 100064014319670) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 882806691161735176) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408231) (lf 828753601639006240) (lf 3408231) (lf 3408231)))) (node (node (node (lf 40133852274697) (lf 105557411463179) (lf 7453277332776530870314) (lf 40133852274697)) (node (lf 828759099600830600) (lf 100059450884124) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698537163) (lf 981890277923536960) (lf 14698537163) (lf 14698537163)) (node (lf 7986798679) (lf 7674755338759085572108) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 9060401210) (lf 7674755370644922777670) (lf 11879587985)) (node (lf 106114751766673) (lf 6715425585324827770924) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1117019159478976598) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 936853186030469140) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707987) (lf 1117018060974129252) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 1035926877187293236) (lf 12953526455) (lf 12953526455)) (node (lf 123710025113761) (lf 828744803935240200) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 7305793441184017317910) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 900825483422728216) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 100064014549046) (lf 1613893) (lf 1613893)) (node (lf 16712081609) (lf 7674755336560062316552) (lf 16712081609) (lf 16712081609)) (node (lf 3252619) (lf 909828290536620064) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 909831589071503392) (lf 90117)) (node (lf 12013887651) (lf 1035933474257109016) (lf 12013887651) (lf 12013887651)) (node (lf 1614019) (lf 981884782781349942) (lf 1614019) (lf 1614019)) (node (lf 16040878283) (lf 5682263784414951669772) (lf 16040878283) (lf 16040878283))) (node (node (lf 9740205143287027277830) (lf 119852807454727) (lf 936849888971980842) (lf 9740205143287027277830)) (node (lf 11611234467) (lf 1008906378532012060) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1116998268757917760) (lf 14698504387) (lf 14698504387)) (node (lf 16577781943) (lf 6493929535256949604372) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 123154362794042) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 8486313016404165951532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14094467220) (lf 8412724223781565628506) (lf 14094467220) (lf 14094467220)) (node (lf 3293463) (lf 7453376399873705295892) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 1117019159478976523) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711688377) (lf 8043645206227906461748) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564843680) (lf 7674521149379438624776) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293509) (lf 7453376400973216923670) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597573) (lf 123154362793995) (lf 7453250307880231714852) (lf 1597573)) (node (lf 125905692565667) (lf 1026940568519524376) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 981890277923356730) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438291503) (lf 6051207673089068548108) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887652990688889487364) (lf 136347495137291) (lf 909831590145245232) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 105558888153116) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 9150666030031676768320) (lf 6375989323) (lf 6375989323)) (node (lf 210015244697694) (lf 6051252713483388846100) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 14161240211) (lf 109956934729735) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 1035922479140782124) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 1035951068054077536) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 828750302432985110) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 123151744991256) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 1080962874132316212) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531981545509) (lf 8191075019440519381000) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 9060401176) (lf 7453250308979743342630) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 131949851967512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 126450683002938) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 6272613637970259607564) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433739) (lf 900818886352863239) (lf 130854635896942) (lf 1433739)) (node (lf 7449468971) (lf 119852807929884) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 8412724213885960978504) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 7305649324896429572116) (lf 3318163) (lf 3318163))) (node (node (lf 47830836387863) (lf 123154631229526) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163456660) (lf 8265123224305089069100) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690034767) (lf 6051162634893771505672) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 855775198732140566) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 981883680853491736) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 8855473082258443518004) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911075) (lf 828755799051681800) (lf 16040911075) (lf 16040911075)) (node (lf 3342687) (lf 7453367395972985421850) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 94567328481308) (lf 7305793449980110340134) (lf 1105927)) (node (lf 1368201) (lf 98959939239964) (lf 1368201) (lf 1368201)) (node (lf 1646789) (lf 126452293746746) (lf 1646789) (lf 1646789)) (node (lf 1859763) (lf 7453277316283856453644) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 100064886734902) (lf 936856487383924804) (lf 5435957257)) (node (lf 62125695672337) (lf 1117015860944044060) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948497) (lf 1117012562409111638) (lf 16174948497) (lf 16174948497)) (node (lf 3260685) (lf 7453277320681902964756) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768329) (lf 1026943869403299936) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 8043600170231632674868) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610177917086) (lf 7305577260705321746440) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 104465953898518) (lf 3359035) (lf 3359035))) (node (node (lf 123158188531870) (lf 100064014286872) (lf 123158188531870) (lf 123158188531870)) (node (lf 5570617411) (lf 8486367065097252634678) (lf 5570617411) (lf 5570617411)) (node (lf 15504023753) (lf 1071957875511640072) (lf 15504023753) (lf 15504023753)) (node (lf 3309935) (lf 8191102054232423186464) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 8191237162221244547104) (lf 548871)) (node (lf 29140078338083) (lf 981894675969933336) (lf 29140078338083) (lf 29140078338083)) (node (lf 1876165) (lf 1008906380545622070) (lf 1876165) (lf 1876165)) (node (lf 15973761226) (lf 6272559594774731063308) (lf 15973761226) (lf 15973761226))) (node (node (lf 1138699) (lf 123151744991243) (lf 7453376411968333201450) (lf 1138699)) (node (lf 26941055131685) (lf 1116992771199516700) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366541) (lf 8486484164185122619456) (lf 14027366541) (lf 14027366541)) (node (lf 25233924214) (lf 7453160227091591118868) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 126450682773515) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 7084369473998944649260) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907527) (lf 1008926171754922074) (lf 65427317907527) (lf 65427317907527)) (node (lf 3522841) (lf 8781559987581718446100) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236565) (lf 1117024658043895920) (lf 18143888236565) (lf 18143888236565)) (node (lf 172627285327898) (lf 8855301945472603127860) (lf 172627285327898) (lf 172627285327898)) (node (lf 6778806307) (lf 828747002958528520) (lf 6778806307) (lf 6778806307)) (node (lf 3227975) (lf 8191291199919214952470) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 9060728843) (lf 882806693040783396) (lf 1335435)) (node (lf 12148056197) (lf 1026943867054456856) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 1080969471201902650) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 7305586270103599759372) (lf 16175194319) (lf 16175194319))) (node (node (lf 774698310208405636) (lf 9329164316) (lf 8191237171017337569328) (lf 774698310208405636)) (node (lf 103915728511117) (lf 1035933474257109020) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 1008916274136924232) (lf 7449862223) (lf 7449862223)) (node (lf 17248952545) (lf 828750302298767380) (lf 17248952545) (lf 17248952545))) (node (node (lf 29139004465171) (lf 1008916276754251848) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 7379562415175108132908) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765570287405265141786) (lf 9150621013826612281444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 7674566193072293806102) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 136347495137304) (lf 6375596055) (lf 6375596055)) (node (lf 21475368992) (lf 8486484157588052852788) (lf 21475368992) (lf 21475368992)) (node (lf 195719848296484) (lf 828752500516749320) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293521) (lf 7305676349792728727578) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 123154362794008) (lf 7305703377987562766374) (lf 4630814725)) (node (lf 12282355879) (lf 94561892663324) (lf 12282355879) (lf 12282355879)) (node (lf 1477224663142137864) (lf 119855223881786) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16174948529) (lf 7453205258689818394636) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695879) (lf 98961818288139) (lf 999906881764573252) (lf 1695879)) (node (lf 16040468655) (lf 131948912230428) (lf 16040468655) (lf 16040468655)) (node (lf 62127843385361) (lf 1008916276150272072) (lf 62127843385361) (lf 62127843385361)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 136347495612427) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1396180759362289702) (lf 8855446056262632734764) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 69825498701855) (lf 828739306377019400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326257) (lf 7674593214670058078230) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293661) (lf 1080962874132037656) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 1080962875072053300) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040911047) (lf 8191120055436793167880) (lf 16040911047) (lf 16040911047)) (node (lf 3375461) (lf 8191264180520473935898) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 100059182235655) (lf 7453376409769309945894) (lf 581639)) (node (lf 12416491657) (lf 981883680853491740) (lf 12416491657) (lf 12416491657)) (node (lf 14027399305) (lf 900825484362317888) (lf 14027399305) (lf 14027399305)) (node (lf 8523817079) (lf 909828289194442764) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 936859785918808138) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 1117018059967332380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107619411) (lf 1080987063388209238) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 882806691967041556) (lf 3211535) (lf 3211535))) (node (node (lf 1261025489527685128) (lf 1080987063388209163) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651925142) (lf 8855256909476329340980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 8781316786604770230280) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 936849887629803542) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 119852807700504) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8043681236124437119030) (lf 14161584323) (lf 14161584323)) (node (lf 16711999689) (lf 936853185225162760) (lf 16711999689) (lf 16711999689)) (node (lf 3441009) (lf 7305703374689027883040) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 7674755349754201849888) (lf 286739)) (node (lf 55528357404677) (lf 109959619084312) (lf 55528357404677) (lf 55528357404677)) (node (lf 47833655337027) (lf 8855473083357955145782) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857051963562) (lf 7231790286609372577804) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 614411) (lf 126452897726492) (lf 8781559999676346351658) (lf 614411)) (node (lf 1351106279510458404) (lf 5771837468) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13557596300) (lf 8486511185782886891584) (lf 13557596300) (lf 13557596300)) (node (lf 16712130745) (lf 6051225691885624573972) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 9060728890) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 8486322023603420708908) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672326) (lf 9150621008329054142554) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277083) (lf 828747003898052630) (lf 3277083) (lf 3277083))) (node (node (lf 1946378261) (lf 94560953008152) (lf 1946378261) (lf 1946378261)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 6125039683181291503624) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 6493974574551758274586) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 94567060045848) (lf 999900283352629284) (lf 1597603)) (node (lf 125905692565637) (lf 123153758814232) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 981894675969933370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080995317645164718) (lf 8781325796003048243212) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647199) (lf 94567060389932) (lf 8191264192615101841456) (lf 647199)) (node (lf 846773498580123788) (lf 109956934729756) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 1117002666804428872) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 7453205263087864905748) (lf 3162371) (lf 3162371))) (node (node (lf 10182836929063844724740) (lf 1035937874518523976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 9150449846254446313516) (lf 103916265447589) (lf 103916265447589)) (node (lf 122060489179290) (lf 1117018060370149476) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 828752501456273430) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 1008900880973791256) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 8412724202890844700724) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7453277323980437848090) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 125353654517784) (lf 104465954029606) (lf 13221568645)) (node (lf 11879637157) (lf 981879282806915100) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 1117015860944044090) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 1008905279020367883) (lf 999907981276201030) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 1026940568519524380) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 1035937873914544200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 7674593213570546450452) (lf 3211529) (lf 3211529))) (node (node (lf 100615985488019) (lf 1026940571136852058) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 8855473077860397006892) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 5682263782215928414216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473717) (lf 7231889371298733047830) (lf 3473717) (lf 3473717))) (node (node (lf 87045020344130017658339344) (lf 900819985864507416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933327044768) (lf 981884780365168694) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15503777959) (lf 7453277314084833198088) (lf 15503777959) (lf 15503777959)) (node (lf 3506533) (lf 7305649331493499338784) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 3892543499) (lf 8191291208715307974694) (lf 1630343)) (node (lf 1515697) (lf 1080962874132037660) (lf 1515697) (lf 1515697)) (node (lf 1486230763019452426) (lf 8486403099391829803072) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523800679) (lf 909831587729326092) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 7674737355146901635140) (lf 10805715081)) (node (lf 12953460909) (lf 1117024657037197340) (lf 12953460909) (lf 12953460909)) (node (lf 1794259) (lf 1080989262411497558) (lf 1794259) (lf 1794259)) (node (lf 3326223) (lf 999900282278887444) (lf 3326223) (lf 3326223))) (node (node (lf 32437539397651) (lf 123154363039840) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115288719541) (lf 981883680853540916) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821471) (lf 6124994647185017716744) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 891817189890899990) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 131948912001048) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 9150485880549023481910) (lf 15235342531) (lf 15235342531)) (node (lf 1974501) (lf 7453376393276635529224) (lf 1974501) (lf 1974501)) (node (lf 3391859) (lf 104465953980448) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 828753601907441700) (lf 1106053)) (node (lf 10773348927598900822020) (lf 131948912230424) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 1080963974583681078) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 8191020978444014092300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1663115) (lf 131948911755275) (lf 891813893100847152) (lf 1663115)) (node (lf 97318390292645) (lf 131948912001052) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1026926276613275712) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 855768601528057876) (lf 2105533) (lf 2105533))) (node (node (lf 10403111059) (lf 1008911878707740736) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 900814488306401324) (lf 12282388643) (lf 12282388643)) (node (lf 1843401) (lf 1117012562812010586) (lf 1843401) (lf 1843401)) (node (lf 3244321) (lf 7674539171474529533974) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 105557411463192) (lf 1946329101) (lf 1946329101)) (node (lf 864796144030826654) (lf 900818889976905780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 7231844327605877866504) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 7453205266386399789082) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 9060171800) (lf 8191264186018032074788) (lf 1409359877)) (node (lf 56628540137507) (lf 125352782102552) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 1080973869248479290) (lf 1646665) (lf 1646665)) (node (lf 202317723713584) (lf 828747003226963980) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 108864403341382) (lf 1302673)) (node (lf 3288719403) (lf 1035937872303685660) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 8486484168583169130568) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 6125057704176870785044) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 119855827861590) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 8412616112101741101100) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794653) (lf 5460866824533992112136) (lf 794653) (lf 794653)) (node (lf 3375405) (lf 8191093041535610290198) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 98959939239960) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 1008905281033994292) (lf 106115691323553) (lf 106115691323553)) (node (lf 65427854647335) (lf 7453232278088559411208) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178845) (lf 936849887898239002) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11074183301) (lf 136348770959384) (lf 936849888703545382) (lf 11074183301)) (node (lf 12416589991) (lf 1080958476085461020) (lf 12416589991) (lf 12416589991)) (node (lf 1646791) (lf 1117018059967332410) (lf 1646791) (lf 1646791)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1116991671687872523) (lf 1071971072872398928) (lf 3288473613)) (node (lf 35737416622125) (lf 119855223881756) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353743) (lf 1008926169741606998) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326217) (lf 7453250299084138692628) (lf 3326217) (lf 3326217))) (node (node (lf 100066162565254) (lf 1117012563684425818) (lf 100066162565254) (lf 100066162565254)) (node (lf 135802102669463) (lf 1116987274044571692) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 6493920521460625080328) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 7231916392896497319958) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454623) (lf 1026920777309929496) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 7379562420672666271798) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 891813890416492552) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424615) (lf 7231871362397781671968) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9739988966106397196292) (lf 109960223064092) (lf 8191147095726255112234) (lf 9739988966106397196292)) (node (lf 1400875) (lf 864791188308672540) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1008911876090413120) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 8191264172823892541452) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 5771837451) (lf 8191291226307494019142) (lf 14027071633)) (node (lf 132504104607917) (lf 810742494819418156) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 126452293746774) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 7305793440084505690132) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 1080962874132086836) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821457) (lf 855766401699463176) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 7453367393773962166294) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 105558888153112) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 8265123229802647207990) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040049) (lf 8191264170624869285896) (lf 2040049) (lf 2040049)) (node (lf 3375481) (lf 936849888300892192) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 999903581619077152) (lf 155653)) (node (lf 15235113123) (lf 1080969471201902616) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 8412724203990356328502) (lf 15369543875) (lf 15369543875)) (node (lf 16040878251) (lf 5903624713299868942348) (lf 16040878251) (lf 16040878251))) (node (node (lf 9731907717) (lf 119852807454731) (lf 999900283755282474) (lf 9731907717)) (node (lf 11745452195) (lf 1026920777309929500) (lf 11745452195) (lf 11745452195)) (node (lf 14027415749) (lf 105561572687936) (lf 14027415749) (lf 14027415749)) (node (lf 136356019617974) (lf 828744804740546580) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1812111379) (lf 123151745237003) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8855247897879028072492) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 8486511200076538052698) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326231) (lf 7674737328758622568468) (lf 3326231) (lf 3326231))) (node (node (lf 119857371897994) (lf 1117019160754192486) (lf 119857371897994) (lf 119857371897994)) (node (lf 1116998273120780468) (lf 8265006135112823734324) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 7674737329858134196246) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 126452897726475) (lf 7305703376888051138596) (lf 1204359)) (node (lf 12148121765) (lf 1035947767908483096) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 1008911876090232890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503521126143398363182) (lf 6124994649384040972300) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9887652997286160605194) (lf 136348770959388) (lf 7305793455477668479024) (lf 9887652997286160605194)) (node (lf 103915460059277) (lf 981890277923356700) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 1080969472141819968) (lf 7449731147) (lf 7449731147)) (node (lf 17249018097) (lf 6125039689778361270292) (lf 17249018097) (lf 17249018097))) (node (node (lf 7748434236364146507923) (lf 109960223178824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 1080958476085575724) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376087579) (lf 9150666047623862812768) (lf 6376087579) (lf 6376087579)) (node (lf 3162407) (lf 7231844335302459260950) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 125351036682264) (lf 6375612447) (lf 6375612447)) (node (lf 105015575691422) (lf 98964502921268) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542276) (lf 6125057697579801018376) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211601) (lf 7305658335394219212826) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 9328836632) (lf 7674611237864660615206) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 136347898544152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477224663142154308) (lf 8456421434) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507191877809) (lf 828750301761896460) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695883) (lf 900818890580885556) (lf 891820490707484740) (lf 1695883)) (node (lf 7449468967) (lf 123151745466396) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 8486511190180933402696) (lf 62127843434569) (lf 62127843434569)) (node (lf 3350935) (lf 7453223277486374420500) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 125353654517846) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 9150566939844758159404) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 6124949611188743929864) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 7231871356900223533078) (lf 3211569) (lf 3211569))) (node (node (lf 18143888220177) (lf 1008905279020367896) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115557105825) (lf 9150620987438333214772) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007367) (lf 7231889363602151653384) (lf 15504007367) (lf 15504007367)) (node (lf 3440993) (lf 7453376403172240179226) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 98965106622492) (lf 7453367402570055188518) (lf 73735)) (node (lf 12416589989) (lf 864790088797028380) (lf 12416589989) (lf 12416589989)) (node (lf 13490495625) (lf 1117024657037197370) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 104465953816588) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 909835989131280454) (lf 3288604689)) (node (lf 62126769446929) (lf 123153758814236) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353681) (lf 119855223881814) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293453) (lf 7674638249566820237332) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 1035951068658057312) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 8264961099116549947444) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 7453151213295266594824) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 882806692101259286) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453079184) (lf 105557411708952) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6644359235) (lf 8855301946572114755638) (lf 6644359235) (lf 6644359235)) (node (lf 1892581) (lf 882809989696618504) (lf 1892581) (lf 1892581)) (node (lf 3342703) (lf 7453250305681208459296) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 7453376406470775062560) (lf 155659)) (node (lf 55528357404707) (lf 1026930672914726936) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613957) (lf 8855464076158700388406) (lf 1613957) (lf 1613957)) (node (lf 15973761194) (lf 6493920523659648335884) (lf 15973761194) (lf 15973761194))) (node (node (lf 106507) (lf 123154631229468) (lf 7674737340853250474026) (lf 106507)) (node (lf 26941055131661) (lf 100064014286876) (lf 26941055131661) (lf 26941055131661)) (node (lf 13960298692) (lf 9150566950839874437184) (lf 13960298692) (lf 13960298692)) (node (lf 25233924214) (lf 7674521155976508391444) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422740499) (lf 136348502523962) (lf 3422740499) (lf 3422740499)) (node (lf 3557187603) (lf 8043600165833586163756) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 8855464095949909688410) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 8191291198819703324692) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 136347898544135) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 864790092957876276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024067) (lf 7305604282303086018568) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 6051252716781923729434) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 9059926040) (lf 891813892295540772) (lf 1597579)) (node (lf 15369412773) (lf 1035951066443415576) (lf 15369412773) (lf 15369412773)) (node (lf 127007083520195) (lf 1116998268757737530) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175194287) (lf 7453160222693544607756) (lf 16175194287) (lf 16175194287))) (node (node (lf 253969) (lf 810742500255236140) (lf 7453376415266868084784) (lf 253969)) (node (lf 103915460010125) (lf 1080969471201902620) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 1026930672914841672) (lf 14027448523) (lf 14027448523)) (node (lf 17248952513) (lf 855771900062990356) (lf 17248952513) (lf 17248952513))) (node (node (lf 29139004497941) (lf 1008916277022687304) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995749) (lf 8265006130714777223212) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245001371) (lf 1035953267077333092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 8191075027137100775446) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 8455946264) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 8855419039062914973748) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789605) (lf 7453223270889304653832) (lf 15369789605) (lf 15369789605)) (node (lf 3342673) (lf 7453250302382673575962) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 123151744958475) (lf 7453277330577507614758) (lf 9463472261)) (node (lf 15503581351) (lf 864785690750451740) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614661) (lf 1026943867054456890) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153054011731607728) (lf 7674566187574735667212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1433759) (lf 981883684142137396) (lf 1071964475802632260) (lf 1433759)) (node (lf 11745452199) (lf 136347495612444) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 8486529204579442917448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3547567) (lf 7231871355800711905300) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546404981246148614) (lf 9060728918) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1396180759362289686) (lf 1008900882987483180) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 52232909938767) (lf 7305541231908302716936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 8191102048734865047574) (lf 3375413) (lf 3375413))) (node (node (lf 35736342700049) (lf 1116991671687872536) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197630113) (lf 1116991672091082804) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040911015) (lf 828759097586614280) (lf 16040911015) (lf 16040911015)) (node (lf 3391845) (lf 8781559990880253329434) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 100064618266652) (lf 7674737338654227218470) (lf 1122439)) (node (lf 1515685) (lf 1008905279020367900) (lf 1515685) (lf 1515685)) (node (lf 1646729) (lf 8043681241621995257920) (lf 1646729) (lf 1646729)) (node (lf 8121147495) (lf 936849886958714892) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1008906381418037302) (lf 999910180702109770) (lf 10805715085)) (node (lf 11879702701) (lf 125352782102556) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 1117015860944044118) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 891813891221798932) (lf 3244303) (lf 3244303))) (node (node (lf 1261025489527668744) (lf 1117015861950873696) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076626847213796245654) (lf 819754096684089396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223393) (lf 5682272789415183171592) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 999900282413105174) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 123151745237016) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8412616117599299239990) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 999903580008464392) (lf 2040039) (lf 2040039)) (node (lf 3457393) (lf 7453277327278972731424) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 8191264183819008819232) (lf 548883)) (node (lf 55528894275589) (lf 119852807929880) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 9150620988537844842550) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 126450682527755) (lf 8191291210914331230250) (lf 1155211)) (node (lf 1351106279510458380) (lf 119852807700508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13960249484) (lf 1008911878103760960) (lf 13960249484) (lf 13960249484)) (node (lf 2105593) (lf 6272586620770541846548) (lf 2105593) (lf 2105593))) (node (node (lf 10403094675) (lf 8456192011) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8855256905078282829868) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1035947769519194202) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3391773) (lf 7231817313704694988822) (lf 3391773) (lf 3391773))) (node (node (lf 1946378253) (lf 98959536390168) (lf 1946378253) (lf 1946378253)) (node (lf 105565801316524) (lf 8412616116499787612212) (lf 105565801316524) (lf 105565801316524)) (node (lf 15369789603) (lf 6493974564656153624584) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 828750302701420570) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 94567328481304) (lf 909831589339938852) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1035953265466703896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1008916274136809530) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 5903651734897633214476) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 981879286095626284) (lf 8781560002974881234992) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 981894675969933340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 109959619199048) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 7674566191972782178324) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 1080973870792310856) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 864785694911365164) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410617757850) (lf 1080990362862747750) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 7231862349700968775702) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 1080958476085461016) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 8486511179185817124916) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365639) (lf 855775197792616456) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490135) (lf 104465953931290) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 126452897726488) (lf 882806693175001126) (lf 10000375941)) (node (lf 12416508069) (lf 1008900880973791260) (lf 12416508069) (lf 12416508069)) (node (lf 14027399367) (lf 123153758814266) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 7305658327697637818380) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 1026919677798285323) (lf 1071965575314260038) (lf 1187857)) (node (lf 16040452263) (lf 1035947767908483100) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 9150666034429723279432) (lf 14027448521) (lf 14027448521)) (node (lf 3227913) (lf 8191102047635353419796) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 1035947770391609434) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 9150620983040286703660) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 5903624711100845686792) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 7453250300183650320406) (lf 3506485) (lf 3506485))) (node (node (lf 87046200935750735069642768) (lf 100061329932312) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602263833815416992) (lf 1008906378532044854) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526599) (lf 7674638242969750470664) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539301) (lf 7453223284083444187168) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 9328607260) (lf 828759099868315690) (lf 1122313)) (node (lf 1450121) (lf 1116991671687872540) (lf 1450121) (lf 1450121)) (node (lf 1486237360290619402) (lf 9150485886046581620800) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8523800663) (lf 7453367388276404027404) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 100064618856502) (lf 8191246189211708604484) (lf 11879456905)) (node (lf 11879686289) (lf 131949851967516) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 1117018059967332438) (lf 1728707) (lf 1728707)) (node (lf 3178773) (lf 891817189756682260) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 123153758814219) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1008905279020417076) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 6272568599774962565128) (lf 15101321377) (lf 15101321377)) (node (lf 3440961) (lf 909831588400414742) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 136347495383064) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 900819989488533558) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 7674737322161552801800) (lf 2040037) (lf 2040037)) (node (lf 3424627) (lf 882806692772347936) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 9059893259) (lf 7305658340891777351716) (lf 1138821)) (node (lf 11611185315) (lf 136347495612440) (lf 11611185315) (lf 11611185315)) (node (lf 47834057990211) (lf 1116992771602710582) (lf 47834057990211) (lf 47834057990211)) (node (lf 69826572574799) (lf 8781316788803793485836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 131950724382748) (lf 909828291610361904) (lf 1155085)) (node (lf 103915728511147) (lf 136347495383068) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 8855473088855513284672) (lf 6376005711) (lf 6376005711)) (node (lf 2097340) (lf 7305604288900155785236) (lf 2097340) (lf 2097340))) (node (node (lf 12013723795) (lf 1008911876090232843) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 981879282807029804) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 8486529217773582450784) (lf 2040033) (lf 2040033)) (node (lf 3277089) (lf 6051252714582900473878) (lf 3277089) (lf 3277089))) (node (node (lf 10477894764999764770828) (lf 109955994845208) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105565935550638) (lf 981883680853770292) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859779) (lf 7305631303900850290696) (lf 1859779) (lf 1859779)) (node (lf 3260747) (lf 828752501724708890) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 9328607256) (lf 8191291207615796346916) (lf 2483101701)) (node (lf 56628540203047) (lf 1117019159478976536) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 1117002666804314170) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657386792661942320) (lf 855768600991186956) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 111063426596938) (lf 1433745)) (node (lf 3288719399) (lf 1080973869248479260) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8855419050058031251528) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 6493992585651732906004) (lf 3252619) (lf 3252619))) (node (node (lf 30238247673875) (lf 119856096297046) (lf 30238247673875) (lf 30238247673875)) (node (lf 846777897163571348) (lf 9150485875051465343020) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 191321466421276) (lf 5534653800828964536328) (lf 191321466421276) (lf 191321466421276)) (node (lf 3391789) (lf 6272640665065582018582) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 864790088797028376) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 8855464075059188760628) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219142) (lf 7674593206973476683784) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195229) (lf 999900282681540634) (lf 3195229) (lf 3195229)))) (node (node (node (lf 13221666949) (lf 9060728856) (lf 999900283486847014) (lf 13221666949)) (node (lf 1450151) (lf 1116987273641295900) (lf 1450151) (lf 1450151)) (node (lf 13490512009) (lf 125352782102586) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 828759097855049740) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 1116991672963498036) (lf 1071978769453793374) (lf 5435957261)) (node (lf 62125695688749) (lf 1026943867054456860) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027399313) (lf 1026940568519524438) (lf 14027399313) (lf 14027399313)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 119855828156506) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 7084369478396991160372) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373598) (lf 828743704423596040) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424567) (lf 7305703369191469744150) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454609) (lf 1035927976698888216) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570601027) (lf 8043645207327418089526) (lf 5570601027) (lf 5570601027)) (node (lf 131407143297191) (lf 909828288926007304) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 7305658338692754096160) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760533807327459983364) (lf 9060401180) (lf 104465954062378) (lf 79791760533807327459983364)) (node (lf 32438613270563) (lf 900819985864507420) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698504387) (lf 1026926274868330560) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 119852807700491) (lf 8781650092559614853200) (lf 14027202705)) (node (lf 12953460881) (lf 7379508371979579588652) (lf 12953460881) (lf 12953460881)) (node (lf 1728709) (lf 1117024657037197398) (lf 1728709) (lf 1728709)) (node (lf 3211543) (lf 7453367392674450538516) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 98964502691892) (lf 16711622839) (lf 16711622839)) (node (lf 15101206689) (lf 7231799291609604079624) (lf 15101206689) (lf 15101206689)) (node (lf 3178821) (lf 7674728322658879438870) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 981890277923356696) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715013) (lf 8412697182392592056374) (lf 55530236715013) (lf 55530236715013)) (node (lf 1974473) (lf 8781559980984648679432) (lf 1974473) (lf 1974473)) (node (lf 3408249) (lf 999900283084193824) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 7305793446681575456800) (lf 286725)) (node (lf 8338730055520019054755) (lf 1116998268757737496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646789) (lf 8855446061760190873654) (lf 1646789) (lf 1646789)) (node (lf 16040681643) (lf 6051198665889813790732) (lf 16040681643) (lf 16040681643))) (node (node (lf 13490069641) (lf 119856096296988) (lf 909831589742592042) (lf 13490069641)) (node (lf 783720904639398026) (lf 1035927976698888220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027415693) (lf 8265123235300205346880) (lf 14027415693) (lf 14027415693)) (node (lf 2039929) (lf 7231799298206673846292) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 123154631229498) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 810742499382820908) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 8855446081551400173658) (lf 52232641470487) (lf 52232641470487)) (node (lf 3408153) (lf 8191246162823429537812) (lf 3408153) (lf 3408153))) (node (node (lf 119857170497674) (lf 126452897923174) (lf 119857170497674) (lf 119857170497674)) (node (lf 172627285393450) (lf 8412580087702768582708) (lf 172627285393450) (lf 172627285393450)) (node (lf 6913040483) (lf 8781325793804024987656) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 131950455947275) (lf 7453277329477995986980) (lf 1335431)) (node (lf 11611185285) (lf 1117012562409111576) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 1026926274868150330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584177088541343790) (lf 6493929530858903093260) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 11611021453) (lf 9060728860) (lf 7453367408067613327408) (lf 11611021453)) (node (lf 103915728511141) (lf 1008911876090232860) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1116998269160849472) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 6272613642368306118676) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 109956934729739) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 1116987273641410604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586587) (lf 1080987064327864416) (lf 6107586587) (lf 6107586587)) (node (lf 3211559) (lf 7305631311597431685142) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 126450682527768) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 8265123228703135580212) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 6272631650169745866760) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244369) (lf 7453232287984164061210) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 119855827861528) (lf 8191120071929467584550) (lf 2483200005)) (node (lf 12282290339) (lf 810742494416699420) (lf 12282290339) (lf 12282290339)) (node (lf 1477220814650114056) (lf 1008926169741606970) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17248952529) (lf 855771899526119436) (lf 17248952529) (lf 17248952529))) (node (node (lf 1302663) (lf 900818890849321012) (lf 909834889216999492) (lf 1302663)) (node (lf 11879702699) (lf 125351037157404) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 8855446071655795523656) (lf 62128917192783) (lf 62128917192783)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 131950455947350) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 8412724198492798189612) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001999) (lf 6272523563778688778248) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244337) (lf 7305658333195195957270) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 1026919677798285336) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 1035926878798266420) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007335) (lf 7305676339897124077576) (lf 15504007335) (lf 15504007335)) (node (lf 3490145) (lf 7674737332057157451802) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 98959536390155) (lf 7674728331454972461094) (lf 188423)) (node (lf 11879620745) (lf 900818886352863260) (lf 11879620745) (lf 11879620745)) (node (lf 1712329) (lf 131949851967546) (lf 1712329) (lf 1712329)) (node (lf 135255098540210) (lf 882806691430170636) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 100064618528822) (lf 936857586895552582) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 1035953265466703900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609906933904) (lf 1026943867054456918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326221) (lf 8781442893991406600212) (lf 3326221) (lf 3326221))) (node (node (lf 1261025489527685140) (lf 1035951066443415563) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 8412535051706494795828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338129) (lf 7674512142180183867400) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 891813891356016662) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453079184) (lf 109955995090968) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 9150449851752004452406) (lf 13356277955) (lf 13356277955)) (node (lf 16712081639) (lf 891817188951375880) (lf 16712081639) (lf 16712081639)) (node (lf 3375473) (lf 828759099197227040) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 7674737335355692335136) (lf 286731)) (node (lf 55528894275619) (lf 1035937872303685656) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543813) (lf 9150611981338590085174) (lf 15369543813) (lf 15369543813)) (node (lf 15973564586) (lf 828743704692031500) (lf 15973564586) (lf 15973564586))) (node (node (lf 221195) (lf 125353386082332) (lf 7674755355251759988778) (lf 221195)) (node (lf 24741897609229) (lf 105557411708956) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362766885004) (lf 981890280339488832) (lf 114362766885004) (lf 114362766885004)) (node (lf 3080313) (lf 8191029990041315360788) (lf 3080313) (lf 3080313))) (node (node (lf 5570224147) (lf 136347495383051) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 9150612001129799385178) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195163) (lf 5903651740395191353366) (lf 3195163) (lf 3195163))) (node (node (lf 2214830107) (lf 136348502573176) (lf 2214830107) (lf 2214830107)) (node (lf 12953559221) (lf 900818887292551220) (lf 12953559221) (lf 12953559221)) (node (lf 6913024035) (lf 7453178234893030866952) (lf 6913024035) (lf 6913024035)) (node (lf 3293511) (lf 6125039693076896153626) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 1879244811) (lf 909828290805055524) (lf 1335443)) (node (lf 15369281669) (lf 1080987063388209176) (lf 15369281669) (lf 15369281669)) (node (lf 127007486173379) (lf 105561572507706) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 7674521151578461880332) (lf 16040911055) (lf 16040911055))) (node (node (lf 385041) (lf 819749699509993516) (lf 7674737344151785357360) (lf 385041)) (node (lf 846773498580123812) (lf 1116998268757737500) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 1035937872303800392) (lf 14027448519) (lf 14027448519)) (node (lf 17248821441) (lf 7231844334202947633172) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465157) (lf 1026930675263766600) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996995733) (lf 8486367059599694495788) (lf 103915996995733) (lf 103915996995733)) (node (lf 122060489244874) (lf 9150666049822886068324) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326247) (lf 6125057705276382412822) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 94561892663320) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421881) (lf 9150566944242804670516) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369543845) (lf 6272640657369000624136) (lf 15369543845) (lf 15369543845)) (node (lf 3162451) (lf 8191120065332397817882) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000343173) (lf 123154631229464) (lf 7674638259462424887334) (lf 10000343173)) (node (lf 15503646887) (lf 900814488306286620) (lf 15503646887) (lf 15503646887)) (node (lf 13490512069) (lf 1035951066443415610) (lf 13490512069) (lf 13490512069)) (node (lf 974947) (lf 8191075021639542636556) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1008905279020367879) (lf 909835988728627270) (lf 1695903)) (node (lf 12819226795) (lf 8456421404) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540187664) (lf 9150611991234194735176) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3383707) (lf 7305658332095684329492) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279848181766) (lf 1008926169741606923) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 9150611975841031946284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 7453115184498247565320) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 6494019608349008805910) (lf 3391797) (lf 3391797))) (node (node (lf 53328528744465) (lf 98964502642712) (lf 53328528744465) (lf 53328528744465)) (node (lf 7121298999747529801888) (lf 864791188308705334) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16577781959) (lf 7231916385199915925512) (lf 16577781959) (lf 16577781959)) (node (lf 3424613) (lf 828752502127362080) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 100064886702108) (lf 8781541983078813581350) (lf 1237127)) (node (lf 1351817) (lf 1026919677798285340) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 999900281742016524) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 999913479236993104) (lf 11879456909)) (node (lf 12953460911) (lf 1117019159478976540) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 123153758814294) (lf 5839151123) (lf 5839151123)) (node (lf 3260687) (lf 909828289731313684) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 864790088797077556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 5903633718300100444168) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 1071957876451164182) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 125351036928024) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8486403093894271664182) (lf 13624729795) (lf 13624729795)) (node (lf 1892553) (lf 7305793433487435923464) (lf 1892553) (lf 1892553)) (node (lf 3482023) (lf 7674638256163890004000) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 8781559994178788212768) (lf 548899)) (node (lf 10773132750418740527108) (lf 123151745466392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47834058006599) (lf 1035927978309894198) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574823) (lf 7453151215494289850380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269899) (lf 126453166161948) (lf 104465954111536) (lf 1269899)) (node (lf 1351104630041640972) (lf 123151745237020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 8486529200181396406336) (lf 1695823) (lf 1695823)) (node (lf 17249018041) (lf 6493947549655459119124) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013707411) (lf 900825487650652224) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 819749698637578284) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 9150666044325327929434) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178785) (lf 7305604289999667413014) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 100059182235672) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 8486403092794760036404) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892579) (lf 828750301493461000) (lf 1892579) (lf 1892579)) (node (lf 3162443) (lf 855771900465643546) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 98965106622488) (lf 7674728330355460833316) (lf 1089541)) (node (lf 1368103) (lf 1080989262411497496) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 1026930672914726970) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856716849) (lf 6051225687487578062860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 1008900880973791243) (lf 8191291214212866113584) (lf 1187979)) (node (lf 846773498580074636) (lf 1008916274136809500) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 8265123239698251857992) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 8191075026037589147668) (lf 3195139) (lf 3195139))) (node (node (lf 12147925125) (lf 1117002667811340360) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 900814489246040108) (lf 101716973625493) (lf 101716973625493)) (node (lf 794715) (lf 1117019159881777254) (lf 794715) (lf 794715)) (node (lf 3260715) (lf 7453223278585886048278) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 1116987273641295896) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8855446060660679245876) (lf 106115691389089) (lf 106115691389089)) (node (lf 56631493189671) (lf 7231871349203642138632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 891813891624452122) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 131950455947288) (lf 891813892429758502) (lf 11074117765)) (node (lf 11208532105) (lf 1026915279751708700) (lf 11208532105) (lf 11208532105)) (node (lf 14027399367) (lf 1035953265466703930) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 1080962875944468532) (lf 936859785516154954) (lf 1140957193)) (node (lf 16040583343) (lf 1080983764853276700) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 1080973870188331080) (lf 15101206735) (lf 15101206735)) (node (lf 3260681) (lf 8781397857995132813332) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 1080983766665396314) (lf 86871553228934) (lf 86871553228934)) (node (lf 135802505339063) (lf 1035922480751755308) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195679) (lf 6051198663690790535176) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 7674611229068567592982) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 981884780365135896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 1026920777309962294) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 104465953783816) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359079) (lf 7674584212968361459744) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40133852209157) (lf 105562176487452) (lf 7305703380186586021930) (lf 40133852209157)) (node (lf 1515657) (lf 98964502642716) (lf 1515657) (lf 1515657)) (node (lf 12175256455500754599946) (lf 900825487046672448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 109960223064122) (lf 8191291225207982391364) (lf 14026940553)) (node (lf 16174686381) (lf 136347898544156) (lf 16174686381) (lf 16174686381)) (node (lf 1728659) (lf 125352782102614) (lf 1728659) (lf 1728659)) (node (lf 3195157) (lf 909831588266197012) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 123154631475296) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 1026919677798334516) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345490641) (lf 6493929528659879837704) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 999903580947988502) (lf 3473729) (lf 3473729))) (node (node (lf 6644097059) (lf 8456192024) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 1116992771199778870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876169) (lf 8191246156226359771144) (lf 1876169) (lf 1876169)) (node (lf 3506547) (lf 891813892027105312) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 109960223064075) (lf 7453232293481722200100) (lf 1204357)) (node (lf 12148056227) (lf 8456421400) (lf 12148056227) (lf 12148056227)) (node (lf 56630151012419) (lf 900825483422728250) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826572574767) (lf 5682272791614206427148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 80999653353768227677749252) (lf 136347495137287) (lf 936849889374634032) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8456192028) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 9150620994035402981440) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640414) (lf 7453178241490100633620) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161207443) (lf 1116998269764829248) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1008900880973905964) (lf 1482805) (lf 1482805)) (node (lf 2040009) (lf 8855464099248444571744) (lf 2040009) (lf 2040009)) (node (lf 3195173) (lf 6125039690877872898070) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 5771591704) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 1008905279020646452) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859747) (lf 7453205256490795139080) (lf 1859747) (lf 1859747)) (node (lf 3293515) (lf 7305649328194964455450) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 109960223064088) (lf 828755801064947750) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 126452293746712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 109959619084346) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723467824) (lf 7305604284502109274124) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695889) (lf 98959939239947) (lf 114361961480272) (lf 1695889)) (node (lf 7449485359) (lf 1117002666804314140) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 9150566955237920948296) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 828752501322055700) (lf 3285391) (lf 3285391))) (node (node (lf 47830433718291) (lf 123154362794070) (lf 47830433718291) (lf 47830433718291)) (node (lf 828761849185206420) (lf 1026915279752052780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 5682227753418909384712) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 6494001593950499291158) (lf 3440941) (lf 3440941))) (node (node (lf 14966841503) (lf 900818886352863256) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 9150611980239078457396) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219110) (lf 8191102041038283653128) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244383) (lf 909831588668850202) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221798021) (lf 94567060045852) (lf 1071957877524906022) (lf 13221798021)) (node (lf 12416508041) (lf 94566456066076) (lf 12416508041) (lf 12416508041)) (node (lf 14027399365) (lf 1080990361923141690) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 7231916387398939181068) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 98965107228724) (lf 891820491110137924) (lf 2214731785)) (node (lf 62126769446959) (lf 1035951066443415580) (lf 62126769446959) (lf 62126769446959)) (node (lf 16175079633) (lf 1035947767908483158) (lf 16175079633) (lf 16175079633)) (node (lf 3195149) (lf 7231916391796985692180) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 119855223881739) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 7379517383576880857140) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 855765302187819016) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506487) (lf 7453277321781414592534) (lf 3506487) (lf 3506487))) (node (node (lf 105563922088080) (lf 1080963973643681816) (lf 105563922088080) (lf 105563922088080)) (node (lf 6644342851) (lf 8265006136212335362102) (lf 6644342851) (lf 6644342851)) (node (lf 9076870067985174806694) (lf 936849886690279432) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162479) (lf 7453232291282698944544) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205138888510980100) (lf 5771591691) (lf 891813892698193962) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 100061329932316) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663171) (lf 1035933474257289280) (lf 1663171) (lf 1663171)) (node (lf 16712130791) (lf 6051207677487115059220) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 119856096297018) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174817457) (lf 8043591158634331406380) (lf 16174817457) (lf 16174817457)) (node (lf 1728661) (lf 131949851967574) (lf 1728661) (lf 1728661)) (node (lf 3227927) (lf 8191237155624174780436) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 125353654730852) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 7379562419573154644020) (lf 12953526453) (lf 12953526453)) (node (lf 17248821409) (lf 7305586267904576503816) (lf 17248821409) (lf 17248821409)) (node (lf 3195205) (lf 8191237156723686408214) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 1008911876090232856) (lf 15235063971) (lf 15235063971)) (node (lf 1459205866317692932) (lf 8855419040162426601526) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2040009) (lf 8191291192222633558024) (lf 2040009) (lf 2040009)) (node (lf 3424633) (lf 1071957877122252832) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p33156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c21b447187c202d423886eaa503025404d8490a46f48dc0ec527f87c211da8e2d1c5016946661609198a4fb03f493e479990161e6293ec099058e034a93dc065016a1ba440486d100fe001c8cf447190161e6423852718aca13328e3c0b5238e052a3c5c0b50dd21bb440487f90da21e2c9388424a4f30d841d252778f46133293ac443099949ce31b84cea4e3002403f526f868a0e92936c039014549ae9038734a4d30bac8a19198a4cb126403283e124c9499e03292658882109a379c6f30169498e05a86e910121b4403f526180ca058c0a5511f8ad6447a92fc8090f46133a92ed2070f4d496e37480b4a327464c175519fa33e09023f9c80d0fe61962917d22f0e594956032925488630f9c218525981be495e0328082a4ab00f403d525382c6037c15e91a8a4a301948dd51d38ad6134a8d4c06523a61f04396823f0026001c8d451d380ca1b6438191d2a38b4714121524fa3921c4235fc019016a1afc35b524d8f821ce2925c35522e54926089924780de06f40ab47818ff21e02922c11324251e463b78790a3cf479c05a52438dd602d288fc0b509a6447c3745241a45a0eb291fd20903a548f690386e0a4770b241d0523990261d964068764a46f472438d52358fc21cda919c7ad0ede1b9a918c739245f1f04372522d8ffe1dd2361c6c30f5948ae3e086c0a2e70ed41ce47b7901a1eda3b1d1730ec51ffe40087fe8de31bc405a48198f6a1f2440c522982be0c928a0c30906491cc6398914105cd45e61d491790ec5489e8c18322a44b137c32652238cea1524351522186120c8a90fc1b7074948763ab877b100e442a90dc66b23f148661878388a42f03b488846cf86120e243678762a42b12cc06951e581d64792909c06f03760d540aa5211876e03cc0ef520186124802907c27f016a1afc399520d90121cc2905c7f90e51482638d92078ff21b528fac06923e948160b181d2a407019c05a91c702a148061919169071147fe4088762a3fb023414880a2a3f7033c1d251f9a3061a2a8e7c733239e0ba28fbc04f226d47d601d807a8dbf202c36f5195a32a0ba28f9c6e90e6202d40bb8280a3e3443c3e551db812201a40f991db04fe47be39391ed90161cca8e2d1c50e5147ae03491daa3d306840c680b50142479e37488090db9479604a804d0155470652c8a7104222b9a362c7910d8702d436286f28d6b1c9439686b50d861b443c791c0a3c71bb405a51c1a38201fa8f0c7f90f15477e39291daa3bb12dc2b151db83e609028ecc3e10a1a10aa8ebc0fb23ab15f40f351d380f600140a451d18dbe473e4058744a39b026c8e5c4ad01a5470e8e180b4a3931fe437f51c78dfe47163fc86eca3871bbc89981488e931b0c3a451c18012109a888c095222146fe40486fa8d7b019c35e51bd80ce00f406f8163237701ec8c8c0b523221b428dcc7e10e2546de1a2839ca34b469439251b5834e05228d9c8090e491e76405870e8f0f20243c346bf90161baa35cc17b0e1e1c4c35c86bf0dd61e7405a800b08e146c60d882c907760e828d7c7130fc21e728d6c71703a9061604b8184a35706c41db83a08d7b042c05a86e90dd61bb435a86b90d7a1c5c38786ff03aa05ec2a0814a8e57044c0aa47018e021f8439551a9829201ec8d3c6fb234b202436851a390161bda8d0c6c30e59467e39680b50d861bc28cec35523370edc1ce4189812e06228ccc1f3047d062608d8188a32f0b9c8cac0b523271d0c8c8c8090dd1444602a80aa8fdb02ec05e83a48d931b243f64761812e06221cfc66b22210e761cf80cd07391b363668760a2d345a43b1518f901e45da8c6c66b2312203e367880ea31719b434451898cd61a8a8b2d1650ec5461e18491858d1a0c948c1c7fd0e9f20343a746c78ffe1b1c3ba83a88f671ecc367c6cf0ff61a328c0c6790836144a8bfc315067945b60df916d074145f60938324a2f719ac34651798d9e1dc28bbc6770d4545d60e883aaa2e71b3c3b883aaa2e30eac1a6916f8ee21d664088758a2db03442b047518ea20eac3638774a2d7203c8b4c8110e99459e18383248feb05141a647098fea1962365c6cb0e11459640887faa2c71b1c3ae834ca2c320443d9515f90021d428aec1450a29456e1678286a2b3102c246477d87fe00643be88090d65455e240848ca2ab1a7c31c9153901e20443f347c58ffe20043e251518cee0d2a8a7c1fb05420a1a8a6c331022e04e28a5c37f22930e3c19d5147822604e28a2c2e922871c948a0c8090e8544fe05d80bf0abd44f61c8869ca27702fc06781e0a27301cc218513780da03cc04451358f1a44ce3f087008b8b17142e78666a2630314065803483ff07f40ff8666a25f01cc25a8430a25b0cdc09c512b897e034a894c1b30ab5449e24c84d0a24b03cc891c06d08ca02220f4c0b9018e07920f1c1e90176078a890c5790962139a88fc8090f45447616586328b03160434e45778aee1a7288dc1b303be078488cc6af0d3915762578073089a0f9c21945598aba033c2ac5117836615e4258855e88c301b407b8461011111662578459086108061008286a22b1a2c2d391138ffa1f3640687cca2231a2c35087fb221f2044407510d8cde1a320c1c1230305442e338868ca21313d427b8034a20f1a343288322a20b0c3c1c3510384020b34128510185c20a4a87fc41b0889) (ReplayFast.packedGroup 6 0x15f4848849d211d0d6e02a872486a3418415e83d300d2020c1a2809103e647646f48fbf200603843f081a123ea46647ba8ef70e4e46848f686f104fe0a2c81a811300aa025492390ed094e439485e811300de0d6c1a884ff0cce07fc1f98034a3b307cc15e834501da466439391ed255209fa8e9c0570155471639a836fa41608fa1b3c3670cbe0dba35ec1a90d791ae604986b88e630aec39851bd811a497a8cfc069233d204603491c48d9f19c436746fb81d21bea406c4a1250d202e15e92688d6b01ac35a4809834646f2400c0e324e91fe624e91d28fef024c93f47f1894647623f7c1a325351f96039928e8fc7068c93047e18346494a3efc49b24cd1f76046926c8fb70b048ed407f80ca01fa03dc06500f50206032808080fb019403e423f80d208fa051c08d014509fe048827e82f7023c0bd417d811e05f2213c06b084d027e046809e88e7024c239442580d61092215c06b085510a60358428848b01a4122424380d2090a0a8c06702a1052e033814a829b019c0a6414f80ce053a0a4c067029111d604984748143023405040a5811a0292140c091050111de04984768e13200438447d790021f6a3aec8010eb91f3e40087ce8e7b203439e4715901a1c52278c7f909e11aee3fc86ba8e431fe439046f98ff21be2360c8090d811f26404925a8d672024359479790121f7a3bdc8090f2d1de63bd87788edb1dec3b647578ef61d5a385c77b0e151f1e3e487c68f731f243dc47b58f921ed23cac7c90f291f463f787dc8f271fbc3c947c38fde1f423d8c8110f611f0640887d68edf1dbc3f247bd8ede1f0a3d6c76f0f591e163b787848f771f043f147238f821c8a38ec7e10e391ebe40587ae8d6f202c35b477f90161dfa38fc80b0e3d19663fb86588f631fc432c453d8f7614f23d7c7bd0a7913c63d884f08d831ebc27840198d82006235dc6bb00311ade35b80188d671acc00c523f81be019491f52b780ca068407081650076062c91f519980d246628dac10b00ce46d2941c4af250548460d89210a2b702648ad514d80b645328a7c099229d11660398458a24303ec890425180e20942143c099050d080604c8200886701cc219415d80de0572044c06d011102ae04a80aa82af01bc0ab4183812e060a0c0c0970301061e04b8186886b01cc21a443780e610da897c3ef225d44960299124a20701c4881521585ae4852041c08320c2428c39990031f7e0f4c6f491f5255a3bda398c73104fd47d6072810502ca062c01d91f4a47f48fc03d52b581c200ec08291f4a56735940c88d4ea56306bc395c06f0e554abe2ce8034a55b044c0acc06f02b142262809088a53b1ac434e5293807648d607091f5a3ea1bde369880b0dee04c23a0c7ef0e8147ce07091f4a3bf09b47d0512d87961a72392c0ed012a02ac0ef872522370e4415750e183c215340ef4733835e056e037815a8e4b03b404a80ab03c2077c156911882ab01bc0d781548e1f0e4c15746ff8dfe06340c58e168dff392c0c88eb28ddb09fc399880b0e8a0b9c375c3a703bd1b56146828b1ca11536357913c8107020c1e9c277217909061359058816b09dc82c408387a641848518fbf210e37a47ba8069057a023c85e81f301c2069c041816302c2400c77b80ed2525020e05a810b034e03840f9808f057a01a41208ef70a9a020c801454d81da4444144827f0a9a43b40d9911b0722077a21cc53703a9090608580e103e6023c15e8069007647d436888090d661c948f980190482125c1eb841f21ca01cc21840b5834e03840f9808f057a01a4896900302c61bfc0c58ef7010710e48ed827f0b661cd439987f910161b54375874500f6020c05a82e9007e106494e443982c603840f982bd00d20254144828b206a015c05580b9017e03c419b90eb0e1e1fe437680b509364394870843180d210c421c86d10b6620248ef50e180661ca68ac8234886301ec041803f087610c4870470f82c601a436a87290106090421d84410b6610dc87246ff82c6042c0d3808f00d205ec388870f0ff2202c36a86ff0e521bac38c807b0106498412080b503aa00fc20b85b3098648d2896c1a701c207cc04782bd00d203b489681611dee4a4e88892a7051243b413f873310161bac3a2929305ce43ac1d392ab8afa078a896c10b034e03840f9808f057a01a495591db04fe16cc39a87330ff2202c36a86ff0dd647d492a807b0106052c05a8ef7206a00dc21d8417092e44b48728025006210ca955c0ed25530254144828b206a015c055454d8e6a1ccc3fc880b0dfe1bac2a6814aa54f06cc2ba81e0a54b0f5c20f85b3092e4a8e85692a180e610e294fc1b30ac515362a680b487a741848518fbf210e37a473982bd011e07cc0708039051a0f4c13f529d898a48d687090e50aba43aa915c5750366158239cc0bf0ac11c4e91a871287a71ce43e086e501450f3e1e9869b079d1e863b787a08e1b2024386472d803248ac396529b8206057c0a45299812e06e49465297835e034a230c05308c1464e05a863723254a560348240a52703a424e80b48ddf1bbc05a529188ca12328f4c0d923d14a3e07e84af01a54a3607e928b8962034a92fd1e701450bc617880d28df7110493946f58df6202437a81308dd302d492f86e8a5131e1c368528780ca024c3629264a50b15f4273526980ca49a2941c07108ae)) (q (ReplayFast.packedGroup 6 0x1bac0b281631d1540e60d080e503e601a4948924520724b1e0b18f89258e4b261368f36a58f0aec048828b007a09fc8e7873523da481c92184c500fd40e60f9806904da4acc0d080e52072428c95ec2bb012209fc8e7873523da481c92184c524ad4a46762816502c64af47454ec584da1bae95986eb03163b12927c0830daa3e6c0d883b703bd471605a8fa6a16b127485a81bf216546b62868150a16b125c24f80d305ae42d27efc7c9235936b624e8dad037e42426d6c497093e034c16b90928e53101c2464619809a02242348fde87731b5405a80830e520ee405e80bb017e03ac0788df901ca06840f980690576024430c86f1234249bc11f4619893a37ec2b184ff0a690ee604180b50daa1ca413b805501ca06840f98069057602441dc86f1249a4b121dcc2bb0c3236b402a81f301560ee414483452389186624b81f305161f6c8e785b30c6a186239bc1bf24a5151e0ea925f0e35150e2a385430296493c0bd41d38342074a313c7bb0c4d074e39b871d03a51ca639480bb01d63594948815f24ea3602948c0bb017a0e948e9c34506aa1c046c0472983e60aec394929104fe0a2414591d304d63b140af92bd1e6d4a460f982bb0e6a482c11f834504ee35940af92871b011ca60f982bb0e5209fc144828b23ca474e8e98daca35718442c8859f04693f7e026929101111ca60f982bb0e6a482c11f834501ca068439b871d0e5235940c581d383a60e9c1ce472983e60aec39a920b047e0d140728fdf07391bb61f392a08dab02d40f982bb0daa038439486ed258e392a376c7290daa02d404186ed017a03840f982bb235639ac963c28d04fe493437287dca57f06c41d051b780f600e47354e7b83e646cc6ddc23f0e630d141cd46ed8e521b5405a80830e6206c407081f305761bb473581b103e601a404883b7248a079c71681a70afa15d473c8dbb1cf5466e2d992a11ced1cc604181b10e521b5405a81f30dda385c39883452332468436c91f31cd605841aa8e2c8e6302d40f986d5010606c43768729233639aa376c0e10576024414686ec8e531b5405a81f30576020c8db8729257e3acc7fc8731017a02ec1d2834523321c9c8f6827f05120a2c8388fd48e6346dc04182bb016a07cc36a8729257e3acc02a92c70e62020a963c34523321c9c8f692c584fe428e14480aa8e63015407081f3012202ac1dc82890e620abc1d3839321454afe0b08f291ff24af61aa92878376056a394d1b70daa3fe4959826d1fa90ee619b8729055a0ee434e51b78daa038405a81f30122020c0d880ed25524a1c07681b101c23bbc08292bf205e3d248db8f49257907fe0ff8234a587481c03f52b587ce10ca959c0e105760a2c93552a983620edc07681dea36f079c830c57f0d391bae375828b256a3b12375c0e103e60aec935827f1d8a1cd490391f28dab02d415d80830dd61b547258d9f051a036c8db46d58daa036c6a782771cd51b560f980690576024436a8d4f051a1f6c13f91cf0b661cd48f6924d0c6a482c372823f25520d149588d81034e490c24b86198c3237f480fc2d70c651b5613b826f05761b547359061205d1bae80f80830dd603a49598df91bba03b40d883b723a94ace076804d011203a413b92b28dd7020c0d880b50dd60d6c6b28105257e36b41368ddca5830d541ce52bf83e601a415d809105160fb402387db04fe1cd4390920b0d76086410b823f0b1a0c1c33d83ab0ee61f343f983dd0b491bae04180b504de1baa95ec3bf0d394aee1d381e68dd706c413b86eb051640ba375c0ed03e6024437552b987b2109a959c46b21ad46de83091b6a553353c9598d650082027a943d21705121bae3758730a03f407c6cf51cf8576473c13f51b79faa09ac7fc501f84ee3fe27efc091074e1cc414491e49e93015c0768e57855a02aa6ddc49d23c6482c8db823e8e03466438091b48cb31ed432c4241874e0e6a05ac2411fbe039404180b51b76407c72b828d031a00e404f86e120b2481c943807b1da2058c9228f48a03f407c82c44c783b2131c175529ba40e495a947d20700f541960d0818b007648fa80fd2871da249147a4906505120a2c80f9071866e1ca602a8139015600bc0788728a0cb058c03280e503420aec048818f251e001c01f827f20ca1cd48f692070e8a490c92b82e9098a41c2947c1a101ca058c085843980f61b4436b870d0e3a10e40bd43b987720e72935c1ef007a09fc935807aa50f03940c58165020a49fe01d86f78dee01ea936c04303de48c604f923104fd497e37c813087db024414581ef0e61090604183ed1cae036c14681b124be407c9368ed10322010404f86e1240e09046dd807b02c241647a4927586aa056a936d05903620edc0ef80fb0a02123a934d1a700f5499e935807ea4bf036c14682bb20c3010c0f7827f249a1b9483051db8ef20eaa1f6d1db0106497c82c43eb87da0fac333526183521f2292fc34503620d541ad8f491da209dc6dd80e102c200ec92dc07b234e46d28edd1db20b141c62459070a4a70b5c1d151dba336020a8ecc7590e99428e34c8384a10f1c8439a4083a146020c84350eda32247ca830c195013d0d4636986df0141020e830835101060d1487651c584fe1cd49059198a1db07cc15e91c504fe0a34739435186a2428a811c16323690d461a890868e4b09b481143d38aea) (ReplayFast.packedGroup 6 0xf5c20e85b325424392821c289055249ac81a41d39f66020c82181d321113f36255849d1f9a19147e441d383a602ec07a82c907420ed46ee4dfd876a0e6a0e9c27503a61af66c0924b1bb9074e6ee83b505920b040f980912116367c84981d304fe0a2418191d3073606fc6fd86bd095612746fe86451bf1424e845818f1b3d42461aa839aa11f06840d38f289b770b040f9809100d2478c9058dbaa11706c41dd82c907360d1438050899b1e421e1388fb8a0f309d40415043a08637a2826c06f252d410e04182712179409e0d38f749fdb06848014fa780723e9a7f2c0d7007201ea7d9c08304e641627d6c2c9037e4a327afc1bf07713d560f7827f210e086278cc6331db7165c3084ec587b210921adc62b01a5020e1ad80832139398e0dd806f2429396e0ab803122711c660ea80a10dbe1c62041c35b0106420236ac039031a48fa263c4bf203d0ee616b912a816b1644308408386b63ee405a81f3057a020c146827f249a1b9406d86d5031a0292041c35b1f720d6c73586d5016a0d6c04183b91bba131c0b281631dde3da46e9c1bb1b5b044c0ab46f7a4120752263c6f7034203946d680bd017603c486b84c700f600fc28090c6898f039404882bd00d2131a6d6c6f700aa068476290a321f11bde8fa8eee87a711b404443b981d618621adc08306b60ee48268fb320f2398c04786f71fda068406c8dad1ba6422c01c83d31dc649148538f5e87a7422c1e94dad9cc641341608fb31fda063406c872504d6409a392c28f24d91bde83c8fb3011e398c1db92111ba6035c01c86f71dc649147af81a7021606c40f982c100d2078c0ef857d0aea02f405f90b1216639ec24e86d123c6467c03f86bb0b6610ec20a83d7086642b237bc3b707a605849608f5e87a70644082803901ae1bda1dcc35b010602d415e83b901ca1c947d68e4103e60a3413f8735240e0f4c74f92451e3209dc6c7803902c601ea1e9c0e5032e01041e947259b5a1c9472d8fe502ca058c76d92451ea93f9601c818d01ca3e9e1a8807a9b930c241c34725857a07cc6e480390e4937268fa8e17248a0af4072808f034238b40858423007e39d48fa85011c2d108e0b181f300d201ec36891bf23661f2435987e323d6125c1eb8423233536b66d682771b9136b60f980e5057a09dc6a7828d031a09fc92686e501491c96072818d07a70a3491843b9816a0af41ad808307723eb47208f9b03e60a3406d827f249a1b9490887dd1b1d0ee605a82bd00d20d6c04186d51cb63f9406d81b104ee37241dc83d324ea3d521e9c3b70362023c0d381611db6475c72d8039211e0f4c3e486d100fe110c84443d38362125c1e9849d0ac242421dcc2771b9200e406d82bd00f61b4c36f83b91eaa491476d8191013e0a4439243b9807201ec36883b70362023c03481a724b61f241a283b9211e03ec1e981e68773127c9299092816b3e9c05a904286b7020c13b835b209a3ecc83c8dd325523fb484583b91b5a42c285ac4af227136b684580df034236b403d86d3234642d47af92451dc604140c58130a16b023c853c10b214d36b601f8daca14f0b040f9806900f61b448d987c90d664a948f5508b82ca058c77192451ebd0ee606f81a1012a422c7af81bb248a3b8c01d80df0342023c160906500f60e9c36883b9017a39ea845c10b011e422c01e826d204d422e16081f300d201ec36891b30f921acc8f5849709360f5c2d992a29b5b122c85346478c8e1a721dcc0e3058201a403d86d11cf61f2406490b486b709dc04183b920863eb46e482bd011e03846d68edb248a3d540d3810b06b63f94392816300d207b492a803d10121b4436986b7092e46fc8d983d702964a5421085b32542422a81cc5350ac50d6e0d8835a9b5b3eb4082803b1b5a3f940c58165246936b66d6908f01e200ec7d680e1011e0af403481b1076e46747aa81a702c2496c8f983450da21f249299093095642442bcc57903c936b60708fad011e0af4034809520723f940d08165256e47cc1d386d10f9236b4838c0bd01760e8281cc0e11f5a023c15e8069012a03b46d6919d1eaa069c0b090ec9b5b36b424d807321151bae156869c83a71cd40e991c9068a46d21dcc6eb01e2471413b8083249e0ee46c790391d3e01549228f1902c6068c76243b98dd603c492780e5238a020c1dc9291248a41c40b184670d3243c414592c8a1e307cc15d827f0fb6473c39a85b30c6a1c8430085a104da3cdc01e8218a0e301540d080f11d8b428c07281f300d20aec048827f0fb61cd48f685b3240e490c03d9257092e00fc21d8419091610dc87846eb8dd603b48e282770106484c7628d8f1f92477c06a80bb017a07cc15d816523e61b4436b91b3241a39ec38e823f23d60a041d3867b061e0e243b3875d069a15b40cc81a303ad3b1637580ed242647140418ec50771131e36886d70db21f2473d871d0e920e9c2634ec5834203540f980691d8a49149638ec5256643e41449245017602f48388f3724de1f82762c0bb1d8a05940b192751d15484e36a8f9aa1f3068407281f300d20aec048827f0fb64af439a91ed0b66481c9219257092e106421d843721f11bae8e282770106493c3758d8f2072477e74f92451e32058c95991dea07307cc15d816523e64acc3688fa1241a015c96246eba49e471404183b92072007c02a80572426))) (q (q (ReplayFast.packedGroup 6 0x14ba4c4d17b13113fb635682ff07a93f5616783a09f931dfc3d24fc38d5a1a727dccfb906493efe1fc85a49f7319443464fb389023e86279852e9f371a347c1d22d07550a561708294871b0c241c64e9f85e60f4273cc7ff0d1939de167921e9ceb01a43c791e1234239ce8f1800f2529392e04984a50f9137ee04a80ed01a537e61f3844f227115e607d85789bd3109c944807e9a9f06cc07d928a82a3019c28687f1226a0542396d1bf0db91c962cb860a8e0300fc21f84270dff4a2403e46bd8d7a367c06b8e4a8d7b037c06c8d4e82ab046c0aa4619836a046c0c045d98242060221cc2c103e648c2211c181030a048c29743cd8dbe028a0e7c28b03de473a041c083039e39d21e3c6d100fd074e3969294839f074c04183cd01aa073c06f80e301ae3e0c21183c7087216047354439878e1c9485e81af0776077a1e3c3c7087217642be81e7036239ca2ecd21705563fb221cce9f0afa079c0d88dfa884739e486b83c708463e240b08f09242e0aac83081e28847467487541cf88720f340e98083084617647cd80d504e2367c06c81cd038a073c6a7805504e237a41da8aa7015615ec37f45d98d7a09c423480d5011201347d0443988720f3406a8083084615f485e83bb0362079a21cc083078e41e473b8de888470f34041842301ce37e2211c0830846020c38085d9036210e22ecc3c7247610e2211cff904e2367a1e6c3cd0c32074c04184231faa374c2ec4f758376055a7b4c1bf0ac13ca62cf92ae9def15c473dc4b10ac117667c1816304e63da22eac5d50bb2199a728c4f30a69108e7948ef71ca2108c73d4f299dee0ed473d4ef79dde05947fc4e7b9dee05948014e519ca23ca40b28e8a9ca305840b18eb2879b0f340414dfb9dee05847ba43cda3620f32392cf6902c23bba30cc0831bf6186472846ff85561a7235ecd9f1aca057c35e8de88c33020c7d980f50c32013c1e94619a10e099c07a82c104e2186437f87249bf7020c6fd80f91f7237a41dd8e7a9f7309c48d890bc8e4b39ac392902e9bf7020c7d98dfb1f3741e46ee4dfb9bf609c46c74dfb878e37e407c82711f36079c6f482c9249636040d385751bf612746dd4f9b836237a26fccdf904e2435a7bdc3f307e2199a74fc1af23a939ee0d891d483a7020c0e98e7584e64202720d1a52529074e0e980af1f66020c73a80df01c6035c7bd8f9b1f92390473d8e9f0b03485c1558581078a078a73dc09500763efc16483bb03621f9473d8fc50da2020421f848b1f853dee0e98e7501ae020c7bd82731cd53dee0e98e7501be03540418f7b1f060eec7dc4f7b9ef6074c73a80e301be020c7c19217055643ac85e8fed878e16040f14f7b83a639d47d980831faa037c7bd8f8384e63fe27bdc0e3015e3dec77790d7059206c404a87e5015e0eec73d86d100760204867843f0916431a7bdc3bb059206c473d86d1233a3fb401d8081201a0b240d880950fca422c7c1843f09163dea806d19d21163e227f6d08b1d153f5604183cd84e642f21e2c3cd078a1a727e6c4af08653f2e22a84369f7306c40ef4fa19cd603647fc4f3787764afa73bc1b1247539d604182751ca309cc6ee470184ea377221cc2711bd110c62a081d488470b240dd909083a7074c84082730105107e0f69255234a08fa20ec31506750ee622e808883a73ecc04181d3083a0ee420f8e4100720b040f9807b0da248347f6441f87723ee407782c905820ed41328fa124aa107c368819f1cf5107e16482c1012201a4935925505121b4418187c91cf63f340df8fca8773107c0d0819f05920ee42118e4b007201ec36891b324de4662211c3b904e6107c0cf82c905820eec21143b9883e46c4077809503520684059819f05920b04847901500de40d41dc8fad0976405c809900d0b72110435a91ea883f10c421c841e8a8712743e4441f883e46dc36986df1cd63fe401c8e74887310c420f82c905820eec0d884239cf61b448db441f85920ed4925870104ca07cc160843904fe108c04880691ca21b4436b87c91cf61c740df8fd5083e3cdc2a1903a88470b04048803d051e38b4725810b0845394692a807b00723942380d24b076a0b2416081b11cf60e6c13286d1068a49543808f36886346c41608e770da207cc906827f0512409c7fc904308623bba821c0ef222140d603781bb01a5409e73b86d1236646641a291728a87075408585429cef49541398269205d107620e8e7701053fb613f828f1f4209947dc4e7784e63ee21e0c3c10d3910767d98083083a03bc07c8e73200606341608725206a099485e441f9ca206347ea441d83a63ecc16081f30106107420f8e73007201ec36886d3241a1b7c14081710141107e7f682c103e6410c90b8ef7020a00ec03d86d10da648348d1828102e204c220ec0831f66074c20e841f1ce600e403d86d10da646cc36f9199068a409c77b92b1200639d60c680a088730b0404880690e6a47b4903920b248601ec92b91eb092e00fc01c843b083216cc73a92b51ced107e0418fb303a610741609043083e400c21891111ded10c6082803b031610e220fc06f058207cc0488069242e3bdc082803b00f61b448d987c90d6647ac24b83d7083e10c487250278322028220ecf75204e42f4085841d04ca40d220ec2c103e60244034803d24aa1b448df91b30f921acc0a591eb092e) (ReplayFast.packedGroup 6 0x58c7fe52d3818e02e40f052d18c8e139a967c06d1bc14b360b081631d6d17e6037806d1b0a17e46d150fd8706079a2fcc15f1ad117ae06580c9018e17ac2d992cd0bf2119c31988570ac2217430b90fca59b1a6406580c700e2158482e85eb018e032c2b0869900e6436493c90d30b7243722f5c6990196031c05c88550bce17ac273856121b14b2e03990d2a59345dc963c3a9258b1de440d52c3925620fc0e889168f6b058c0b28e8c8ebf1ed43af52c1924a051447252bd80e601bc0368f671bb6058c7fb52b790aa20fc20d8842931308c44c4833aa54b01c4037831506d949e606580b91199487636b878d08821094004807c829f469c0a751ab857a467a35ac6b5252945c60d39170a2df45bc1d551638cc21994103512d83da423e16292949f53133496187a6809b013407580889f3b44c42194f93897a10ca7c8c2d324f13b6e35d873504fd1eee15f80db23c51e7e23986250f761e7a3b7c5b9012607cc8cf92950fb61cbc171876f0c493a9e0e88e419f061a3a71ac501092925c603781570052034a4adc7fd0f9a16924a1c481092524f62bd849491ff0c6409a834091d3026c04c8eda91bb0b6431d48ada19a378c21f90d4910336cc82a843f20ad1f3e3e787ea8fab423c3ea486f90de020a43ac095013208c415a486f812a026417982250561211611283428107020c43a85391089216e720807e908b22f447f40838106147443788dd0a722292041c86f010625c445e853712b520d61488e588107020c71a8835117a220406280c1012e24f42ad88e88107026c04b853f0a6638d441a893d115a026c04b8099010614a406080b7012e250c440885b10893a4e1d283d09c6b3a4c29f8e351d37026c04b85328dab068436a4e93906a031406180c1074a15848604e359c6a25442a489609c6b15042a7897691db05147b648e982ea3ef2466c64109cd22b6061802b0bda0942437c835115a3a4c466886f11da1abc45e88e902ea026c04a801d0132025c7d48e3b051e3e7481d91aa919b22b47498671117a38d429c89510d5e1a741c788bd119a026c04a849307f2102c74d89529c6b38d4338809b012a1a741c7886909260fe420588911d3708448894e95a21e1a82749c53b117a14dc4434e35818a030c04d80990d5a230678c860e916b185435048af9d563a640c68e0e915b22f445a853910c5216e0f081c91f2920f63fe874f228120d61c1885b118220f474d88af06fe22b441a830f1c6a218a71cc7c30ea520f61c1883d10b538de1c8809501320bec1594e1f860e04b419248e386fe04e2460c38310b6387c41ec8e306fe20f4460830710ea38d6096921d0649387e70f83c32259387e1bf838310b6026c04c8e1f10de21a405a8891042248749104e1f805200741bf813905124aa404d8095013200ac04b8e391d4e3a4c74a8e1f1c6a057c41c80b5046a214c1088e369d4f0dfc0ba88bd119a05d4014801d02720a2404d8095013200ac42480b5025a08d44a982111d4606347034e95851a0a3c0cb8f9304ca3e32749c095012e380c146828f1d2e09947494e518ffa1d3c9104e438136025426f84909c73026471c8e43031a06447534e439c72025404c8e0b0316390a488c67d0fe9216e488885b114a05d446ec95b117b026c04b8e5090b7229445e8f91012a00a400e8099012e0dfc42d813911ba04b47018e93051e3a527c8c0950052007404c809704ca0dfc42d813911ba04b47018e97051a3a5245ec8bd012a02647c888bd0722025404c826505653e4617982b08b87170c3334e9b8722025404c8e9a9c73025404c80971c723e440cb8e949d370bcc1594e479c8e3a6a756c671256d391e9528ead0322391a7cbd16310293a6e74d8f96a5674acc1a652b7869a4ad634692b38d9a201a958c4e7092147668ec834ca55f19c41879170a55300a4060815c93070e444c14e9b9d36065c71e52a58316063470852a38c9e194c28952978406081433352918aea1582946c06903da1aca93ac4a507c216e4215526d8b7210a2935c10b21f1496e04984a30f91493e06d80e51a8149360db8180a49719cc350524581f206c4069523f81f248c60d980d2a43f12f421b429b858e0a6c90ac1fb050d484e7fb909b217606c4164921187760e6a122c10b034e019c92191e324061adc90584210489441e3ff9106a413014404451138b56444c34551f58c76477e3648802a3ab3e0c88546ff8dfe10928e9c0fb01da386276bc2bd057e3b5a8e3c3b70362471a8e8c52908ed471e05e83a2a38b0f9c24751b7a3721b8c05050eb808643aa8dad25f0dc1469691e809ea33b026416780d2a337040c0858e02a2e704843b051358d6e1b4a895c07b0da61b7c3ee50f980ce471a878c3db07b242b2876c2bb03de0a2c13f50eb8522028c872d1d105d1431e0da811b02b942ce25d8436a12312d484850b1836e0b3c1cd50a78b0e169a84ec7c10f95260e17983d492cf089419d490b8d521a7244ac8951216260c29d851d12cd424e25f8632a1230fbc219508f8eae0c8a4c4c6630b6114ae2a7852a921726243fe87651215422e1fc9156a01b13cc281490ba01a242a843c66b0b22120429790870c154226355869ca10f1854840c53f0d3d41e6183834ca0770e3c34e502f862a0cfa813c4810a69405e20585b0a02b04540c0500d811e02441c550038902)) (q (ReplayFast.packedGroup 6 0x140497390c8907707dc96f8f0d0ae63b7c28e884310b219bc34e8335106e461c41d50099ff611047fb4f8fa00e11048044f0d9e1a3e3c22085011f4f43dc2be900a9f1f01cc7c74f0d80e63c347c7c50121e93c3606f8edf00e201bc28e85011086207442c8f7f219641a420d84170cde142434487fb07ca3b9c15e8f0b84e642aa76fc5011dbd3bfe80c844120213b7e039806f1dbe110487a8f790aea4c0a76fcedf21ee3df42ba816320113b7e2b8857d1efe058c8054eb5a19215c48654eb3866a1a7274bc0cb01723aca0fbce9703ee01cc0368d6300de3a2476f884b02c63a869698eb09d2f07dc039806d1ac63a5c782844301c64b2c03680731ac601bc7448f070aea3ac40b18eed0d3201c47678859103a018c205884310a219bc34487fd0ff61f348b092a30a2616a427684ef007a07b489a92549d2f01cc0fb8f070ae23b7c0fb84c10876032c05c84e70bd225941bb896d0cda1a2440187fb0f26458422283f90a0613a48c0893e83ef07dc21f8edf08763a5c35e8441018e02e40378e8d1de2212c0b18eb503ce0edc77c4e9783ee10fc220806f1d4215c477886990aea3ad406f87b500e23b4c0378e8d1086207442c841b0a12144420b86890ff60f9477382c51d2d3a860378f0d1d1e3bfc2be8eb7259a12147858ea125e613f42974f0b81be122c70d8d69831a3e9a1f1d1a70fc507de0368d6908764b0c03680711ab201bc6a88d5d0aea35540d185711ace4b2c24d843d01ce1a641f1841b0a1214440fb89791dce3c0604680931a7612246b2497980da01c46ac82bd04e6356a0fbc06d1aba1a640388d5903da07dc1f28d570f961fec2d785a90d1225e2773c1a3233d0f960fb81f50f610f8e03680711ab201bc6a880631042252477383498b720b148f191e1085600541f283e324060d241a38efd8d121ec43fd4ee7873e253276fc56525bd3b6621d85209daf14046ec4ed18d1e2162766c68f089616ee3ca8804821b0af403192430de246ac35b91a10b7616dc086810f047e1ec409e87fb0d122162763c08f23d13ae629d88a09d6717a42734e97873e2172745c74f06511e7e1368ec68e8b09cc77246bd819602e427392790d7a01c47668f010b720b1425486350e8a1e7c77e474580e23b343258edf01c23c0416286350192009c24386471c2602343a282871db20a348f5922f0fb91af63258635090a122c3238e8b25a61af23a2c0c70172018c0128289072206040f287451d5238347738e9700720b148f4474580de018c07082bd232a0ba43a286df0fba38140d18e009d17031c05c807100de018c0128ec91d023b4470480e11dae128401c8e8b05120e448de818103ca069c748c1a31f1d3a2e0648027050e183a35ec06f00c61af47488ee71d723c2c70e80e1057a058c0d18093094200e48dd46bd80de01b403184a9261e1af47598e8b1dc6385c0b181a3011a00e4988479f87c21e7a988c07b240e1eea987c4a107c20b142dc879ea61b3d94985c1631fe94c26039807100de018c21f803f20ae3d9c7fb909b058a037c0d1807b0da21b4c36c8e4b0dbe1d2486782eb090e072c0508e68a60f43447ccc43f219139260cb91b49c7f38fc7cc81911c9138fe0cb818b1c7d4c1632b86510a254c0e0b19006a60301cc0378f2702c23ac297fc66b0d3d4bf6240860aa5f714b42af52f983da46aa42fc1e70796217a238c09308e14bde1d783a0a5eb069c93552f3818e00943b052f18192031c97652ef84e61932976c3af07454bae3a78322911f161c2d2483d907a1a3a42fc69d018e02e40368025003640ec1e183910156060442f88651aaa34ec0c68d5290cb21946a081911b1121960cb818b1a7d217e450886510be1a3c20587fd111e1f34974c2110b554b7e21d92c386ee1482936c0c70172079c47851b5a36a0282477c2c5057a378c3218dcc86ef031c05c806d0bd623bc34c83770876079c9368441087a376428088f125c6179c95b526d8d324af496f46c5a5ce376a1bbc3770bfe20fa1bbc69911de031c05c81e711e2049c36283770a3e23dc48b92c3118a1d463a891408d8b17fc06388ef0172079c34c85eb00e601c4037806d00c6207c96188e51fee3f646cb8f230936038c0a081451fe6494c7ff82c50d8a49b26f4c017000e37a2477c8ef0bd64b7e2ff85fb25c620fa96cc06d1bb14b2e03992cb0882110c77d52cb80e601b46b1843d1ac123c6037806d25b123be03786990d2201c4477836d060a19942f580cb018e147c2b088f11256249447b89392446204c3b2838902de14c429b892891e34b2c03684411bc123be34c85eb11de23c4220844300e601bc7b390c502c2140477648f18a3e4b7a477c51f11de2394975892491df1a642f5807300da4ba426492ed25d623c42f388ef0836376a975c14525d54bb62fd8946a5d71a64037806d1af14ba6475893f00de01b40a28d78827b050409e86bea5cf110422190c4a5cb110486952df91ca4b94037838325be3db2972c14512494b8e42584c910ad4b8692a86d1047a1f221bbc68106ee4a92380c3d90e011f563ea90a6a5bf032c0638560a5bb185c8aa45eb8196031c2b085eaa5b34b5c96c8d5d00de01b496dc15f1af14b6603792d700da365a96bd2d702c6059474252d79d56058479151b7a36e05ea967c1611ed517ae34c85eb00de4b4c9678f6d25ab) (q (ReplayFast.packedGroup 6 0x1e7c03b807325a63fda42fc0cb10ae02e421d84e70c6a111401f807703ee01cc03181c301be06943cf92bd24f2192c03d90d526121b4425582c510461f2242bc445088601dc0fb853f087601cc8688f050d3209cc857852100de01cc7c280c9018e209480785830fc21abc1a283a321cd21560b186f78dee01ea3f8c6d100f5111603b810d03ee01cc8628efb088a14143f89007104b229c83047f180e6431434c90f300de3de429f81c302c621642c186ab04e6217442b90a50e8b18dc1cf45058d323b62222c073021a01dc862843b0f3e043403b807300de3de42be900702c6130486284450d32132e3c9885900f3200c3474077821a01cc037843f088214143a28077260e132c7b240778a0a01e4220843f03ee129c086807100de1fc47be90670356143434c882104da09cc03b47f18e8a141421f810d00de15f43f88e8702c63aba3f8c7450af63aca3a2c505087e043421d87450f3f1a64290474580de3d94969930a8a0b07dc21d810d087e1104282870b8a1a210a285c2732151141625380cb017201c40378f651efa3d1434c881d10b21c2c27388570d1e15f440187fb1e4a1b2406f81a5256e16cc421850b0a0a0f948d5863e8e1701bc0388f4509be19047c085b91d2e215203bd037215207b403b44cb82c60f262be8ff480ef01dc20a91aa84370af42dc8825233d0436280810c829f01bc03681a5035635ba086c1f704364a8c265810d079214341fc8699029e112c3c988030d7b1a3c4a4414fa5461a640fb821b099604341e4850d0356129c0388273029e1af424584891da63b94784809307c201da35ec07100c638647048e0d090a15f470b8e050126058c8fc414f894e0f240d582730a1a01c4031808d01ae1af4242857d04da1d147648ea91d7a1c2c0b1925525c2053a3a2c0d70072023403880630e8a058c8fc807b1d760f36369829107991d1603880631d4a351c751470b80c63aa47718ebd02c61fc494492548d7b1e7c77243c980de3a34245857d1c0239f40d283c904e63a0a1e4c06f00da354406b803900e23a040318d4704da39fa086c4cb00da086c21d83f903ee01bc086850d1aa21af4746410d899607dc10d84a7254610ec1fc807100de1c2c34c86bd1d1a3b4c0d583c91c32122478483e104e63b940498077857a038403191f923c601dc8f0810d0856004c11d9202879310ec1fc86bd0f3e1d121e0c3c907811e7e06b803900e23b4c0318d470f3d1c863cc84728e1701b4253806f1ace35447808485091606ac6b28d3b019602e4273806d00e2356403192790c9635ac6ad927523c21eea265c40b09951b0e36184d08aa701b40388d5903da25e40378d510356018c37987bd0aa6467c31a80cb019201b42d986170c6635aa265c21b08824a8c03689790d3207dc0378d510a1a06ac0388d59094e10ec390870b0c6a132c30085b304da39d46ab842b03da00448cf470b80da25e434c806f1aa206ac031870b1aaa039c26887a324b61f246b2808d091234ea385c1c3108625240b6870b100e1a3a390d2a3043601b4220869907f207dc06380b90aca15ac42f8d5484374a8c0fb80731ad21404782821b0aca15ac750421b80e601b46b1930f0d3201bc74481ab093a038c0388ecf0876018c78191e30de61c8490587ad0436134431a86010b6609b494a81ed1d85086e2d085af1d8600f40f6821b101208fc18f8eb1068a0e141db8ef4a62307b411f530f80e201cc76782bd04e63b82781c073011a024c70a84891e054b3630b85bc9d3b185c9254d6983ee4b3428080730afa3ac403680731ac601bc744853f018e12142458e151ad2108c74e4d6982c635a2966c1f70a7e121428084fd0a5e4b32982c54112994b36039806f1d1201b46b192d31d62058c423884b0a8a2172951d2a303ee01cc03785011dda3a1428692cd1d564c0e2be92d2a59b01bc742806d1aba058c42152a380e601b4280922f9aba3bb42208ef09ad3037c6b451f981c20af43e490f90da2001403d512b804a006c1c98138a1f716e489650f783e6467a87ac2110652432e71c85aaa0330b048f54ed781c201cc038901d1caa00f4148912a9be306046c64d47857a07b41488d469b5f02e400d80aa9a8f46f405184190dc2482c94a4d4380e201b415e82bb1b5d251e064806d004e0a2414389471a860a2c6a34dc18ce2369e8fc9166928f0a341488da69077251c48c82e1116520de1478dc083ef4b7c0fb806d106e20ec2b8857b1d66378241dc83703ee01b441d8ed71bfe10f42808df09daf07dc96f8837107615cc80c843d00da3acc76b48a7804a006c4534eb39d6642ae012801b0271406696f857303ee20dc03680250036377c76fc69d114f0cd409c483b906e01b40398ddb0d3220ec4a4918d129920ee036883700e601bc6bf8ddb0d323b7c06480c7028a20ec47988a71e1b0e846f348a780da01cc1bc8dda907701b441b80731bb64b7c6fb85751b3a1a6476f866f0d121ff43fd874f221e4584982806d00e601bc6bf81451bb61a8c47a883b2452237a41dc373114e071c4904837a5be07dc039806f1076110c21f851d106e43ec7c28575201e058c76fc859108619bc34487fb221e1a8c42e483780e601bc2b8857d0af6434c7c3901102c62164421866f0d121ff43fd874f22c24c1434e8335064a20da41dd2df03ee3c342b880731076) (ReplayFast.packedGroup 6 0xf0422384c28e07141c37cd23d23e5130e06580b908764b42223c43b019602e41e084e7021a01dc0b2807300e2111c32584c320ae412c1368ed68987192c31a816501be00ec06480c700e601bc031807b0da21b4c36c91bf0dbe1d242838e2b1cc21fbc15e82eb068a09047384447819602e421d83c109ce043403b816501be00ec00d848b090e01ec36886d90e92395c325863501be00ec039807100c6190422384c320d641bc15f8e4a8987037c05c801b057a428c174444780e642b4049807300e201bc8258f5d214a409408190f125190f06086807702ca037c01d83c1251e1c6a1e0c565021a01dc0b280df018e01cc01281d507820f7e0c08e3e8783122c24388570172006c055818b02ca037c01d80c700e601c40378063004a0a9415681811f8a3e7c7d58fc11f4a3c5c1ed92550206143c369410d80e601b403b80c90172376c08683df1b3a130c37c8df5088e03640728d4d1ba2215c1e082ab09be0c0a223c56500da01cc0378d7f02be111c42b46f98aca01b4039806f1afe068c081815f0296472438d87050f7a031c01280e703aa111c0c58d8d0ec2148c34e85731bee12742a844c380da01cc0378d7f00ee376c08683df1b3a068c081815f0296472438d87030e921bf421d86f91bea039c2a981d5032e130c6a645538ad64b7a261c0e700da01cc0378d7f0346040c0af814b0e061d2489980711b7202e4031801b0156130c6e38553053e13242628dd110460af437744c381ce01b4039806f1afe068c081815f0296472438d80711b72031c0128091058243e4261882103a91be603680731b3a032c05c84e70c6a1be402080491a9a122c6f746f98dbe01b4039806f1afe040c0388db900c6141c6a6848b1bde121c2a98df31b8e0f6c28745538172006c055828900e201cc0368db9053e374415e80e505d1141e0cb85068a8f02e400d82a30155143e04881f30d6d141e06c80a087bf01cc03680c70172077c1db8de687871be438841f7818e00940c0410d80da01cc086807700de35fc6ed81f702be36741a3c57f0d3a031c05c83c303bd07de03680730aa637d4086806f1afe151c2ba8df70356143c283849d0a3a216440e81f700da01cc6fa807700de35fc08180711b72376c03180490d1209cc3fd8dd107ca0af407491e323861aec1a383df0f61151e086851d00da01cc6ce88590cde01dc0fb819900ee012403680730aa637d4073806f1afe068c08685650206151a223c06d00e601bc6bf81a30192031c031882503aa1c6c8e487ef068a111a412c0c700e601b40128821831637c238cc1970e31154e0368073021a15f42a98d9c8edf010406c8e488aa701dc036807300de35fc0af84c11bb61a642658448821b01dc0368073021a376a223d2ed1bcd0916330850283ef1a242dd8446821b01b4039806f1afe10ec06380b90a420ddc0868df503ee43f46ce41f782be15ac425410d80e601b429083770a7e01bc6bf812725a636740af884b0a82211c279852f090a140a03bc43b048a1e7c0658245017210ec2a984e700ee04340fb807300e201bc03680631bb636cc6bc8dd9094e06ac28683d924f2192c47788ad1b9a16e4215879112f2352c24386471bba36bc3b782a51b85154e03b810d00e601b42a98ddb1bb210f46ef4553848a1412222c07300da366c6d0843d1b390d260468063057a036c4a39196848b01dc08681f700e601b42228349114e09146ce88251ac5091603682451ac220946cd424580da20842be824504e63652122c06d00de20842be8d6f0a1a35540a7857b094e0af434e826d0aa6251c9278244904310f40368821104a36824bcc08d057a036c37948a7869201dc086807300da376c6ec8d97087a15f46ef4349888a01dc08681f700e601b41a48d5d1bb6376421e83d91bbe20dc4538d4b0aa6215a453c6e700da009406c80451bae02840c6885fa49a362a41bc06d00e6376c0378d790a1a129c06580c90f2210ac2d985b9106e378a1a4c077021a07dc039806d0692358c453885f10ae125242fc06d00e6070c29f80c9018e154c42b85830d5e3c3242bc57b0d39154e8958dae869307dc0868077088a154c34e857b0d2e14341a4469780de01b46be843d1b050d26086807703ee11142a9869d0d5e1a5c25381a5129a0d244a4482180da4b2c6b34349923220840318843039a0d241cf48378c8218ca2a9c06f00da154c4538d508aa709b4286853f03861a6c2c184a7034a159441b8273090e215c45381a500da018c6ab89791ab6359407280930aa6465242bc2891b5d20de42b8273019201b40138d5b1b52352489588b3050e20da42bc06d01ca0af44a38245114e3582122c0c700da018c01283d911660e4c85581811aae34ec6a981ed00960234122813d24d5111603b810d03ee01cc038806f00da36e46d98d731ab236dc286843d1b7a15ec34e912b04da36bc13988b3128e36c203bc43b00e601c40378077088a110c42b90571d9e3d1c836879f0afa15ec7ee81630d3a01c4039912b04da36bc1398833203a3954148904a90af111401f807703ee031c039806f10ae217c2b2857d0af635a406f81a51ad63bb47b3869d21560e4c80a8daf10aa3edc0c68e689ad715ec06480c700e601bc7598e890d3a35ac1d78ef49ad709cc77087e1068a0e6c77a4d6980e6009400d8eb11dbe3fda42fc43b10be))))) (q (q (q (ReplayFast.packedGroup 6 0xf060f6808d01ae495436891bf23664a340a5841501624a521a4c56f0e6214ec37a42eb80da219441642418cba19941b8410d80ee049c08688f100da004c03782411af2110498192ce848301dc0868161048201b403b8127021a23c400992d9087a4c0c6ef4241821a01dc09388f1018e02e40ef8241074e01b4086807702c2049c47893031bbe0bac009849b00e236cc2ba8de107be06ac6a583c506923732175c10d00ee049c47880c70172077c2d7810d00ee049c47882410036009c2bf854d207608d2120c10d00ee049c11cd2d311e10436036810d00de35e4009870b047204340368de10aea4b7a11cc10d00da0bac6ef8013093601dc0378d790206032406380631b2e20740d180e70aa60f048e487ef0296375c1a2841304721bbc38e824103b108e640e806d00de35e408180711b66018c15e82391b9a1aec02382691b550f06036806f1af2068c012871b03aa062c42f8dd685d701b408680711b66004c1e08dd907b20bac38291330f220f246cb881d0a8e15c441b8de08a8f01b40378d790346004c0388db30876032c05c807300c6139c93c88ef0c9622b46e684a901ca1bba1e4c01300da37641ec806f1af201c46d9843b0196031c039857d24f222b425485b9079210aa175c06d021a10ec175857d019602e42738dd7018e191c1d981e485d701b4086801300ee01bc6bc81030876365c0d1814b0a1a0bac96143c180da01bc0868d79002612146ee84a107c21c8437e83c1034e07dc6c543c1821a01b4031807700e236cc0378d790916352c00984851bba12841f083c11b2e040c06580c702960f2628692911bc10f06020808d0206068c28380d90dc21b748e486bb0f9208e40a442eb80da01bc0868d790026210c28685711bc1043608680e101ae004c220843f05d6427c84c848b1cb90bae08680df01ae004c21f843b019602e4175864b09ce0f0424583c8878315f472242eb821a035c00984410172006c73682eb0c921a7415580aa85d701cc0098441021a035c73680df2012032405c83c506060aac83081e884331c8c10c410d80ee00ec086807a82670f84239410d8da60bac086813300ee004c22086df0076031c01284891cda02840c881811f7504ce03b8013088201bc7b5810300e2416c36986d10076018c86b809307c24a3428790312106151c248410d85d60f043688797002610ec06580b900e201bc0998f410afa139c93c86350c963dbc0868f58826710ec36991a3019602e42be84e70c96191c03b8103007601c4036801b004e102c099831f03d20e4411a8278878315e403b806f103a1b448df86d30026110401d807100c63fec7b5905b0fde068c081814b0826105c1e086b68af301dc037843b0da61b7c009844100761ecc24587f10af214fc2f585208fe33c8c2838e288f671b5c38e807700de15942b885791e463db40d281d5031607dc789457980ee207436891bf0026040c2bc8ffd0e6306ac286814a8af301dc08186d1237e1b4c01d801300e2018c3f187ef0346104c28684170d6e41741e0c2390f910bae36891bf0026110421f807700de43247b2810305d615f475a8ff50a1a1f8a175c013087e01c482a844121921b443cb843b019602e4039806d09ce49e431a864b115a4264086c4a90b720afc312401380ee10ec06580c7017201cc038806f021a004c1e090571ece05842bc92e721a215f427392790c6a192c86a909b057e03848f986d90e924aec175457980ee01bc03983c11ece04340b08013007610ec2bc90d101c61fc41e0810d00ee01bc0398f6702c2040c21d803b002615e486880e30e6215d486981ab093a1ecc0e191bf02920d14909807300e2415c0368063004e0b6415e88248e6304341e08073087601dc01d801300de3d9c0b0857921a2038c038905700da018c013873121a606ac24e87b31042426c15e91f30da220963e48091011a41fc73482790546456a410c3c100261ecc06380b9077607923d9c07321751cc629f92de8af301bc0398f670196031c05c80630afa122c27392791cd2121431a864b21aa023406b90cf00f6426c15f84a50da21b643e4874903560bac86983a70af10f7e06380b90036077c0f0854d0155027e148809e878310ec34c8521068e004a1d6c2e10759004e03980131fee0f041398fea878301dc0398013021a031c01283c107be01dc086801300e63fdc093930100e23f748f990010db21d2415e80e10172006c055828905ce0e9c03880731fba4c04398826d1fa51cc606480c70e62107a1e0c07300de3c9c0818127260201c49498fdc802701dc086803b00e601c40378165078220843d988250162068c7b38f471eba47cc36886d30d3246cc8d181310026041c11f8ead10b12096086807702ca00ec039807100de20948368f85215e040c91a4825821a01dc0b280df0076154c37b47b39042043406f8077007601cc03788250aa609cc3d98f668aa715942a9482590420f04086807700de01cc7c2810302ca037c93f4821878201dc0638073004a062c41081811f8d208601280c700ee043422181810316059406f807300e201bc0318e3f1f4a3edc78b8fc1034612247e28273012612647d887bda3e60af48c847b383462152289c66f0f66144a1e0c0c9018e01cc03783c103463d9c7b992f70782068c0378073034a3e1c2b884c2888f032c05c92d08783) (ReplayFast.packedGroup 6 0x31c0128f2d03520604787409f887e00ec2b8857d00de01c403183c91e4a3c7c796848b04e6129c7108f21011a035c15e92430f921b7c38f86d100f609b478e81ed0522027c0968216879310fc2b8807100de018c06f816507920f7c7bf8f45094e09cc0fb8f5b1e2a0af48f9808f23210f7e037807100c6122c2428e251c6238b413984a701261ef471343c982ca037c01d8565032e1bda1b7c21b0ae215f4037806d013a004c03b8d6f1b0a053c1e485eb06de34f21e4c4a700de01b424581f71afa121c6b683d91b0204140c5852908ee46bc0bd436f80de01b404e821b002604342be85711b0a053c2538d6f00ee010406c8197068f01b403780711ae6018c1398d77057a490c36f809f04da35c210dc06f013a01b41a38d83021a004c34c807704e635dc07480711ae60af424d80c7017200941368d7103da086c34e802706de15341c981df03020e146b78d6d068a062c0d08811083621f21b7c09d068e004c037806d1b06043434c807704e635dc0388d7304da35c40f6821b0d3a009c02380e90936018c6d78d3d052222e4419836f1165009e064806f00da009c048808d1aea0f9469e421b81d2126c036806f00e235cc2bf86ab0ae636140a7821b0b6646ac41488270e8a20aa10dc06d00de01c46b980cb019218cc10d8d8686df0af420d84130cde46ac94a86890e4e1fec40286b722c21b2c084816b034a14521a3c013013a01bc0868077024e110434c83471e561ed406f809d002601bc220810d10b20dbc1e0c2731ec10dbe40e809d00de004c22080711e9601dc01d810d00c60af48f986d104da46cc79c81ed083e4a5433884150b6e1a2435987fd0212041c3f9434980de1a5c21f84411ef902760098073013a0d2421f844107820dbc1ef8f8f0aea0f247d343df821a004c1a4843f088202741e0807120ce01dc0b0806307be142a1b7c013069201dc0b0843b06dd0f06981807706920584009843b06de01dc1a48161103a004c21f803b013a040c086807100c615942b883c101be0f2483483df0af2151a1e4c077069205843858012878301c4031900b1fb606ac253850d04e647e47f4434980ee004c086809d0692049c081815f0a0a140c27983c1068e11121e0c06d0afa15c46d182730a1a365449d92f31b1214a46cf84871a82493c38c436f8c9214821a4c10d06921a6442c4349813a004c03b8127087601cc0388843256e143428885030d12197433087fb0bbe443c30a8508813b043403b83f9013a1a641a4815f10b23b341a480df00ee00ec086869902be216440e83f90206004c21d806310864adc20985110d121ff43e6807b0bca1b4442886b30b1616921a4c10d0d3201dc009809d0d7a0dbc1fc83490996112a1a4c0770026043404e86bd06de01c401d83c9091609cc1a488430ae214347f18ff11c9e03841e0434980ee004c086809d0d7a0dbc34c83488d7b043434c809d002601dc981826d0d7a00ec0b0879f06930d243e28ed08f3f058440e803b020601c42ba884308261434839903d251a1b448f98273216d1af608693030d3202741fc801300da112c3c9880325a615d46ff850d0d790d26081834910950dbe038806d00c605846c98da1091609cc6a08d950082493c1b7471980da01c46c982bd011a215c2b885f90356129c2869203068a4bc46cc46498e160dda284c69f10b9074e407869e813b01dc04e815f0aa6039c0d181d3082f010438c41d380ee02740af810d0d3221642a9884b103a039c0d180130936110408188430836104c28685110a121a243fd88070ef209b40e98047082e192494687170fe11926038806d1049105e0d1815f019201c4036802725f235146df84170ae61a746a183e5854a0a1a0e9c07100da369413983e51b520af4773409d887604343cf809d0026043403b8347088201b40e980470c91074e03684411a8212246cf83e108761a6424d84c1020645640e947b38e4e08fa0e9c09300da01c46c982731b2a0af4074856503a618d426887210f49074e03680711b26018c30085b304da074c6c842eb8e4e4a5204ec2eb01390f2e1e5869c813b0274260849085d701dc009810d01ba0104220807100da0bac9698d9304e609b46ca8d91057a1ecc14891fd0c6a43923d9c44100da01c46c980dd00c64b8c1b7c36f0c910f2e1e581e885d704341a3807700260434220806d00e2364c06e8041013a130403188370b0609cc6ca826d1b220dbc3d982ea86df07b415e91fd1a8e1b840a0836e906f01b434d86af0ae61aac1398da304da0adc6ca850d107520961398db0882f068c08180c9018e01c40368063082e470c0ec8345074e0e8c6da4821833207523f8c3a903b1074e0f681d28f6714b497946f58a5a1d82324c26d1b21191e0d180e521f117ae047808d018e01b401285eb030234fa2f5c08f012601b40fb84871b1d105e38d871723921f2420b814a8783040c8f986d30dbe00ec0318025078202840c8826d1fa249347c645478346040c2a391c90e3607540cb82731cbd15e606f848b24d2151e3988f0a87bf068c06f810323e60af43689207237e46cc3f1841b082e39ca1e0c08d07810f2621f84410076040c039807100c63e3c7f083c91c9a023406b826d1fae0f060f683c124aa104c89a43c9879209b47eb43c980e23f8401d806303da122413990131fde024c1f0913523e5)) (q (ReplayFast.packedGroup 6 0x2852484c21112120a5a6a3ceb107511c1e3a7870689ab13546a34eb3860e1f52758c6c90eed3abe08f81589d5b15244a34ea98ce632ba752c2e10c753a8e40187d10b7d3a8617086c6843719dc10d4e97860e19c41a54e8d8cda2f1a744c5b923553a1e258847909193a0e25b85609cff025404d80b7018a4ac241fc013107d39f627184909cf314dc5134e738cd619c43368c169ce3055c1b34e618b2a08842d84e5f9cbe2ec42a08ba49cbf15242a28b9c9caf0b841d44e55a2d60c92718c4e90cae38c2727d2c70d4139362a792fe9c9747d48bd4e498c2e18e271fc28b0c7538ce2a481d29c6345f4281490992121cfa717c41b0f8938b633986170a924552715c2110cd6389a6b4cd690651389e8bd91150ffa19549754cdd8a8a3372712c53b14ed2ce629d8b389c47153c2a28cec9c433884684853915c5388629b853b15b137fe20684949beb37d45368539174d37d629b853b14d52a965528537154d37ce2a78ce69be307444d54def81ca4be26f4c1cb075536fe02f8db580b6140a363c6c70d1536c630a82d90c9936be1838efc9b5703b40554da5883636943464da98f821fea6d2c8030fa216f26d0c5870cda44526cfc3070cf61ec26cec68306d9366e06681de9b3308446bacd752215365617f83de8603137c2c142f186020bc26c9c1cb038e27126c8c4c10c2a19326c7c2111b1b0c1c1914d89802623926c3c24f0bbd361625591949b0719bc6424d81895a12e43264d7da3b6206a6bbc013125535d618392269ae30b5c3264d6f895a139a33fc67f0bbd35b60e581c7145521561c888549ad705d455c48b991721a326b4d1830d1d16de04d8035027216da414c8291551359e06783a299bb152466e4d65838e47523b3c7671ac719ac73c4d6186f20d9a6adc391121535662818d57822a04e26aac0131271354e0098936922f004c48b4d51839647526a6c4070272140a6a4c1b70741351e26e80d29a8b49043464d438cee1a826a0c4df0d56231269fd1691b9134f68bd91651b91265690d9140831306d40c4498981f6139a4bcd2270d1d256e34c8d9690670bcc41949478ce6185c34f4909a2be0ca2477d09f1fce15ac85048c585ee193245cce8b0ff922ce2a78ce8914f3bfc6d148758a8a4632374c0e90dd12196916868a90bf1aac2c1485585e60ada428c1ad01a5211e17d83de9077185c0e9483780262312419c229056d20a60e48a00904f004c43d482583a2265240ec02f030107960d681e4901f0bd415b480da432202e91c86a08ff3185c1cf47f18cd619c45b647ef81c63ea23eec677231d105e06c84168f8b19cc96647bd81c648723ddc08d0f7505460d581508df7127c37d47b581c620323cfc0e110151d1602191fc8a1f01a4287471f81ba028238cc2c9248914ae275852a8e170594832470381ce1fe237cc4a10fed0f2e24c83ca86df06e41b746f783721bd20a7c0ef029d141e02085068d7b06bc0ab46b983763e4235ac0670fdd1a5e06b87dc8c930b3c8a742cd872621d2100c2cd040117ae02b82348b6f0fa4281458b8abe24222bcc5b90995157e04780910719154e25f82d101a5151e25d8df88a23084414b450b8c7e477c34745098cca0db2282d1a700f9132e6f486b4898719e433786751a6d0ebe01c83ae888b11a4026441f89e614c220ac1b92029104e2cd803483a719ac0e943e587ce42d21efc6ad0c990f2e1ed84768793172c7c943c181ee11ac04443af81ae469403d436f896e4bea1a4c39313110d1e2ce847f0c15086e30b86a1102a1d743eb834b0caa16fa0a7c29f021b0164055409f87fe3f24266409d80a6448a03bc66d0b0e256c34540278b72423a009c06f00da02740868013013e009c03b814f079635ba0a7c43b019602e4968844100de0f2c7954077804e027c037809d021a004c03b843b00e2053c01d844102ca086c2238f4b1c5e09cc28386f91ec1086e21d80cb01724b440b280df088201bc06580c700e2018c1a48f4b091209cc7c48f61012612841f082bd23e61b443bd87c908ee0694291855f1f15053e036809d00de009c04f80770986360c2a981991111009e04f809d021a004c03b843b0196031c038806f00da4b4c10d83f9087e012434b8d731ade09cc93c8d771b0e039415e84a9004e07dc2438d6d1b0204140c581a10d7214a4291855f1b09009e036806f00e235cc1398d77057a35bc072802700c634f4249819723d20d1c6b6814f25e614b46c2421b821a027c969806f00da02740098077043635bc6be836f1b06122c2428d3d1b02010425083e10a0e1b741cdc77b08e50dbe036809d00de01dc2a981f71ada062c444421ba5a601bc093803b0882086c1368f391e561ed406f92550da20f048d9806f00e23d2c0f682bd252a10540fb8f1b011e0414946421b807601bc21d80cb017201c427393030c6a086c245836f1e3e3884139826d01ae3c8478e8291057a43948fe436f8876122c139826d24f20dbc0b280df007601c4037807b0da21b4c8d986df0a0e389487d8e3286df059401d807100de388c79787031e61086e0379303019201c47928f4502ca09cc93c8f5b1f020af48f985b90da246cc8f5912d1ea6453c79a409f813a0434009807704360dbc42b85710afa0324063807100de027c05880ad079205940d28f771e9a09b41d7839b1e760d1420f43c980de) (ReplayFast.packedGroup 6 0x3adc0b18e8e920705840b28f2c86f7073406380b900de079c48f85f903a23adc0b08f2c847307341bb890304720df4936423986f608e2486c1cd121a258c48d490d824e07341bb898f11b224348a0874d1317443c911498180e601c4331890d22821d34887869f0c2a16e42ef898092d32364183892b828a246633a8f97244523b6037891911da23ca48cc8d9131e01c4037836d060a39549114693839a21644b48376878f14ec0e6435792560f1c34980cb018e15841bb8919039a02e442c81e703a23ff41c2835720091a4e1e381cd0d2625244b1c01312c51a4e1e381cd123624ac1e389190d0207342a488f5018e02e403781e712d207440a286931e4524660e6891f1a9a0dda1e3c92b13162464495898b078e35140e64d4d923235162a48920931707341e38569130f19a47cd482b820613bc28a44219eda4b546f043c7a31a253449580b9018e079c0e68669019601cc038806f00da262c34189871242158446f882b10ba07440098f2d1fc640446d18d45027e10840b080e1078e35a24c5c92b0172031c0f38687039a032c1c289210ac221740e88ffc927f430c2dc90ba9257262c495865d127e253488680130ffa35dc49c49739a9a148249fc93f12e53c261848388927f262c0e6892b0cd219747a1894d002624fc7848e8186123a048c24f43839a1524495898b0cba004c8868f43127d3d168868f438ffa35de3a78d771d03049c3294d77a282244a6b9c53b10d9262e0e688c911be15244b9d18d125525b61bb854911bd25760e6895d0a92151449d496990ba1524421492b839a004c495896586ee258e28f893f924a152449c492b92560de400989370bde1a12495c013126e25240e680cb0192031c03785fd131615844c7891b1eda21640a288f30d062604319861721b9246e4c785491291240e473854911e923ae29f918c839b073449f48d18c76477c345434f8ef2057c1d541cd839a0d3c4b2484b8cc6208e32d836c839b07344758d7712da19bc009868b12561ff42fb87cd12c6429c104884b10462342444c3090f61212e06480c700e201bc1ba831506ce452c1d048239aee25b434587fd0f9a161c2d283f90ff6240c0f8c74f061238c43d841cd839a051442541e9807e401a0e6cd7712da07341a7896503d207c21e3c03d251a0f1a329c4630a050d3e00985ef125507c66bb896d0cde1a243fd916110061f44009892b00e601bc7b3851704e6119c2fe86531eba3e144b486370b7907a64b985b9073d073603780711e8201bc0388d7712da212c290843b00da35cc33781cd02ca3c7c0f483b71e850736038806f109601cc7a3806d1ae6031c05c8e810a023d141ec803f039a23441bf891b03ce22240e38f1e839b212c037806d00e235cc6bb896d1046031c05c8063069e23ac1bc891b03ce3c7c45c9185039a07c41869007a26a01fa1a7c307256a0d3a6bbc51f1aed4006187834a8683199c27f83409fdf1a0c9524245848a16c2419c39110651f8e0af87e29df70e3c77d474581b61d127f6c1130d7904f6033813c9fd7019c8e14fe9834245c23f1c1a31f011ef6221803f00f91bfe0b187bd088244cc3f18015000a1bfa7eec08f25e93f6e09691409faf013c04449678726259a7e9c6150c713f461c9869c9f9b0c247e4c12d23093f1e165923e9f8b15148bb4fc1812a026c2494fb1812e026c29a4faba1223f342464fa986d609541b84fa78182158474d4fa58cc6196c1b54f03848e081a711c79d0da5176e2ed86669a1306fc1d0418389e6060a671ce2319c63422261c4c31e053e7e96b8d9725b635727c8c40b09293e3e14583a89f1b18a43064835a0ea20d48104f8981363e22163c2c7059618327c5c2c7050d1c7e022871e9f130fa401a4f818206052a0fcc5030cba199427b910903f23dfe1b68f7506d133de05d8cf69d073a0c29a4f7d8cee41e27bcc50d25e937566ea90a9087e42ba7bbd0091b2d3d8633592b322f53d6e3418f390ccd3d4e01d807c9e9b0db47a5c11f0ccd3cfe308862d050d3cee18b831900693ce618d8f389e0b01c40648f049e730c7401a4f35a096143479f4f3180d247e2797d05d1bc242847b687e11ff9338e2a48ce29e571a8c91c838a91ff23fc1a08317006925764b9930512b93c9e275854f23013c9629f81d29e4319941b4480b90160e2a78ec9c30a9e270250aca151442153c50b4f1b9452150450f4f179846153c6104f158d023c32789c1170232199a5fbc66b17ed3c3e05f80cf03cd3c3618e83689e170c241838bd49e13240c2a488f89ca339448bd4f0580de031c1d083669e0719b467d4e8d8d1645ec7464f01a1960c8a713c2111c4d1b0e31b86c2874702f405d83a29dff022413c4efd87ce10d2768c6751da13b962a78ee49df70dfc7f6497992f2195403c4ee79d920cea772c4eb22b93b8e91984d09dc319d4767869e9c9f0b847274bf78cea19dc5fb4edfa58a1a8276ccd7d1a853b5e3cc87a499ef02fc2b144e189c2135c06945998cde33da209c59908253b4e27a8ecc9da3443c2a786a29d9f206428a407980f2169a6b1d2231ac62052766c4030a053b2610f822b00693b0e88a820922951c2618386770e113af691984cc9d771dec36e40798f8601e26d7c6711b5d3ad61d5922d22193a5674a87e69d6708447594eb18b0e1fca670c5450a92338250ac5450a92))) (q (q (ReplayFast.packedGroup 6 0x67c0ad5165a18e380a8aec2771c1d17262dc83d9095210aa2e1c5c90b85114622883c89e5b2bb429c8d109b53323c29c8ab08b83462c6d485c0915f3cb44575159a21630422e0c5870b81455606f9204a29f4c346ec514b87e2140a218c0e5039d052e0d3913323721c740a5843102f5451e0db8124802b0054212467f8b2e19fa89ac0f71fad3aa633a8ea8a257181c24851238ef20ea287ec2e11e89254e4a98539112143ee6be91769f4f03147d342b5812a026434d82b48567025404c82b2a1e73fcc0b18f62a1e3058477450e5818603041d050cb8136026430850b7831a075274fc3911d3d09162058244a15b1a647914e27806213e4556c5351c4e14ba555caad15623a745554c47a15a311c857c53b152942b629c8537152d42ae56d853b1a152a96552853b0a72321a854c4790aaa14ba851c099013602d2111c5950446405a76fc229202d0c3676f83aa82570c340958324a11f48f434b507981e6482283ad0a70b7e082411b8278a0e714fc8014e379c6e020a837c52d22510536081814c83eb07b40fa8322a0d719541915069a5122322832c30515c9418615e9294a0971b4c36f8506a07b126c266503781c61ef2812c9cd042228e278dc15d005e094250aca151e3628ca6bbc0e91aed40863418370a03b165c306501387063a7a807cf130069402e3a783f91c6140261b4836d03763d340ab44158a6a10542974fc7842225e27cac0f303c13e3625f8fc69aff01946bf4b3186160c92597cb35165e3a745984d7f80ce01ac6bf41d78ad6075a767c6751d9e1a8a7a1c5971f193cb67ca8f2d1e85401e24f88f8a00b1c9c36f87448233045408c8530883b0dd420e4fe389be12327cbc6290e493e560cb8f429f0b25345224f218cba3c822bcc4a90af13d7606b807e9e8f12bc21b4f45a2f244127a1ce45031638ea796c1911f290cde1c7833707a93c1e085814a9dab3c4c09c4ec38c620a143064eb7a52e0a1a747c1b708453a062d7805e9cb34a5c8ad444d889a0f9272ac03900f9389e0dc81809b4706f40ad4d77857e464a175c2c105d535a60d18d4d246e05226a6c15f1c1d35160de8562950717fc026499f95be269c0e88aaa931f27144e08549139d262e5608ab70a8a2ad24c0c04f228d25b607981e692d3056c0ac80bb003e02224b1c4b507de4a82008c011002e467a4aec549127724ec0e881cb133d24ee4fd81c91545143e2878c9514120724558450f8a1e2b940e38a328a1f07440e589ac85d7143c175491f809a09e248dd1c90d7613b47c049138932133a02fc05f04691f3e31c87cf0b4922b613d8dc88fd30e641e747e78fa2205a387c38f12250c1655387e70ff6443c18285ed15be17ec74e8ae0860b0c1456e8ae3073e17cc57086170bca2b7a182caa715c619ac3f387fb221e1fa43508ae30cd61c3c5708a551c4e29b418287e70ffa1d9430a861715be165c3068a97111b09ec1c343058caa0c1476147e9954e1c3c5708ae30cd61f9c3fd8759221e1ff43b2874f111a07341c882f30fd22154157827b05062a5c1cf8e9d1b92185456f8a6d0b2e1c941bf8967083a0d0c182865f06322a0c02a834b006a08dc1f785de8fd3082411289688e1f1f9c3fe874f0fd229543878a6d115a082449d48ad8fce1ff43f48a550e1e29b41c882ff0eca0abc13d8dc9152d1c3e1c882ff0d5a0dfc1128efb0e1e0f4420e81b1059e0e923f4cae30d5a19ac713903b14d91f9e48d8ae122f62b8c2f683830bea17fc56f8add156e161c30b87e705b209d431d87e90fd61f343eb85a50f8a0fe4208843f087a22b46ef84b322391f9e48d8ae122f62b8c2f68adf0c2e17d456e86a90706247c4b187e70c76257452a821105220a2c536838f22960d0c1e883d5062e485c8ad8e588fcf1f9c4b2d10f1d39258e4b18ae1123717ec48d496392ca2b7c1048963129a2b724b4ca97244229b24b1c209045a29b44b188131d3925962f6891a92c71d3c49dd221152d247e48f8add1276082448d895d8bda2b7c4a685fb15c1253674e91f1214d24ee1798391056e45ec57183830d520f441ea80ed124306c40f0491f8bea246e8bd8ae286e70dcc8bf491386e61072486c6771f2e45da481c1ad012e03ec8e548f981d249ca47ac06524c51d2e07482e9099e1eb43a548ed807604140c580df02f6388c03e48df81ee01b40df928a919312841f084248e5b04140d0817a840b0a1c102860a877f0efc1d9869c8d6b06ac8d646938a0e1cb435a437b8b2218321abc0e100fd08e60e6823906f644343fd910f06ae488c46f435784720dec1ab8693119207346b1910d100e1de447a885d06f245d449048c9919208e40e68d6306f5232611c837b10ba004c49c910d0ff6458433781451e8a13a4279895d0a291a4e0e6910d0ff6443c00980cb018e15840378693244624e442e81451eda25742798f448d270734009866f00e201bc6b188f512720db448986651d0117e64c587fa86f708e4464837b024e2534335918711f10dee0098925039a14dc49d84f30ca508e611c894906ef0ddc4b181cc8473073411c896d11b108e60e6801312ca1a4c11c81cd12d2263a11cc90d0d26032c063856106ae07340378239123623cc1bd85f911da0de47b648ed80da05841bc8de08bf317e44c7867500e601c40378f071daa23b41db898106e117e603785f91206) (ReplayFast.packedGroup 6 0x35121acc11f023a00c43fb83591c2a132e2e292a086b3132c70e8029004a052c3fb80d301aa38441ac8e090236380c04782f90b7212a478d8e050342460a78dc0d522ba474c2ead1af0af234ea265c029004a052c3fb80d301aa38441ac8e0900d2046c701808f023e047417c8031235a385c26585d51e36199c30283a51c160d140f991990e4e482c8f6879923c60a040bb8f4c8bab052c8b48e108997052c08e811f1c2246b470b85b30baa132c70a51ad8c0645a433344cb805200940a587f701a6035470883591c12046c70182f9094246b40d08e0522ba474c8d784cb1a7546b60478811068a4a1a8c1d26f10213d362cb8f4ca2d30d941d247f78fee38440a590231c32457469d80e101be383470283bb23ad1fde70887f71c1e0d548b447f7892e0d6470480690236380c04782f9003e1bc48f186f3234247843d087f71c3a46b425a84ad1c2a38642dc9183092e02fc21387df0876022469d51ad8236380c1ac8e091c2e125c04782f900d21bcc3d091ad0a52386c25d81331c2946b624b84748fef125c25e84bf0972385470d8e170a521fda7a6c47707c247e470a4f1ba3f2385424d8e1909c618ca2e6c0250052052c06a902301a612cc70c435986b217326b4c25f1a76096e12d91788b9b052c0ad42f9857235a470e802f05f23c6c2e682508d6b052c35a81491c3615842ba92131c093c6e8d682f89ad347c417c45db888248d22ebc5d70bb50be670482bd1c1a052c01482b91ad2384401280d30582382c017915b05f23f526b4c0251c123c6c70c82c11c160af47068e11058a387405782b90202052c25f8e1b074a3cdc1d08345063a38141d383b50c0a15ac7a683651ad2380278dc2c51c3a052c2598f1aa3731b6c3d68800a23f069488f519b807e1fba3f2c4572169117e24f84a9094a386470a8e1701361f920a5d2350296117c70c92631c2a033c2218df91c25052e22f8e1902961274935423d88ba44ba0a5c14b1a76498c70a845d08be3864811823d233645c4704819f0176482470392f92371469e0118088a337498c70a80cf0126385c1f7845d2271052e92d8e0508be386481192411c3638440dd81b7248a3804701919b24ae1b5c0c7814aa047038c91a423d8b66498c70a823d1a7611749318e1508be033c2199091238908f62d992631c2a067c067823d24ea10cc84883e71c2e384c0499272847b45c4704823d1c2249148d39022a4eb498c22d8e14a4e700fc47a5263a4c638040dd8e10a4db10f47625263a4c61434935d2411c3549a613b8d4ca4c7117c70c925b1c0a126c07386ff2469496e0d88e108a0b129c92d8e1488bf48d48b88e0900d2067c70881b1037606dc0df92451c0a3804701919b1c36037c047845f0a0a385492d8e0f04e60f947068e13057a00fc8dd525b8956128c70e92631c2d141670881b71c06023c0d88e0501be06fc70d81bb1c02466c92291711c12067c253850d0e623cc48998e0d0dae495492d445f8876117c22b8e131c2a00fc2828730a4c70fbc1e4525b84d2381a927c64509cd469e8d39256a48b06c40dd8e0502c63802920c1bf1c2148e63038e16a46f038491ad15d1a75408e0d881bb036e38148118e00a35b46b4708523384c23822913c4a9093e129470a8e191c2e487622a912e88531434214521b88ce4a12909c163240b097c69d51f1857e47c2811d0231c05096e12d8e0e84ab095492851fd81c623d28fcc4bd254105760dd815c84ab00f412a51f581f241328f9c49907b611ca8f8c25d1c19097e12f8e0ea3d709cc70751438c6e03a415c82d3059e3824705918f1c0e40648a1828a8dd318dc3744f4b823a3d2a39bc3b50e6d47a628691caa23f127488f5039837e181c81c517d8c6e0ba26fecdfd1c1d095670782551c0d09ae1358e068b9349d42e4917d1c2d464e2d986430c65459603680f501a544a624d8499093e385470b8e1d0b96258a78dc2bd0582383493e8e0a8f1f12cc8c9445987de11620aac1ed057a126c03580e9017e12fc25c8e1b1c2e024c0aa8e05034a15ac3e487a3207a10f404e8e1282ab024c24d806b235e44a43c791e12342478c11f81ab03520d1470081551c0518968d7806b1c1a03a401e807f0da246cc3128e09057a07b48c0823f1c3a0d1425f84b91c36385c92d81ab035245947004625a35e3834074803d00fe1b443c386250b6645e470e84bf0972386c70b88c90a1a38041ac8f1a8c4b499470b84b90c4a38728e5c15d1c01237e25388df1c3544a61f084a11192109c8948e1d0b72098c7045129a39644a470081af23d144a62868e1b224a15d48069128a3d303cc4b891df85ae38428e5c0cf097e386c2868e0108da055c00f9136a387038c03f51b99c1a09c470751af888210f469d91251c250a2e14582e886b30d647074625888218928d6c3531c1d46ae8978e14a1ef024487b51a59c1642c470151a3833e069477bcef71c35464e2b88560a31f460442d5183802e009a8c0c0e9058a11042bc48df8942126c70b8e190136237a8bec4851c2523e615e8069233e46540f581f30512456c705485b9a7609ae1358e0e801f000c007885a8f2f38440cf83bf0741189624d8797057e18dc24d86248f2f1e5c3d188f8a2f3383415f80e9088215e4704917904aa383a8bcce0d0882126c0748e07007a01fc36d87ad11f145c61308e0ea2d3)) (q (ReplayFast.packedGroup 6 0xe9425f80d3002238648e9929901ee38147068d3b02c6191a008c25f02a2386c0048e1d074a09ac0918f1b1c2a0d6470082f90202004470281a30dfe43e49348d3a80233c6c70a91af001238740a88e1b22ba34ec1ac8e0105f2019c091825f04d60e943cb878a8013097c0a88e1b004a005c70182711c1a4a6470c8f1b1c2a002470485b904d6048c1ac8e0105f200440d18e0522ba1752138cf1b1c2a002470485b902a2386c12f826b02460d6470082f9004a00a400881a31c0a45746a78d3b2302386212fc1230012382478d8e1523be38742dc8e1105920b3c7068e0b2286406470c872f0f221722091c1511c36048c81192371c323eb470641239e3638541ac8e01001238240a88e1b004a00a409181a31c0a38448ae85750ab634ec70e825f1a9e38648c08e0d247e0eec787425f81a248aa091c0091c123c6c70a8e1102460b2416782d71c1a382c70e809103e63a22091c25f06b238040918145068a384478d8e1500ce0be48f1920704e2002470480171c060d64700806705f200bc87b919f1c1607b48ad90b11c0e0a6c14483a7232e3832138c41b24ae48d2091ce1106b238040a88e1b05f2040401280290296048c1388e1d074a12fc3c7855b1ebe3fac1658e052326353413b80fe85970be400488111c1109c609180091c123c6c70a82f90b72204412fc1511c36005c70180250052052c0498e17096e14b467b80d28247054470d80171c06052c06881230126385c12dc52d0ac5048e0048e0906b2380403382f923c6482c0918e1d05a2466470541239e36385417c85b9048500263f281511c36005c701812302420d6470082f902020094014802f029609ac004825b1c3a175c1d284bf04a2034c1a2920303463814708856103ba0e8212dc27104be34ec78d825b1c2900261388f1b1c2a00246b48e1c80130d647008009028605140a88e1b04d63c6c70a806705f204041d284bf0dde44cc35a4009a40a3c6c70a83591c0209c40a88e1b04d60be4080802f059600240d18e051c22156c70e8f3722f1156e25f922a88e312dc83742cb9e36385422081511c36005c701814b0126000c70b807d096e14b436d855b0f5a49c2004c0671fd61bcc92883450f22002412885b30fbd09c60a88e1b04d6005c7018f1b1c2a0d64700806705f20094014814b1c32353c2588e05034615c42ad85230a5a11c470b426b804a00a40a580d52046034c2588e1882a30544132d1711c1105461358e0d1e3638541388e1d0b721fdc0a582cb02a20d1413242cb9e3638541388e1d0b720d6470081ab0a1a0be4008427184d638341ac8e0103563c6c70a850d05f204040a582cb0b9a0e949018271068a38149088e1084e309ac70682cb0b9a0d6470081ab1e36385428682f9020243e40b18d4d04e234ea135c26b246910ae2dc801084d748dc1ac8e0103563c6c70a850d05f200442dc8e1d04d60e9604880932472382a135c3591c020be40d58e0f1e3638542868101029643e49018163068a45a470240119cea0044215401784d6005c70e83591c02069c0478f1b1c2a0be408080250052052c16585cd074a034c8b280f901fa34ec7028e1902c6126c7078f791fd6386c1a284ad8e6e38421d2c0171c3a0d6470081a7011e3c6c70a806705f2125c25c84bf09661bcc70b8e1b1c321e441f0850d0bb61092135c4ad1c220d1413583a4895b383413591711c123c6c70a83591c020094014814b1c2212b424b849b11be034c8e98d3b0fc23812256ce0d1c2248dc00b8e1d06b238040d3808f1e36385417c8101004a00a40a592030a1a386c25f8f5f0f1e48ac8ae80fe84d7351400bd1711c120d6470081a71e36385417c85b90952005c8eb8e10802f052c2568017246e3834132cdfd1c21005e78d8e15095245c470485b906b238040d3808f00ce0be437886f323421e447a682651c1a09ac0138d3b002e001c2158145237509961ac8e0122e238247078f1b1c2a12a40d382f9011e019c37891a10b7209948968e069e9b3c6c70a84a906b238040d382f9011e45c470485b9102112b678d8e15095245c470485b906b238040d3808f05f20d1440881519e3638541ac8e0102020094014814b01aa408c0698e19096212b470d81511c2d3c6e7a68f1b0ba6382278dd15d1a763d342d98f1b068a0d647008031235a384470780ad0356068c0d381411c36381470184bb076e42c4705901923661b448e251ad85f246b47a685b31c22475c78d8345074b052c1d251d785920b3c7068e0b246e43da8b4d1691c21471692b843b227146b68d691291c3146b6018849708aa44e28c1ce11233a382a7d6c02500523eb47085169876e494a7a6c0311e993c6e0188f1b1e9b116c21a4f1b9e3612ec70d83591c02125c0d584af1c32408c17c84b51c2e024c03386f1234216cc2e982431c113c6e018845b2271132e03f8007047d0d661ac84cb1a8b477c70e44cb86b2132c70687f785923842265c4cb1c120d643f2c2d31c2109ae91b85b925f209aa265c0310996127c2548e190fca3852265d237246a132c08d8e03011e0be41ac80d10062052c3fb8e150b7220441a2815a8fef4a8489c85b3087649ea265c35901a202f408d8e03023e047417c8031004a00a405681a90342386c7028e111ebe457438c82d31c3a34ec7068e09099638542bc9181087e386470984850a6a) (q (ReplayFast.packedGroup 6 0x18cc25c8610801311ec392400784ca383c00382bd04e63832003c00d000e002489491d28013001c8ae8009001a048c07f40098012001c00680bd029603f422f8e191c3a127470d84ad1c1d0026003834500123824894825f1c0200348ae8d3b1c32474c07e8e050fc23832004c0091c2a005c9418e18802f002470a849d093e386c70e85dd06b1002624d84a7002e3862003c0071c12384412f8e01001a457469d800902c6383c7028353238d00260a0825f1c02069c7018e11001249320a0ce11000e38240a0800d01aa457412a8d3a8283002416540079c22457469d825f1c02001c70781631c0a0edc0a840079c22097c700800d01aa457469d828b074e001c36b82cf0e3a38140d191550a760762003c00d01aa457469d807b0282000c00342cf876e383a145ce1102a3003405e814b07410506006825f1c02068c70291d30356386c06a915d1a761ef492b8e13235e151c70a40078282383412f8e01001a035405f915d1a7601943e491e323763cc4368920b000e495c94a843b083616cc21b8e148283384412f8e01001a03548ae8d3b01f238140d191a91c1e0d141da81410122023c8d2414184be380400680f91c0a068c07e8e1901aa02fc8ae8d3b00ca1f248dd86d1007e495c70984411bf23852007c57508e100360068e15001e050425d83e31c35050600781511c32003470a807322e2382424b915d1a76052c12f8e01034e06ac0d18e111c06386c702919d012e3d7c7058e1d0c6e0a2c0a0879f0aea4aea145c00d1c2a125c8b88e09001e097c7008e110296069c701809700e606ac70d8f5f1c3a054470c8637233a382c15e9237059e1b643a4828b1c1e09b470342cf82a238640068e1522ba34ec24b923702ee495c709843b07ce44e2059c7a70999003e0a88e190166003470a8073092e45c470482bd22ba34ec91b814b05f2382c0078e13007e110c47a80931c2e12d48ce8e10801f02cc0068e15092e45c470482bd22ba34ec91b806507ce0b3c8f180931c2e0e942d9800f087644ba1d2c00d1c2a024c70b84b50dd90b3e0068e15059e44e416781511c3202cc0068e15092e45c47049237097a12d470e8e170c6e024c21a85b311f2384217cc1511c3202cc0068e15092e45c470482bd22ba34ec91b80650296024487b91e30b66481c0bb8e1307ce0b3c7c984331c3a03446bb83a71b763842167d15d1a76054470c920702ee384c006844f1c2905de01f8443238505460068e15095e01cc8ae8d3b092e45c4704923702960e94708919d1c1605442d9855d1c2600fc0bb879b240e482c03d8141233105de17c800d1c2a12bc0a885b308660f5c1678e17016611ca0a8c2cf1c2e003470a84af029601cc1d28e11233a382c8b88e0903e602cc24b82bd0012406439391ed0f320a0423a852302ee05421d2c00d1c2a12bc0598073092e45c470482bd246e052c1d290f723050e9624b91711c120af491b82cf1c2e024c8ae8d3b00ca02cc37987a1001a385425782f90b6610cc1eb847285f3003422a8e14859f119c00691aa8167003470a80730296489c70e80b31c3612742518e191c2e477c8e640b3a44e38740068e150a8e384c0598e1903ef11540aac5cb243d02ce8ae8d3b007e02cc0068e15092e45c470484990886470c70b86d1059e258a0a0c3450012052c0a091ca801b055470c800d0012052c8d18e0502ae38040d58e1b096248aa006c0090296055c0aa8e1903ee003470e41f7892e45c47048e0102aa386415e9237029612a4215850d1ded0556208849722e2382415e915d1a7648dc0a5918102aa110424d8e1d05f2382c04c82d101a601bc70081f7074a01943e491e311ea1e2c368920b000e495c0a2823e83ef07dc70842f9a2e238248ae8d3b092e460470e841102aa002470882d705f207dc7009035012e380c0d492471c3507de16b814b034e380c04b81f701a50be68b88e0903e6024424d915d1a76110424b82bd246e0194004814b0f92478c3c586d12416495c11f814505f1125e8f58e0c88af11048e1439b87361b42228c2bf23c50fce24d843d2571055670a8e0907e6381c0aa8e1d230248d21f9c2bd00d6408c24b80090296463c70e84b9097e385c70d809307c2176c1f186f10f92478c8d086d123c210948f483450996216a1f1c1ab04be38020aac2bd05b212e470b84bf1c36176c0499023092e03440a581551a7600f431288f5034a38121acc45b21650b3e15e923700ca16cc00787c9093e172c70e42718b2216c2006d1eb1c1a383c16782611c1209b407b8d3b1c0e00f415e82711c0a48dc32084b30012052c233869902460d6470a800d00fe1b44906815721da38047058809074b181c0498e1686b3172c37683c90c020fcc2d8400d857a48dc004814b06b2106c0ab8e0102c6202492a800d07c50d660f682bd246e00240a5929523661b4492a816305f3055c70041238246005e00b8e1a859f383c91991eb1c1a383c13b826d1a76381c15e82711c0a1904259800908ce139c2b88e1b0246097c70088091c220b2e047924d1c0509c607d86410966486a135c3e708a1097e004814b02ad05463b08e028247129c70a84570a09005e2b8849702961582004cf1b1c2a005c7018009094e128424d8e1b1c2e3864008c57106dd002600b8e0306b2380417c8101004a00a40a581511c36048c12f80091c3a) (ReplayFast.packedGroup 6 0xb4475b4ecf95a22b142a78ae490a3025c4284e5f9cbe3b3c5d34e5da25239b40748e5ca253036c06e909ea2372a840ba8c6c9f5f02440478faea1ff3ff4737818d1f7943de57b8ad90a9e2b32772c66f1dc943ce884850289f713ec27c8034a1e3127c31b84d2a0a316447aacfc91a8d3cd6272864c9e3f011c7aa427f83e60b0413f4f119e6a4142711c72d1c461f62748ce910342069c78f4e919d223c42875d0f11bad21161c988448aa702642a9500f811e49820dbc1b70bb13c0e0708065057e12a48dd4edb8176033c2734ecf9776153c5cf4df39be634826c8c5450a8232d244fc06d009e403a374c49f0dd11f6601d80df02ca01ea3e0c0910576478a277c0fd09cd0d3e6be8e9c86431244086848c82f30a0c2cf8f0281632b8c57587c1072629d454e8309113e228c566869b051205e417b85fd09be193455f85e90c2a2bbc33c8587083636ec3ec874f0eca1fcc19184eb09da13bc10782150d761c4439a8f091b9205ec058827e82f32b8c575889f11462a741c88aaf072629d4566828915e63644107821515ee19d48758ecf22820d3c1fc90f31026206c3e687650ef216947848dc907520c842c4817905763b6a879c6750d421a8c30a854f15b241d624087249d9f1d343a7910f23fe1dcc35086a31b920eac1d4861f0c3a069483a434f8cea450471881270a0613cc4d58ad90a9e1a8c767834f103543ae1848aef0b0e3a7440987cd0e9e1fcc8758e309be31e5c2ef4d91872629d454e8acd15ee48843a6910f0cea4804351816f0a4a14fc20f8ad895c7102c11482708f832b3457187c11036488c57b47c19be20e448ed8aae8f2b106c33c869b0f961f4c3e087951b76364487f4df1872237c455750eb95de0fe4205888f15d5430e29c8baca16f14e45d44a65970629940ba8b6ea16306e40c247638ec6486284bcadd0a72340a56fcadf0a7234122e4c5c90c9941d60728cfea0df2a4409689e6a0d7299c29c8b90a04714e45e9501996c614e45304d71812a0ac2164c3a1059235c2709ce1307553cde1c8923b1e6d404e513853913553eb67d68a769fd7312c29c8a9e9fab2a3c29c8c229f9318c43924fb9843a089c01a4fad8a722ec27c1c3ab0ee61dd43a787ff1f713de60e38f829ec32dbc90c8b5c9ebb04b441e4f4d831e0eaa78dc12d1e3537c66f88ae28b8319b42e04f379faa0ac2712ce2517753cc685f90970c6e430a78dc1c70ea13c3e05481389e0f040c3b74f01809a1252190cf0907520eac0d083209def062c1d5415d823a0572772c6710cd62fe233ecbf70cfa3072713cce31a3538660d08e188f7b06843de478f837e1e3a214c4a7085111f623e8e269daf0e448094d4f81fa353a761c6ad22793ae624d926c8b37166c7614e5581ae395217dc2fb22353ad601c8f5c8e5b062c39644c38d0e130a74ac469226936963378da49d13036c8754e758cea3b92261c66b098538761f3914a9c3732a46608549196d0f9689783e50921386606c90b69c2f069c7834e15894615ac1e58ed710010ef61d883bd0d39142632e85088d8b1b148684e13a45a45ea706c5491c1938460a289189c1f1a647fd44978366125a48cc30f123138360e590fa9c170c3c4884e098b0a1692703d12f091935861278d608d7f185c3398d3a8287185c69d413f828604fc35f4e05836e0612701d21903164752700c1c71d6937f627a85b11d990c0635583009b77161c2de43d187221ab41e84d9b8cda01dc1fc918b0ffa07c43fd4d7784221f52193c5a71c720c9a68ccd1902ea2bd26b4d0f31bad353e259924e9a9b161c4a387e70f89351e308860b05a218ca6a2c6af207534ee74a863888a3185c2284cff8122483a66fc6171d3a1f9c2df46ff828a1bfa193c309064d2ce67ec8f4102c636ca169c2d304a10bae0f982ea91db23b452748f98a7e107a476c51d1671237e34a869c91bb05d490c48b5861e1fca42dc587102620543e687d720e90c861908389020a37241c483a521d9204624d84ce901308443e6874f20d6169a327c5850c9e22d430647f7859e1f96330902682d7019c032816a8fc345ec8c688070ad2476a3efcf290c211f3e0098d53073e24e23dec16511d91e861848f008f3f13cc24084150a050a2e2c882cf04e2250c02b82a3051506060c08187037214ba3cbcf7b22711e2e05e8d9a8e6f128c8e84231872608c447f4713822a1d82383c115035a1d8237fc12d02ce1c1c8b346f39e76199a378cce31a510d1e019828705a20d1a377c59f059d1b6602280d9031a46da35acd8d22d6350a1adc62d06b5191e1c988fe8c4b103428145dd838e39022edc68f02ce1b2c40245d78cd619bc67245d59a8e18ea2e6c393044a10722e4d12b056116c601880230271157604d84b72461156e7b58ef102c2377a2a1c54119fd141666f85491a09132e6838ce11a3112f62038520895b101c24a4497a276158223ac65d0cca0daa238c6190a421a041b543d185f60f4222fc5970b221802228c5870f9d10ae16090f687c70c1c7e443b98c2a0dea1dbc0e523290ed6882921904fe0e96389817a86e70c3c1acc1451ec10d4e80e82af0c2a237217cc4b724550b3e240861085973ae40e6428b815603c48ab4265891a124c12fc0f101550956331865b06d1054607284508297013c1dc414181ce150a091c38f06e5005e02c8f88801b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22645fa8b5f14fa265409689d291f333445f68b950d9e46340b788f9129122665e88b710ce20c1c8379184876b0c3c3388939073e46343fe87fb0c3e14fc3b28759220a48641a6834b02de06a408581f3083e463490c8525172238ac1da487d91322a8443e8bf10ce21a248c687fd0a7e1d9490c816f0a4a107c55a853b1a8a32da5f8ca1312721fec3ac8c3290fb22643388aa10d121ff43b2921902de2fc48c6853f083e21f461dcabd02ea32f243ec7f90fba21f25f8c76524322b0463b818f23a922665f88bf519722262619ce0b19692a8661d8c3f1aa62a846194d5585e6247c42a4d53a31a153c6184cb98ff20e7c30a8cb8998f165c16747dd861e19ac1cf910b23aa1ff43fd88070fba06943b287590ef212ac882834b075203942154cbb8c2a41d265cd07517dd2fae170912295430e7c3fc861520ea30e24a4cd6b197124e6345917b0ce22fd2317c62f0c62034a064c0c90e4924de1c79088926714ec5c9492f872a1a72492c5871b351bfe0e486fe9207274c7ed8b5e91ff331c29d8abc91ef199480448f3838e0eb2478c53b1991239e55c853b1985145627585250a292396550853b18dd2366548853b1869228609286250069226653e853917d5224e548853918650bd617a80d290fb2a8429c8c6c8cff19943318ecd0c4a19fa43dc0bf019e077a436c2110f41216e0e8916f1c1521665e88b1b1b322dc2428ccc50a6e32ea41fc0f5011120de6d08b96905b19843328df0903f14ec55f4013802643ca2a9c0130aa51f7e009885089f7004c27d471980263ee2178c01305e11bce00987de8463004c11846478026191a2aec0130ab9104e00984128cff004c379435b80260d6a2dbc0132399005e009801689c3004c7ad44d58026240a223c0131f190f1e0098f8883f3004c0fc43c580263cea1ddc01309c10ee600988fe86ef004c79c433780261352189c0131d910c4600985b68473004c91f41e980261c620e6c0131bf507160098f5e81a7004c0694035802600d20b4c0132211032e134864c819344bc2ef40b9884614ca039c27b0c1901c62408e8f0a6501be0098f2880db004c773406384f60ee2012cf4b02ad004e009851d06ed006e21f90668027018c00980cb0192006c012813900da018c03782388027018c11c801300df146c41f401380de032c1bc88e70026018c11c80710a362392038c013038a0f8c895883680df006c012806302720324450894911b209cc42c80c9019601c403788f103860eec1b386ff11e501b61e288f080c70324065837f071e018c134834280c7032c064806304d21c3a031c01b01960dfc05c80c905e602ac039806f00da004c0318859129223cc6a981451ece35e471480391d6a1b4c3bf84071eca031e1ec83fe80c7239c009868d10061fec40286c90eb21b2c03188e5078e21b2031c063105a0f1c41f40638026049c065837f018e05a403181c58a3621ea0b4c0130386059c0a2851b1249018e009812700c64af428d8501103e249442d8911028a0f64189831102ce05a40e281e8818f032c1bf80b9018e01c4037806d039a07842908b39257a14ec06480cb05fe0b6444c863b0b7217bc44940c9866e03248954337819221f46a940c981920cdc065838f06fe1abc2be83d4866f032c1c780c908ce111a064c0c908c6032c19b80b900360dfc33f80ab09290cde89580c98a420cdc0648d5291c7142428140c9819221f6065807100da004c41f8837124a21f4472837904f224e447b82091ca121f688687fb0eb221de18389108193032c35780c9018e0e3c091837f1d250cde6a981270a42032c3578025003621dc19b8583027221f40e1822d11c6004c41f92c10bb5238e065838f1fde422430043378a4221dc06586af004a006c09c8575066d21f606580250036238a43bc0cb00e201b4012801b11c609e2438cfcf206615ac81848279b2e37842b58dde8cff032c038806d05e619fa1abd1b30da20d5a165c10b0595109624d84248f6300e43f742cb8a4605ea065c7b10a36147c16587b12256032c1ba851b039a35cc41388770f62146c0e6887d105a05140e892af10e1209e1e387b18196004c43b883f0f620dd41c088e5126e359441349298cca140a3e7d0890a411ec63e78013126620dc8968929024e004c49b866d0d1a1fec3fe874f0f9a23dc9108309041209143368013125e161c3d88fbf1c6124a600987cf126644b449b866d0d1a1ff43a78837228223da3e7c0cb0f9e17bc6a9838122591f3e0098d550bde24a434387ce9253004c30a8d63231a153c2cb92fd1251358e2f789389aab17bc492485d9f1e4412421c127048902b6056807c8cff089413c40cb9aaa146c0e680cb0cfe21644218d6310b9032e065912b1aa9261e3558fd08197355406380b90196146c0f340cb9aaa19fc43b80cb018e01bc03692bd0a3607340e88f23130e252428685610841261e0e681d123aa35cc4c392a49aab19fc43b8d53104e177441f49358a06199419e485b80de01b48a7467f9e0a17ec2fa8d890bfe01b46aa8677002624d4497867f1a86205c364863b05b217b442d89328cff01cc03886150c2e19fc4994d558bfe35526c4c5ff1b11450e2c3841b0b4a42743e2512d8a3a08e2751c5871d45245e97e8661200521de43b8917078f146c1e3512b8a3608e2473c66f0ce2239a894c60b0c22) (ReplayFast.packedGroup 6 0x14c2132c42d216e147c3428135071e21bc169821f06fe3b9c2008ec306620894115866707ea0992216c135071e21bc169821f06fe3b9c85b842d1d861004115841307ed14162828d150a8233ea387c5051a451bc667186f11c4e150468042d3a16e0dfc8a482d3071e0d0c32f8663062e1c3c437889f08121994043814b07ed0b4e85b837f22921c3c18b90bd04f217bc16950bd86fe4524387886f216e0e3c1a1840905e6410c2338494a14b1fb41e7456f899215ba7b1d0eb1ec53ce604a809b016e031479c4de79cfe01ba2e9c5d304f10fde23f83f684a70da412983ce9b7306e431742d385a636e41284de59bca379c21f844321cd37968718de50882437a1efc1c507bd37ae22184412149376683c8dd89a6331646988a37181a0dcc6794de79bce10f46f550b7a16e42f2861d113231a28ea85ecd450a4142de1c7890aa0db343c2a78cf49ef73dec6d94355849e0d52831ca1d144e153c5224db99b720f3a670c3c519c1418623f912891eb47f447a80d71cd93e6642c8a109ef7415c220905a801b003430642d185a20a1a764ce1b223a00342ce91309c371834307809b00dd37668fb83429b23035c06f8e448037006c6c847978b9e1e5a6dcc0bd019a07821aac38f062a1a0c1b48399062a1a0c1aa4db78b9e3dec89887969b2336dc6de4c339866386c6c88cca9b6f36dc21e8db88037006c221844120c5006e00d906c9ba300ec01c80069b9f373c21e8dd09a4f4824044813706851b163628dd91f32377a675c50108063b222a1c1ed200a4182265c54309952a1e29d8a8699c32f4419e44cb99d6349c2a784ca8a8733842a184ca9bb34b9c21e8dd8a15703448fd506f8136123a4c4d2e521b10d2689d8988846308c41a4506789fe199a4a9c8bd12a540ee23e8376897b12f48064ef79e123bdc8a0503984120a5a119c20912f1088e122840b044608cc0094fef83320eaa7dcc0e709993ed68618a72828f051c1a64f8f94c614e45b949339266299a764cec906793e3613d9104923f0bdc48f4d938f1607326b6c15b1b4606bc42f491f855e0adc881891e992335d46e088438412210a2c9c22d081f405c8518593048910164d28ac71c162a62118c405081e140411848299b2635b44148c909d9319947644f358d563cd276bc0e921e119f6337867c83af039c0eb491b89be12521afc6a91dad05761af815c827f019c09f410f821e246a374c4bf20710b3615f86e884630b3411843e38ce20f8a0a0c1a5028115e6162857883af06940eb458987f616242d24d93955226940e88adc904b364c4128a6c9e1f42dc537411982323c3a416c9db025a2a12176c65d1059093612682ed04f1203e053880e9f13199427b84f506260cfa7afcbff0a6e301a7adca3b193617745764f4b8a72300a79dd0ab0a6e14e45724f3989ce123a794c5370a762b4a782c33f1d9b19947668ec89df72a1429c8bfc963b292c29c8b1c9dcf2f441898342961f292429d8b0e9d930c5c5e8862507893b0e1bf838f0cca13dc27a806c9d2728ac29d89a49d1f14ec5174ae195c214e46834d898a7628ca66eccdd1b11388e7da90bd1bae43047f98ee9116714a471145058a0a15144594a6594ca3d82204c40908020f12743cbe9190a30bc7058a089a331d943bc885c90b31a1c42c4c679a32319a6fdc66b0d4114d627d817f0a690ede1d481a5076d37ce12a80249be313ec2974595872e0d9a2c9c5930b2a2f426d8c99f038e072c5164d9b8a82348a271ce870ac1136627184d901a5366639c83209b2f14ec5644d899be6340a102c2050c1d35ce279841486ab0d541b6473981761ce26b5c4f30ccd358e02785029aa705a42704d51825a3b3a1aac31506aa055c089833c97a304dc5e84cc187ce0f2265bcf6b02c6377a655c5630b0531de29d8ac0987706fc0694bdb8a9e46225e8c13500692ad60ee837905fa0f3a53ecbc114763f3462e498b955214e4644493982260db249bcd431b620ea2478c47f04c90c96192885917e6240c55f88f1187a0c3c66c8677199e3b0c5088b3d1966051449b8b9923b2363a481c85919b22afc61e8539127232fa42cc3251316240c53e917b0ffa1fec3b28ab510b248643af817514160dcc6544859986e2364761893710b12ad6548899d06e62aca53ec903064a262c5608d51187e2b041878a13196a24443ad874f0eca387c90c8b9b02de05d4660841f0aea3bea481c32513162fd48bd87fd0e9e29f45e886ad2076240a4c5c32517b631dc55a917b231a32ac3fe87fb100e1d943af87792432262c0ba8c6d1bd232da55acbdb22f61ff43fd876518761d7c90c8ab5223531de63b8c3e9aa314ec6654c7798ee2b048858cb9a3aa1ff43b2818f24312f6e53e8bdb1c82071c4e94cab983e2a446a88c349877307c5488d6513cd30ce70d85450a9e32aa5f8c1c306012ad68ea8aa1a31a070c4a4c53f06010c961928cd917e630f455f8539197e284465988f9828a0c3c47c891092732fcc63a887d038e28423afd10f23fe1d7c8bb48f98eb624343b2875f8a7e1d7c90c4899828a153c486487da1f61d8c29f875f82de107a1dace750ebe382a192c87d113223e44a4830f154224e48c687fd0a7e1d9490c816f083e30ec8c6853f12721ff43b2921902de107c3a7830f076a14e40c9832517212a863388ac1173646140968a129293)) (q (ReplayFast.packedGroup 6 0xe04041833f06833f4428d86b0867f08c47398083067e0d041ac8a43194a306c6b28af486b3020c1188e73067e0d041ac8d312316368470987fd100e1d943bc83a901ca073c1dc91050716063c54443b993e6071c54d435997ca30ac502837319010d06041868b0ffa1fec40387cd221e1de474e83410b0e16941fc835507520eac17089b9038e297a1aac79f1b510cfe739833f06aa317c60987dd19390cfe7398865067d0d561aa868b100e1de41d482e116261f7459143559852280c5f1837318fd0d0664d8e5716a10cfe6508b571cae34d219ec321017a0d0c102432b8a7e185448b42318bde070611283810c02089413b8083044a09b4195839d07020704197890304c208c427e85971da6103447483b90c8e0f1434d86670b86173c392860d25fa1214244847b04f620c419f8287005e061c19e8b5b18d234e465390fd18390cf619e8a9d159a2b641da8a8a867b0e741aa819b032638f2118c5970a06197427a84f702b2032430a83c91bca15fc260833d04622fdc69d41c1844a020c1c0868f0ff61d643fe87650f9a09b4195890304c20cbc0e084fd1da610341a088e9078a12142e1872486830fe42cb8ed3081a23a41dc86471d9a1a6c33385c30b9e1c9430692fd091211ec13d8831050e00bc0c3834106b219542d2840515090d661c38a93153e29e41ac899886830e7472381c3253e39041988e871e2e0e2c882817517b907062cb839d201a140c32e84f509ee05640c380c911d20f243188de50ae215f40e083ba86570894136832f01060e0419583351206165c1a085cf073a140442b8de4846308c4520457f9ee235ec21f8f7288672bdc29c8d1a867b340419e8a44867f287433e8a45135627d4513906302ea3caa19ec14518390cbe11283810a410926848843300660cf2112c59f080e09242fd8224865b121471142258b3e092419785f3081a3b4c1fc832d010608941ce869b1206148472184df1dfa1a146b68f89078a199c19f82090196180c248826f1e923e7c180853f0afe28f450e841b2175182e7d08a148b3f0b1c197c32d0b3e089428e8249026e04d419786851c8601bc833459f8492166e2fe84ff8bf61482196c5e90491014e029808884930cb42038248865b092428f84ff058f0b1c19644ff844a166c1978137026a13fc342866704cb167c132459b8bde09221fbc34717a10b1e10f822b0c090926163851d04910e4e1a3803484930e4c124840b0c010e4e12483f70c010cb6494833e84930b1c11288e901060e4c34d82491f12140c2cd832d0c1611ec24084851062485433f4831819a1e2c655467f8b2e170c306460b8b2e3f2490a86108b3709244748f04849308941c9832f067204dc33f859b0492020c28085d30c1609e233fc59711d205a42e1860d04020a1c7c580bd1dfd0b1e1128393058e087c33f8e7f04560ce4041839d1da60bd418985350ab208b41048f3b0a0a430229ac481200614d4387ce7b1b3119fe10f83930bda165c18b84810ab244bc041822d120639fc196822b043e0ce4104839d002605a41fc84850cce19a433f86f11e76444c66e467f84de0cc2302c2f50a050b1e163833f1cfe3b321aacef51df211046af42d59ade124a163c605044a020c1c98137026a39fc1ce806f05aa0b1c8f29135011209d424883430e7212047988354858f09e428082c70ba5182e8f2913509290b568818de71c360b5400646058bda14822e9d043060603f424a426580de099404c8e1a8b3b3a6c27d85308aff3b94861450589960cec4a68cdc885f03446b3442d8b0e16f484e85a687ef08b4138437f8b3a0d1e1a3842c868702f405f863284cb01bc30280c304c90cf62ce84828677141438743319bda43a422090ee863334bc6998e9d1a550c5e30882d10c1509365208a3d1f0a28e2112c2250a36093217ac661219605a2129ccdd1a2214dc690424d844a17f411280830a3e4a72118cc19028a33f2112c2251a4e0d0c07b804d016e3764126833b067a087c1188bd0849b0894693865f016e19fc1128d2701ee013405b8085078a0d0c6ec8231817602fc280847d127a32aa112c22501060e7406080b703be20c42808fc0844b0cc40418343130e147411889030c0208942bf8fd0844b08941268845255a14044b3831717a20c643328083073a094c0c3869d10ae15cc36281c10ba610bc17a4331866233ac49a4331826a0dfc1898331043e0d0c28e850109fe04dc03786670d0a36dc1fb437f86fe0cea1a1c083068602dc8728d27117a4aa40f18d69109e14dc4244831a552025404b8f9f1c8e20c2437c9ab0a7628c21a1c34310de08942f4891e90df0d0c0418fd10d2a1ac2219c4331f264244068820486870d0c115821f19c2184e20188f089073cfc30542538062094a23fc0cd01760c0a204c0bd017e0a1c319860c871f36c4501434386760d0c1bfc31717a2198c32f866520c10d5626590c085a71674216429b850e0032129c4831559048e25a8612810735141bf825305a6089485b838f067a048c04186650812140a129d0b70bfa094a132c59d1c3644c43194253826a0dfc132835505a608ac112821f04a6196c14d442d88fe184214dc29b072e456c006429b85360d9c200c2010496003214dcfed02ae0f3c066829b1d91094e1bf826505a60cc4129839902ae09641b6425384a63fb41b543f59d06) (ReplayFast.packedGroup 6 0xf1c6f842f5985e2e345048fdb15610b262758888858f0de41e8422b89e608ac6b54285835e0d9a12bc6af19ee160a124c1bd083d08b65be8e9d16f107760ee835a845717641fa421fa52e39647c583ce842f120497e8d47097e033c05c4207a11e3f920e0d0bb217e11046eb413789024bf46a38343026b12cc190402783da401401340cba33247bc13f40c98b2e0322041c4eb1d6101e67949096806707041ba8315068e00cc28f80790066070434085fb062a0e0473f8083026a04dc20e4083806607042fd80791cfe17341bf843501061a0418a83810bea40bc1638f890412087c115831307f2199c19a83f704ae161413482590ab20da483883a101a2139c06588ff1866081c2d487cb1e762594428420783c620a459d8c7105c23fc2065c0cb154a16a43e987c70f96443c1038ae10a762b2c57a8ed115ad081e79d85051d3a2b7c6d8856e819715640f1882904a6229a03cc51d006501be6ea8deb1b9d01b61dd8490806707042e6822d0bfa0c541ba808300f204d409b839d072601bc019821f048e081c036869b042d01e611681c1062a0dd42e6902f043e08ac17a80790902409c24182590c32208a03cc1c106ea40bc10f822b058e0fe4104917f0d36173411685fd0492164c041831500f20e4c29084df04de032c30a862b04b210140a982c90ac60da433482850b561f2c88786a108650a166998ccf20da0cc2132c51b1c4108b611681c106ea17340418135026e0e741328393043e103c142422d83820dd4817822d058e101c30043f782a6451c7d4425784ae0fdc044447d816e0222216c41b0859107603790090cce091c17a407980f217340e040798b2601e2197c03d08ad01e603c85e9065d0fde8388368877316147df432f877208ac10f81c1065e020c1c9813507ed0e4e1ce839287ef0ee412c84c30d12020c0e083b90412087c11582f500f20cbc2fe82c707f245fc34d86870a42137c065862d050e0fdc18a8e430726101431581530ac60c040e186150ffa1fec3e6910f1c8216ac64d8c891c9a31f21fbc2cf07ee0952202c509024a38141b343b98382107434d8315065e40bc03c8083026e04d42fe839d072601bc1238207042f0ee430386430c82085c13c43b98772410c3258e34872701bc1c943f79a92342429843b98c9a44d413c439d8182439486581571f490e1e2408aac80f3070418a832f00f20d1e341824f0b2e402203cc083068e087c11583b9041211f409a84c30d121ff43e680791316184c1ce803480f3130c34487fb221e1ff43e68079080a3cb203cc079214e16141c383f688fb082430283f909861a243fe87fb0f9a443c2d58f2d131610162028e9d15d2177451b440595ce28d47008cf0877313cc1a3821f03820cbc18a80830902409c80183170c32196c1b6836b049634221cec3871f820fe4447434783820cbc8178135026e1a1c13290cb050b40bc18a8083068e2f4412382070c020a1420385d308da09e21c3c8970a7225521acc66f0cda33c21aac585062d0d0630b8ea4866b13ec29a43338a722a6a13ed21904fa4412197c37503810c6626f92ee84633a3c4d44225936614ec4c941c18b2608c40e08987065e0c641128381066634cc1128381148a2bdc60e8c69038217a469b867b0b0e071c1d587630ee605bc0ba88b51a3613a4813433386820c641128381065e0ccc54581c7075614e43b88c01221e2fdc186832b0d450cce1a08319044a0cbc0e0823101060e741c0835506b229748448333066a0c3c1c381c3060214fc8bb890d1026206c0af87650ef2217476043878cee1d8c87d830d0a4a14fc30a891715b10d6618786770aca071c1d5876321f60c343b987750ee23fa40b9817509561f343b2875d221e4414705827b0aa2193c3df8cf50b4a22d41ee84f086ab2a740e390fb1db214fc30a8539122e31221a0c22507020cbc18c823101060e740e09089066a27d44f089ab0a72289c2f48a3d08fa146c43e8a1d086a240c0cc841b1de90cbe0e082310d563f440e083190bd20d0419789e3182e2a347bc918a865f0d5419783591aca297c578918b1b421ff468c880686b33594576432f935a0cbc51f435593ee359454f4341838208c418c833f9542384a197ccb923150c6618c8083044a0e045578c2d194e2f9c5038539191a23e464143198382020c18c8c9b0bd2328403b83f906a90c660e080830bd20c6453d8be117c601dc1fc85390f3e2f7218cc083044a070411885e906320cbc1b98aa3010608940e082310bd20c641978767243205bc882827b06e605d43fb8c78865f266c4e88a030a72462c4fe875f0ff50c666138c2900ee0fe48448fd5066a403213ec27b02de1fda118c1c10bfa0cba10bd1e5092107062c982310382020c1128381067e0d0421d831f042e29046518c1918ca146c692885b19f9085e10b8c691a6e26446998b5b131a329c60e858705c219ec7a283a904fa1dcc3e68765116a429c447921907ba084c088877c842f0e1c18c8359077219cc30b8e9d0b0e25344098815102e1f343eb86c9111e16fc2de8ea5009607b406382170e461e0a1dccc1516aa0c3c17083a925921dcc3b887650ebe0e242928d1286b3318459386171d3a454c752431986320d645a74387993e32645f38b33185a185c74e894d061e204c40b87650d9238fc1c3435997d6206a19fc1c1044a))) (q (q (ReplayFast.packedGroup 6 0xcc03940838a360e32039c083060a072c144818f03e619c46e0868b100e1de40a38fef0ce21a2c3fe874f1c3e1fec3ac8dc11aea083c10a89e505ea1d942af874f1c3e0c1c3388073220a486474b834d0b0a09fc0b887f3021e1cd20a3c3050ce21a2c40387790ff61d6488787fd0eca370418382891d2e0b041aa827d220a48643ed85871b3e149c0a34355953e2a6c4398432858319c434587fb221e2ac45478355155507ce0c781cb0512020c0f9822d8ffa1a3a0f9c1f3045a0b048118f4b05d313d48bd42c1845a1d9453c8a8d150246342928f08845b1a3c0f988070ef208b427a87cd07722f62116c7650e9e07cc5448a79151a21ac1d583a9231a0e7c6e4922101ca0b7c0d2861d041e33fa0f9c30517d22f3c53d8995025a27420c7c1cb05120c1404187f10d161ff43fd88070eca443c3ac877905d20e941168f8f220a4864800830f1fd20eac1d4806903e60b040728cff031e29dc539861d1a8508b6240827d16f62df41cf841d04590e965c68b6f1ec22994039816f0fc90ba63f8868b0ff6443c5b69189073e14fc30a89172031072e182808309d21a2c3fe87fb100e1d3c3b2910f0eb21de40e58fc705d237041d283ab0332297c4308a5b08673a7421943a5966a2c6459783558b2e01ca174ca4916163bdc58441cb81060c14274868b100e1de43fe87650ff6072c1748a65074a0d547a69218874b29cc7508a4685d31d94174827d06ab2dec72b8afa85d32e343af8b6e83972d745b58e5715f1051e54a8ac3220a4864800814704fe04141d24083860a0d54041859f039618d479d828905d2170c29d918d1d4e15144d045c3860a2a92174d17b100e1de43fe874f060a3c2c8c6839f064612ac2e183a90756039415f81a5039e0ba469e8743120a24043e445c3984a2f7c5538c8702ea1b3a0e5c7f10d161fec88787fd0eca29942e781cb17622df453b88dd16d9072e0e585c28b9f2e9c5b28a6d11ba2dd22e1ca611f8a29aa2cfc687010612047cb8e730d161ff43e684f30f3e3e8481383f903721a14704822a8657350c19591768107146c1aa83050d56170c739855109be1a2c04185c31ce61a2c3fe87650aa2168442c859f1a8218541cf85cf0ba613ac6d785870a722bc22e9cc4511ba2b3a2e7cbf9182e16f62c38da48b3f39cc34588070ef21fec88787fd0eca1d3c26f86ab060a167c6e085bd126e2b6c7018c4a8b7b322c4928c228b3f16f45ee4083900e1de43fd910f0ffa1d94739859f14ca020c2e7893711ba2df22e7cb6d17b62d822e1c4df0d5618a446245bd97a63bdc540459f900e1de43fd910f17622d8c49b8b828aa3390c26f86ab09021a748ab849100b2029c15582a50c9a1fdc379817f06b50d5627485bd0b86154434587fd0f9a0d542cf45c389d216f434587fd0b860d4c2e6c4f311d6400a2e1c7cd1c560d546fa44e98cd619c427487f08b7b0c142d4c6ab125d167e7e38fac8b27363457e430580660c142c9854d0722389434e859f12f2082415a8f3b0a7613cc2409027200631540dc8925101e348c31787248b3f22ac54f8a8d1aea0824492880f15e23cec2cb84f3204e400c6dc92fc8b27164c1828fc7162e297c3388da7025a26e22c9c3050b25020e5318a6114d629c4534830f0105164e3f8868b0ffa3eb43e6835589e612043cf8aad07f200bc1aa85a48aa32d3429d8a5e89d33f1c58b44e38c2a365220ec6150e490c160198304871b120427984071f42409c0dc84e2860b10748bd87fd0eca15441828df51f8e35d4104835307220bcc1578f8d188d0d4e1a985370a7229521a9cb430a76294a182c55109d210748bd88030d921ff43b2874f074e164c1c88f5f1bea25e410487f90b3e0d4c13d8c4722820e340c983050a6e2a022cfca8715bd164e587857f9c5637d22a8d17b0ffa1f341dc45358b2e15ba274c0330bd21ab489e841d22f61ff42a88fc7161e1d3c274853b0a72387c5a184f30a6915468bd87fd0f9a37d41dcc4f30afe0ee43cf4535a2f61ff43b2902702de164a274c41d22f61fec3fe876514aa29645248a470b0e367c29b84e914a6409c0b79219149510762a6853522f61ff46a2874f083a165c2a885390b3e01cc2d48fc71c3e26ba2d4c56f16e5167e2cf8fc70ade2c322cfcb630adf13cc2bf45518ade01cc2a8457fa5fa400c30a8f248aa3292c7158a6280e745ec3fe8765073e441430a8072883b45ec3fe8d450eca1d3c2a885390afe10748b38fc71c3e064c2c9d219135d10768bd87fb0b2610745d5875f16f110762d0841d0a3621622c9cb7b0ebe3ed22bfd17b0ff6443c2bf8fc716262494584457f96d62d8c5b4894709e641ca2a8cd450ade16842bf8d751f8e47043fc85508aff29c43fc8a728adf29247158a608a6b390c29a455194b6218c29ac4df1b2a18540ee894903a5072e0e58e128a0b152456141dd83b6077227ac7fd100e1d3c3b287791ded138613d84e089e319ac56744e18c2a4072241c59709c110ce6ba8307073e3df41d4917722a218740d58def23a910768bd88030d921f442c380771c9210f43e244058b0e38ba1fbc379049e3584786924687a33b4c450410f80ce043a0ffc03303fd0f1e073911e873b0e9c6d8439381a241421c0c1a10db10dfe0d6841e86eb20243fe43699c724ba21a3c2bf0d850cd645e84f309c10cc672f91888627) (ReplayFast.packedGroup 6 0x78c29086810496123424a86c500aa05a409c8d5906ee044c789836b0c0618242e783a11a1230cc0cf8de1214240cc21090d31f5e437401e8f02827709641318247043e0c1409d421f84ba09646fe808503c6098c29086810496091c2068169006a0ddc33385cf043e15640928361065a15640f182570912388a142c55903c63ddc917850f050a397c50a895d1aa10a164c48de084af124430482b084a712cc319421f9a9211c20fcc085049e0e5446f8600810b017c2fb808500bd04ee0308012810b0de4042854d0be607e2042c5f50a41017e038851b00bd01c602f846d00be17bc038805f010a0de41268653077a049c1bc82ff05b217fc1b3813b1fda36b412480cf037a447421d845b02461bc450a833b1cbe132c26185db107a142c468856b0c2e3152091cde11ffa417486e90d301be15e207fd025136d021612e807180be17fc1bc80850bfa09e40388399049a194c6d68209068a40542cf8559043e048c07f8f2e849b19742e9421fa27607840c2901f01f638842ac80ff2142436486e8fbd231a18dc63340ff86763684129408586f20214038805f06c60d741238399072e17fc07f41238ab21bc4210824c81ff40542cf83a704b203fc1c88855055e01540b486670c120cdc39440ff8402156409380ff2222137414286f10986087a07fc46709590216038805f010a1ae41cc85ff06f20e9c25e8185063502161df807180be0de41e780851e4201c41b3408586f2017c0428fa508ea03fc0918653024e0de41e7837f0bfe096442a805512e63c4c3348e21043f37d48c38c468247017c07f837904960f3c12c88552276073207fc379010a3e942fe8400810b0de41e781af02ae047c038cfed0ca5017e038821f06f2017c127839901fe3674284822b063a02141bb81391da503fe3418597004901c602f8071051e087c1cc80ff043e0e6402f824f06f201c4357828f13060e5c34181cb22b60bf409140ff86f21abc4c186830396093c13c82351d02007c02d815711c5017e10f807100be0a3c07f827501fe095c1bc86af13060e641cb860107be3cd407b885f19ee13cc16082ef22b6207437442ef86f2212c16742c189e613a207fc25707320e5c1bc835b0d5e260c1ea82790c9218041ef84e510be03fc67b86ef0bd5095e12e83790d5e260c1b1835d07320e5c30083df04ae3cd46b586150c0635cc1aa82ef0582130c1cf868914760dd44e742c186f20b0451c42ef936e0e7c4dc428f80e2087c1d9911884d300bc00f8234843f01c435783791d3e017c10f83cf05de0d7c2d98683049e0fdc6b081cb1e1a160c1438157019e067c6fe83a52272121c13a82691bae36441d883c1051e4214253907e851f1f6c732828f20510f0682b84a720b90ec6829842b20f90d7e1bc83cf06b70bfc300421f80e20de40ed821f0d06093c6f98d60843f01c41bc805f06b61802038c52100bf1474038805f043d08ae044809d1ac5017e6ad839906f21a041cb81cb22b6017c11583b1121508ae1bc8681045606142ac85fb0bda0e9c13c8a831f2a0034331884b1efe260400f88af01120f0483280d510e223bc31783ed106a159a142d0a1021e18ba038c21f072e0a14038431b8ab23e7c50a8de11ffa3ef43858ef2850b1aa41bc913b130604d2038c21f04ba096411b8399072e1aa41bc807110aa07344c1407187320e5c06980d51ed217ec2f6863306f21a040e583a722b618bc038860d0b0a0cec26585951e75087e1af85fb0bda1a041bc831b0c0a15541428255019a087c006431b8bf6092c2f6837904ba0f3c89d8633092e09641af8201074e0c6c3068fa5209a3fb406a8ee90c5e285472f812d1d9e141479d462fa14242141f690328a0b151428246138e320ac22cac67319bd136e661841b1a3901be703806e87bf034c26d83df10bd095e27282568acf294c528854f14bd135e40c89468537258c7a38efd091904de2c8813683f317942058e610b2209c414d84d7045e03346d681f88a6739242b3894689af10042ca829a80bf1a040e58605046a017c6da441d8d061072142c2850aa9048e2cb862f01a6048c2ef447b8b623872160c2ff058217ec35780330bd217f41ad9089072e0efc30984e504ae40341fc8355147a26dc50e8a110f2a4ba44e6435b85fe0b043578ab506b6489209ac0bf08f604d410240718902400c299865d0cca1864038836a8457135c115461381a60d6c6c0820486ff125c1bf431b8492184c1b34179863605e2309cfa50801155678a8e708173155423c80b889af1984425861907e90c8605f847b09ae0c821aac6af0a9a0bfc26f864d03ba0f3c1808355038a13cc2409027082a39f430c80eb1f3d0d5635783cf0fd20e5c1dd858304ae0d52216c2110859181634085d38cc223da124c6190492167a2e7c4f30aa6400c81386630c3245b41b5425f8a92353202bc05704bd0f9689783e50925170e240912882f308740bc4553a0064bf416790270e7206e42a9459f89e60fd2274c619204d0086240915712860c5c010825e8867016c11a441d9b3a044c7bf43a58d06165c0e58316871b14948c44355a3ba0c821a6c66b1b050c16054801285eb1254249847b09dd0b060ed87e884fb3ec485480d283e702646b841cb805e0c6c1238f7e831f497492b4183a47a3ad20b8c6870a41051e0c18502821f03a40708dde80e7)) (q (ReplayFast.packedGroup 6 0x2e046805d20b6417424e83b30ef605040058087084311cc82c408780ca36cc043912e876703ec02e905b01aa49da07ececb07ee416207dc0fb0876017482d80bf084209ac2e590550766424407a80eb20b2412472980fd0dba10ae3bd91f2884303ec05f905f084237e482a44218842417402e905b093e03542218db301ea03ac07990491ca63f6431b80fd0ad63b8a210c05d20b6127c07d843b01aa02fc05d8547225e415482c91390886024c01880231b6644dc07a80eb02ae3f648248e531e8203f415f80670346479a07dc05d20b603547bd905701ea03ac079806b093641247298fd9011a03f436f80fb20be0afc1efd243077706840d181f79f4604ce30c8f4081f703d4824805d20b6126c0758e5301fa1b743bd80fb0266416207dc0f52092181c81f80fb241a43b207ec74501f709bc80d40f18c0e40fa02ec0f101ee394c6d983df1fca0eec82f80f701f63f640788e5301fa412406a86d30dbe07dc8258ecb1b6600e4210888100ba1d14051901b05120a342d781fb207d108621d815487ef06347d181150de907de1dd905f01f63f640788e5320963b2c0fb905707be0eec82f80bb0da2414c3c7905d002a36b47a043df81ee36cc07d8fd901760fda1ddc0f71b6603c4729803901f63f6406a83df084241742158881077601f4219cb3902ca492476543bb8856415c254842120ba03f482482bf01ee36cc03280f11ca6023407d8fd901aa1b441dd87c903423e8a215c42120ba03f482482bf01ee36cc03280f11ca600e407d8fd908aa10ac8979059094a3b1c7d183bb1fc910861ef80fd20920afc07b8db300ca03c47298039011a03ec7ec80d5017612ac0d287bb240e119c210888124a210ae07b80fb017e02ec72d8b38884336cc7ec84019caa0fde59c83ed82ca0fb21ddc6d101fa412415f80f71b6601940788e53011a03ec7ec80d507761f2482981a31e82046c92643bb817602f405b84a520b214b41dd913e87bf113482b84a901fa412415f80f71b6601940788e530072023407d8fd901aa02ec1ef87bb240e49443ec83f596720fb66d68eca87bf03ec7ec81a520ba15c439c43d58a023b2a1d9cdb320b63dec22186ed20a90e3e7ec8db3167205943958eca85df1204177412590f61e2c3ef904d02490bf617e838e8447428c11143a1874231821d2d141108648821d0c3a507410ec62798386874b0c7c1d28c9f178a2bbc78d8a3c875f136442343a598c200cc5e283a5182a33e451e8aef1c3e1d343ac8e0a874b00cc4c28084874300cc5e2439d87b61cdc75d80a0872712c461d437f8cc2198c09243758cda3a8c8c5436d84ea378c2dc825d1b650c5e2918558840b00cc8518084805700cc042802b0066007401490a302720c5c1b68e4304090db61c882b2840b00ac1cb80c50136026478c8204862f025404b837900660bfc17991b1115e224444e886910c622ac1088e2b129a22942f6889680571abc1bc8e9f06f200cc042802b0052026c06081571f4a0c5a1b5c591202d0d861b08abc86c734fc8a0436186c2335466b917b0ff6443c8c4853f0a723ecc65e43618a3a23fa1afcd7d244504661b0836d196232d41b58c6b06c632b418f835f195e0dfc114883306ea17d43578cb31076091429f811918650dfe559835f06c632b429c813719510dd61b5913d18d50db61b185f319590dae65a8c3106be3aa41b586a110360d6c559436b86c632b41af8caf0c2a185c658837b04f617c469e8cb286c70d7c6578cb51d5230c41b1836d06d632c21b6c3090b0e3a741a786bf1026206c2b687cd0e9e1d943f9835b0b4a4504784810907ba149c360853c86d7248c493835f195e32d47548c3106c60dac2fd8cb286d7390469e8fc7073e463436380e5034a0b0c30b8d8486c730c4184835f196a3aa46578c6b06c632cc3458e511c561ff41048b370eca1fe4658888d05f50d8e618830906be32bc3ea82111ab62cda1afc5ed06bd0d860198b8e86bf32d41af8615073e32ca1afc5e50bda32cc42c8683049e03221aec01d08f90d6e3bc87570eda3bda1aacb9b244230fa19bc68b22f60cda19dccbf17322afc61e817524010cde3368cd2865b374403e431b80d6024c25091e2860b0af498842fd933e0e740e48c92846b37746f085291b1507ee0fd803304690bd632a888d0c9d0bbe05a839324290b5e83d8f4f0a1a41da160c51b00990abe24c8800851f10f440842858ef60f2a00ad1bf0f0e143425380150e61095e01f807d206e037c7f0424b9276285a124c437086a02fc8d3424788f610d210fce691a96110473641f980ca01ac6ed419f808210e209dc5b102720ddc49c41238a4217b409d85210c0a02140918521045602ec83885548247021409d85210c0a17ec340819f024614042d881f9043e1c648a68938843f148413c86950d3a0aac17a41f98d02072c2fd843304f211fc91d8554833f1a04124836706da06dc8b68530824702140f1813b0a4218140cf8681039617ec2ac8dfd0c4a00d41bb8f1506da06ec83883a101a20b5c2738122833f10dc06880cf07421552091c2851866048a09dc4ff03f21484340824b010a098c12e8259027616c40cf8edb1cf636b410f805506ee0e841b5421f9b5a078c14482b71e6e405423a83f51ad228546f08e6f21fe0eba0cfc085048e093c131825d04b204ec28085b1086a) (q (ReplayFast.packedGroup 6 0x394c82482ed01e21b8405d80bd017e073472980f31b6600e406a80a281e303c476580bb017a02fc0e68e5301e636cc00180fb240e39540b080251e8103c6043800b20ba1c1c7d181a9000603c40fe80bb017a02fc0e68e53011a03cc6d9803901f2412402e905b0016417424e80fb1d6a23d436982bb0dbe40fc14382890d2d03c605d80bd017e073472980f31b6600e407c904901f6035480d83cd1d69021e00580030cca14c482981b70005009608e86bc802f2ce408e81568017000c07d805d01aa021c7ec8183002e41540aa8db3004a095c36886d70e1a1c740908fa3001607542b2913f0a4605ec829810b02a1002e67b800b1ca6021c7ec81211f46062c76580550006045c00b905502aa009407880fb00ba36cc12b86d10ef6416c05b8523079641641f783c50271048600b905501f601740438155004a36cc12b86d10ef6000c82d80bb02421d8437b82cc8017005c82a80fb00ba021c0aa80251b66095c368877b1fb2000c82d80bb031a002c7d1905902421d8429183ca82ab021c7ec8003017603ac7298155031a17647d14155802e415402e905b01d6394c00180871fb2060c38f86dd0e1a414c0ae81b719ee3d041658fa2802f021c7ec80171b6603ac72981fb08ca000c07d905302ba3d040aa899c83f7065c1ea41838346414c0a8c15d1e81002e0cb800a802f021c7ec82391e82068c03a802500ca000c02e905b01aa151c82b849b030603bc82481fb240e1f0481f820302a2024c04790591f46048400b4151800601d40438fd90a8e415c0c180ef2092019411c8f410346017482d849b01aa00940fd92070f8240fc332905302a2417c0db86e88473000c08e9246804b021c00186630cbe02ec0128b38810f02ec05e80bf039a394c0798db3016e08e48248003010e0bb61448291051a406c81f81fd050d0b3629183cb20b107ee07d925882ab07ec07981551fb107ee6d9816107a905560af83d481fb126482c400b87ee3b2a002c7131f45000e0fd81551ca6002c82b800301e63f6402e905b093603ec06a80bb0e7233dc2b28523099a1e943ce87990dbe03f437c8507000a4164765852d07ee49247d18e9102f507ee0aa8e530016415c6d9805d20b6126c07d80d51d6a00e436986db0dbe1eb4050853b0999060e7298db300ba416c24d80fb01aa0cbc3d384cd00ba15b482d40fd81aa02ec28380a10df203f20aac00301f603ac0768db31fb202cc92c805d20b6002c82b849b01f6035436886db0f5a133c3c38003001603ac07680b301e2415407790491b66017482d90570c6a18dc82f9053098e16cc932848920b103c6077904901d636cc02e905b20ae126c07d80d5007e1c0403e85b30db6481c3d680f10c6a18dc82f84c720a503d68f9903f0c0e4162078c05d20b603b47ec80ef2092126c03580fb01aa244c26990590aca0dbc7d1808f034205443e080f081673f642198db2801702fc001845b0f2e42ca001c0bf0006002c82b845b02aa10dc17685c4801741740059059017602f405f805d20b615ac7ec81cd1ca602340798db300ca03e4824849d01f602cc146903f0c0e417c15f8637059a1bec2a586270f5502ce05d80bd017e017482d856b1fb2073472980f31b66021e07d81830d2d002e02e905b0ad63f6405d80bd017e073472980f31b6612741f080fb08e6114c3cd4003a0ba000c82b800b1ca6021c7ec80f30765021e046806b00ba416c24e80fb01aa07ec043805d20b6127407d80b31b6603d482482bb207e11c43d387a523c21e64303905907c2232439b84770a1a3e8c29183c783123d02059c05d20b6127407d80d501660cbe03a81c301f602ec1e342a38a024152043d05f010e412407a8db301f23f6403580fb00ba416c05d82a3065e1c0c3d383c7a40e1002197c087209203e47ec80f51b66017482d849d01f6035430d80b301f602ec8f09207085239541f68f4085473f64046805d20b6127407d80d503f7050493b4087811a01ac02e905b093a03ec06a82bf1dae1e8c3e4900f035607da005c00320ae01ac82e80fb00ba416c07780ed20923f6400590590126021c82f82bf0c6e0f1a043c0eb1b66017482d905d01f607ec043905483f712748cd4087a0b2024c0768fd9034a03bc82480eb1b6601ac02e905b01f607ec81f82bb0f6a021c1e341fb80b241640758db300ba416c1fa832f054616bc0fd432f9b660cbc80d43f580ba416c24e80fb01aa1b4436d87870f5a499426980878b6618d41a1400b80161b6c3d680fb00ba416c24e8438801703ac6d9805d0016416a001c05d20b6417424e800307ea41640438e5301d636cc23887a7240e002e244800a810f417400183f520b2021c6d980f520920afc15d80f181e2417a229d2071d690fd602e905b093a03ec05d84710f4e1e9490387990dbe114c82480ef01f203d47298fd91b66141c1fa8e5488a703ec02e905b057e414c23a8e5308f6415475a84531b6511ee1e585230a5238147d14453817e0f9c229913888eb03ac6d9905f00ba416c135800b82ee4152001c05d20b6417424e800b1ca603ac07684711b6601947ec805d20b6127407d80d50f46000c8078b390c323e8a238c0fb00ba416c21cc0d50999000e03287a70f46481c0a0800300f9002e02e905b20ba127407d800b1fb203cc3d88db2876736cc043c03900ba416c24e80fb0fdd) (ReplayFast.packedGroup 6 0x415c22d912e804b000c0789055004a36cc81b86db0f5a1b443c3920701c601941f9807f1e82045c0d78fa3011e02f40d482f920b902f624d80f120aa026c00091e30572034c25c905f0c360a3a03fc49b00fe000c0789055004a36cc81b86d1237e481c071806500021cc482e857506de15747d182b9011e069c8f1407f800a3b2c080810300fd009600780251ca5019e44080bc801f03c40028ecb0002003c7d1819101f6005c033843b225e2202033c001000a03c4765800f1f46064407d80171b66415402480f8802f11a400b400f811a00147658003022e3d04081800f20ba06ac03384d50572487482b83c10a1a43e406b80db01bb36cc059c2752091019e08b8f41001e41740d580051d96040c033808d01e2415402480030002416c06e8133093a415c25a912f0fbe10ec22e82b9232202ca099c43d09360486398850d0e0a1e4476240f1800a3b2c00184891ca603c482b848520b603ec06e819703223f647d191251b663dec19686d1022e3d0400a800f20b9045e08d86bc822b12ec2b1810b837e414a07ed06900f903ee0028ecb01f6416c06e80051d96010400191b481f7040c08281f681f3000c05e40f1889e44ba077c0051d96065c02080031e82040c92f80051d961b842834011890a121c07790551ca61b8437186df011a03648e4871d01e23e8c22c801081e300147658003020a386429b83808023004482b806b000a3b2c001800120ba0f040d2808724863e0415c8f41036a16da077c0051d96121c05fc5071ca5021e2868132807f40dc92e82ae807312ec12d40058546000400280bf1b6603bc729803901ae000c043905b0afa15c47ec905d007e416425183db01e23e8c07d80f90f3503ee08a905908ee148c0c340f9a40e3f92078c18d073900fe01f80f1225d021e078808681eb0fc40c040ef8002001405f8db300064444077901b007a03d482d857d0ae2121c42b8fd920ba416415582a501be06942518093209240fc15d925081eb001401f84c10a36140470340ef800a000488880bf1b660ab407a885720ba416c24e80ef054500fe0008005017e36cc2b29057007e416c7bd849b01c6133402887a681eb15cc375403f854600142be8fd90ae2417400080bf1b66037c82b8003087e00fc03e86d1002a3d046e9905281e3146c00240ef800a159400191b9206d03ae24480fd0999031e82f82bf209102fe28d8fd6817b395406b8350816736cc00180808113039c001818e80a336cc001929a800b001482d850120aa022402880a588da36ca028c051000600fc81b86d30efe031c22d90568113001482d850120aa021e028800300023f5c6d9803f206e1b4c3bf80c707fe415c1ed912f20b10146000843d0886415c0a58db2800b000c74a85011b66415401f800500a2415c44080c70f0a1b6c72a807d1ca603842c0904880a3115425781e3216e002e6fe9138800b415474a8db300023f6406f800b000a220425784e70a42179c7a3400b81be001401f800300fa1b4c3bf80c707fe415c1eb90b4800b00fc001843b08aa01f482b80050da5000e0018fd90002002c82d857d00a10176019808502b5005e2be81e109fe3b6a005c00100063f6402e800b010e077a005c00b0582005c82b80031fb206bc7a081b320ba14342608f7b0a360462043c05d0016000c7ec800103b6021c6d98089242e36ac765801f02c2055c7a040898002000c7ec805d03b64382043d0e123c901760018fd9000201460f081b120a50096236804c802f002c00b845d0099005e2608db3002e116c703401780063f642808ecb02c23d040d78025089e056c12685c51df9002e005905500063f64892800b20aa36cc00b8e5300063f6400084630a023b2c0b08f41035e014482b849b00721fbc2b281e080a30f9c01284fd00a1005e26080031fb2000421d809d1b663dec1f384fd0a023b2c0b08f41004a0142005ce5301ba0004005843b087a110c82b8db304de022413a901b00464124148874507921b9482f8749057e45f2005ce5307f21304005805d20de36cc02280031fb2005c0bb87ef0da61b7c29d871e80bb002c6d990491ca6114c370879b0f4e1a5c803828d01ea417a028c5c50869002e729800b0046014402e901a80ff1af47a0405d808a11b413a90490e8a1b8437387810f5a401c82f83c9018e415a00bc49f093a417c223905c8007000c7a0815f002e3b2a001c0031b66005c021c043023e000404e850280873dd48294017800636cc027800b80020f4a001c1c300ea059459c8ecb022602cc82e8003001605640ab8619083a033c7d186ed12c610dc82a905908aa14a470a905a8017059476580750a0241544409057007e037c00286d300fd00163bf80c6800701d40e18b39002e06ec8294001816e02ec001865f017a3f640008e5301d636cc0028165071e3b2c18a8055027500160008e5301d636cc03280ef2092002c82e80bd1fb2069402e905b0ad6021c24e800301f6035405d92590da21b5c36d871d0f5a45cc0ec87031f460b7c80740018016417405e8fd900ba416c2b5849d01f6035404684cd0f4a1e8c3d486df0e3a00140eb80a10002010c01c8141203636cc133904905b60292002c0bf1d9602f47ec80870176063400240bf80ba416c005905d017a3f642b5849d01f6035402081971d7a028205ec003017e02ec05e81cd01f2))))) (q (q (q (ReplayFast.packedGroup 6 0xf8490391e1002a416c07380051d96000c21280431ea636ca028c015010e394c018905500b20254008905b0ad6039c0d2853f001e41640028ecb0006000438d87a703aa0764893818b05be02ac7d19049053e0aa408d81890626458c2974049802a004482d856b01ce06940028ecb0006012482480670c6a01fc82f805123921c6c4104051800a3b2c081803120aa0094008800300a101fe15c8015010e394c00082c320a640fc14f83bd0605019e0028ecb020600c482a80150022416c2b580e7001e416425181a5000613443d387a923921c740a4873103b20d1482b83a71bf210bc8294049800a3b2c081803120aa0094008801520b615ac073800f20b2128c0d2809300060d1c82f804909a21e9c8e480518e62330482b4049800a3b2c081803120aa004400a905b0ad6039c0d2800305be0764135871b20ae47243984031802a003c1fc848c804b004400a905b0ad6039c007905909460014765843b004a415402483db013d009621d8015010e394c008905b0ad6039c23280510f4e03aa00ac011034a003c82c80051d96000c012905500920054018843b08d211546d9905701be01f4903831a80630014765802520aa0124008800f20b2000c0188fa3020a062c2948067026100c600881a5000a3b2c001807f0aca105c729803101be03946d9904910ae0aac8f24031800600147658011034a01fc2b284171ca600c47a08445002a0014765802520aa012400790590022128c0d2853f0126000c6d9806523c6481c0c4807d0a5e220427c90b4806300540028ecb001e416400884a3034a024c001810321f2143482b90b5006203d203fc015001e4164012905507b6001476580490022128c0d28093000201fc27384af20ae01ac04491e324861e0436f83ff0a0e22042228e528113037c07280dc80ff00147658003011206d47a081030ede394c03f80df01ca36cc82482f723c901fe0028ecb0206005400790590022128c0d28093000643e4286807e81130094002814680cf0f0c3964015802a36cc03384690002010c82b91a72169010e00880050a1a010a00ac46700ea00940078015110212bc21b85cb0e490056012800520aa004400a807fa0ae3b4c85a4015800600147658049015e01f436882b9001e41642518701002a16cc7a0807f2092022432282528113417c30d803906c1019e05780051d96009482a8049001e416400180671e8202246d980a50166415c44080fc81670ae400084af216a00b481a9052814b0014765802520aa012400790590022128c001843b00fa1b443c38ec508aa415a044c0671e8202cc03fc00105760afc829903f20be02647314067801e4164012905507b60014765801109461f8c37e8799001e108201cc64b0c82031a012c06708c200947d180390a46062201cc44d20ae11846d980051d96003c82c87d90da21dec37c40259b660014765800f20b222cc008d05d0022009401c807f010e3dec0268e5280ff4174012800f20b2004482b83e1094201ac0498001096215c427383bb0c961904824905f01ca0afc3909242807341740028ecb000600e403f8db30076037c03e86d30dbe022424580be8113000c0028ecb20ba01fc6d9803b01be01f436d87ad0da2004482b905b010e394c0528f410346042c04440a5a0ba00e40438e5300b2025482d80250232004482b800f20b212841f08003000a3b2c03f8db30076037c03e86d10f0e109c33c86db0f5a01ac0498001037a02240d081831f46414c08d90c7038a0d9482f83eb0b6a00d40f586b3020e042432c882a81130254007905909420f843c3842700d6024c00087c90572034c25f905f0c36133a043c0051d96065c07d407f8002027401c4067891603bc7294039804a003c82c801120ae0f842508067084e01fc043803901be03948248d4f06d900e6043800f20b2004482b84a107c201fc01c806b012600041dd92430572022404a839320a502260078492810f003c82c801120ae12841f0807f00721e94033842700d6024c82d80e712260f7c31a85b30572186c849905e80ff003c2b8848c80cf003c82c801120ae0f84250878923c21e9c01c85650ae23ee482d40398f32003c82c831708ed0096231802508c641540079059000615942b8905b007e0292012c46720aa003c82c800320b611b46d990370da21dec18b83ca8023116c25d913907e200142a38502801f0014765800f1fb20094729819701f648740128e53001e3f640028ecb032e03ec07890550092000c00880671b650096243905b001e3f6401c905d0ad6127403f905701ce009489784cd08ba02246d9403980fe415c0078fd9000a3b2c8978039087611747d18db30f7a148c08a4039837200e203fc0051d96003c7ec80871f46062c0d0808f00fe02f4243905b0136000c00080db0572042c06940db893601ac073856d1fbd021e05e807f0372096a03fc48720b603c482a843d0936003c7ec80e7000a3b2c001905d00fe06942b581d5099a062c3d38fa323c2021c75c40bd890e416c0789055087a126c0078fd901ce00147658003096e11e482e807f034a15ac0ea84cd03161e8c7d18015078d01fe078905500061c6c90390371b6601fc11e905680ff1c5c012800301e2415438d9207206e36cc82e8005002a010e0218f40804b03c482a843b087a44bc82b400f801e394c243905b004a) (ReplayFast.packedGroup 6 0x1644102901704521a3c2f983610ffa1d3c1d28c3f183e2c6c17080870bca30e2075d221111208242c2901681cf17cc66c8c3d157e0d8407391410e9a443c2f28e9d0741039e0968a1081bf17cc1b040c7817e2fd42f985f50bca0d845f987f917dd02fe61b80c719a2037c63880bf199e19ac34584f51571038e72887fd04121d9445682fa81bf02fc0718324817f17ec06f8bed017e31c4071d0b71262017a06fc34510b2333c06f80bf18e242dc5ca830719a204644958a0c817f30dc05f88e681bf147466140c780662e5205fc36119a202fc59d82e1075217543ba86170ffe33348bd85ed199d02fe6688361051202fc6678033073e2e5430f8e511a7a3c7c4ca40bf95721a9c7e88b951e36283205ec065177202f40638bb6817b01945dc8635017a02fc5da40bd8b6619b405e4065815a356c028cbbb00a22ee403285ed176901460328bb50b2e46341cf917b0a7e18543fe89170c1a1d945d380a504f60142057c065176a179c5dc85970c524bf45d38f4304f602945dd917b14da1ff40ba87650715019605680af0b6601945dc8e8d100e1de43fd910f17762e1414488cf11a60e7c8c486210c460edc1d540af8b6601945dc8e8d0ff6443c05740658b662e1428f8b93173e106c03240dd8b0e185c4098815102e1f343eb86c9111e1f1421e863881b719ec30b8e4e815b03740568bb90bea2e4c06d8bb5173e106c5d980df176e2eec8a18d4d07f21e7c72f40df815a17ec5dc40dd815a147c5dc40db815a17b45dc40d78d161ff4401873d0d92018e88080631d4902b60568bb3018e02fc09b8df4818f02fc5da85f3176601dc1fc879f1be902fe2f280ad176502f634587fb221e2edc5da80af9d3a2eea056c6871772168405780ad176a165c2b78bba815b2ecc05780ad01670fe43cf40af97722e9c5dd917b0ff63b445cf40ad80ee2ee2052c0a5080e1e7c62340ab8d323bc2052c0a518a602240198b75015632445ea40ab811217940448c4f015617cc62840ab98820294629866d0d12201c3bc87fb22c21ff43a7873d068a00cc5ba8089186a106c2c88205202e3094104822906460ca458f865705c20eb428b8693053102962fa808993da022462980a5184a177454b40a5814a00cc626808918a62dd40558b1f1c563152055cc4d0112314c03983790d5a241c4c18e9f18aa06c41cb84d909c60e7a052c08918a600cc626807316ea3f1c58f837912f208246aa824f0c0102260198089120e027e1be8122811300cc0448b74812b223c4b287ca81133c2c4f68bd5188224443ad874f1c3e2a5a043c6171c9502065d78ad91c3e3002035c51f0a36101c019806b1462012473c406b80d6146c5198a17221a1fec8878bdb0b9a288203fc033002901f629d899880d7020c29b80678a76268200ac01500ce17b44e44067939e19cc03e89bf00ce272c03589c50992263c96e406b8a3a005603e89bf139a00544e385e508162724024806a80fb147c4e680150bee271a035c9c100ce272c4e789c31e3a135c79340678bf627342f98015138d019612381e3104a016634c8ff6802b1a1c00a89ce8093250c279900d002e409a00ac5a1139a00544de80731072017a00ac9cd074e01244e4859722f61fec88787fd0eca005430a860d20ea26ec13d89c323120146292838a809327348bd88070ef21fec88789bd002a185c4e5918907560cfc2b489c4808f00cc5cc404380660e5201fc6730cf2340201dc33b066e1ff43a7839f06a900e60198b6a806313cc8434025979645ec3fd8fb5221e13cc0129087177900964e58ba314e6235c2d080731c02017c5c5401780aa355a00ac39f139900467d2826106e1003e566841b157d00262a78c88800b0384876803d24cd000e08791ce8003000422d801480030054000913907e2002400285028003002482a80011b6600540079059000612bc25d905b20ba110c81b803f02321b442a082848013005413583e71dfa002489c4001800200540088fd9001e1174892804d091d00060088fd90002005a00ac0111fb200540d7800500021af4014811f023a01740924015a0ae00447ec80011e82005428692a720b90056007905920ae0f842508043001e416482b8f4107c2128400a80051d96040c03580930006053470b83451f46414c137901b008e11cc3cd86bb03de39dc81f40159e82415c0079059000a3b2c0018db3007600c40128015119100960188025000a3b2c6d98f410206003c82c905707c212840088fd9000610ec7bd857d0072417439880438e421bf201cc0111fb2000c0009121091600e472980d71fba3e8c82983bf03c900c60128db31e82415c0088fd90a1a41740d98575006239ec7bd4031800a3b2c01d800f20b2415c1f084a1000600c482d80e3073601f2018d05700223f6400790590006445c291848b0df2394c3cd92071ca900960028ecb1b6600ec7a08103001e416482b84a100223f6400190551102048482e802520b6445c29186f90f36481c0404025801e4164001903708561b4200ac78d0f2244cc36d80ad1f01004600a80871ca600940088065009a36ca008c011002a416c2b580e7001e416425181a5012600147658003006206647ef4031802a021c729803120aa00940248f4100a2010c660905f057e0b0c824814f207d010e0128015010e394c82b8043009a3dea021c00f20b2)) (q (ReplayFast.packedGroup 6 0x26c03e408d8b420234503803301fe1534437408da02602345224017927a15cc00b841e811b00c4019801509e626ac1ad881b143a19d483986a280b715ec28e808d10ae2b8c2d685e500b6428c76a8685010a0e52046c40f06721a72045c0fb045a022c3b2808f012200cc1c588be81171d9439e808d01220c7c2af808b1162144408285910216405a045c31f0eca043c104808b06d60412045c0fb0f9a022c039817901260fe4206840302d2120c447889481271d942af88fb0f6e023c049879f11fa14ac48a410f8eca03ec18f874f06520c8c09386550ca2088c88a8104821722c439e808d012240e2083c02b01e504162c588d481f7041c07d810b020a14ec08b4107821e041c085811b0a7622da087c10f0216046c082853b0bf625aa087c11b0216023404882950e821ddc29d88f31099042e09080fb10f2041c4308105011a024408786a511360a5439d91ff0215043e07d831f125e041e083810f12be14e4454410f821e041c08a811b0a72253a08ac11f0f72045208fc107110a023c049852b10fd04563b5810a821f043c083c1071152041c082853b0a3a25d2083c0fb022a041c08a853b023d04860198866823f045408587650ee645d44174115820a03ec08a81178a3a247208ac105022a14740524115822a045c08d888b1e36213208dc51d0209045e047809107161db440d8e9d112a041408b86a71fa2232c33a8cbb1015045e082803300c902be01980ae822b041408a851d12d504562fd81048217023c048838b10e5041e29d8878820b04144c8894b0cea13cc04780912006243c29f8f2a820b041c45140fb820a147407d41078a72256207dc107021622ec0468091121e157c3b487410a2225ec07d903904e1042e2a6810582160414087c5370a762212085c10512de00cc4a78941011e024c03280a50abe1dac3dc852b12e904160828d5b09e612041d89003204e05fc3874105820a228a083c03311b5041629d896e81f702340488511081625ea079c0fb01e63f1c0198a7681f700cc8bd87fd0f9a0ee42bf40f580663f1c05e40f39f8e14ec07d40ef85fe166c01584df1c6e1ab432681dd079e160c3f681c481db041c05e40e981ce2e62051d1250ab5027607082bd228a0c1204dc3f90f4101561b48d8e807b14e4563403b8bea339a005c033174100161c8869b1fa221ec005810b00070e443c5887b03c6000c0028e431fc6137c206850109220a9407a80ed0c221bcc826837e800b000c1c8878b10f6045c46082a50921000e571839103c61e2c0018607054a0014051803b04c200f41278325257e15f40e0403d8722078c6a0860080770e440f18607054a001414e8279020a00340778600801b1a0c064400581e608ac131809d0cba032448d86008007028c001804d04ea0ac2001c1170146026c1c8869b03c615943c5887b1fa20a2408d82b101ea03b40e684890aba41340d8841f000a09843628119064a3e94127860d001a185431a803b000600f408781cf20fe42142868f50807b428484c8dcd093a012c3f74003a106427c0f78002800b0e4408d82b101ea107c34d878b10f607340d880ed209a078c7e8828904f204141a282410a0616c402a8483022a18d407786151bca046401d803d000a032c84a908d0a1a3d5a002cdbd208a0014827403d807a3c4407481cf20823cf42869046807b032c16b82bd007a1d2c6e384a71b95046e1c8878b10f647d40f4827304ba0d9c0e083248147026c1c8869b0f16078c7e882891e920a9c1509079043a089c0b4831104da15f412c82091cba028c19292bf1e1a0954341860d0c2a120401d40a38d8a087c280922f0082028c37086dd240e483412c800104fe41fc6e184572105045e1c892aa822b0d9c1bb902106fa1802085c391021314740f14107a282029207dc033017903d643d80f480fb01fc03e80a480ff1474018c9e913ee01fc4f5854f006101fe03f89f313ee03ec30b8cbb13e100c64fa89f7006201fc4f980fb0c2e27c42cb861513d213ac34185130822361a018c9f5006201cc4f7410580660e1207dc9f500fe27cc07d87fd0f9a00c44f789f70ff6443c4f48e4d13d6200c3648639098204142c2856e820b422c2d24031806203ec3fd910f00fe27cc4f489f70bc627c4756851b014900c604389f501f61fec88789f7020a00c44f5410593d203ec3fd916113ee3c9c2f289f080ff17cc03f80a513ee27a42fc80fa80ff27bc07d87fb221e27a44fb89f500fe26bc2a889eb1c9a18546a0407f9f8e01fa07dc9f722f627d2071c37d0066147c0914087810e0d8407185f3017d038e07189b101f627e485b80150422279c4ce87a10a720fe43cf8a0a81c703ec4fc90b7002a284c0438361020a28448bd80e313cd03ee07d8a11020b021c07ec5fb06c103ee04380fb00fe284c8bd88070ef2279c72083a9086234f207dc03312f20052043c07f010e284407d80bf142645ec40387790ffa1d943a78e2b13623e644bc820913ce03f44fc87f906f235541278a0e81fb3bdc4ce40fb8b2203ec104901681f716840438a111aea039a043c087142600cc00a85f5017e17b45078e9d0b0e204c40a870920160252043c9d300660054420808706fa147409140f983a20d7a07ac1ad1b2500fe336803e81e300945e440ef8d560c62073c0bf010e031a01ec03d06ae0c12043c5f501ce) (q (ReplayFast.packedGroup 6 0x343c050808d189204b4077836304f609b417d40a1808e2d141088ad90bd20e846248587064e04b4046408f808e023c2f98d16811f01942f98c9117fd01960198047175a2ebc03985f31751011e28e8065008e024a032c0fb19b5011e019804700ca2d8c00a814512322dca032c0470ab20194047812d1502384454a408f8a3e152400180330bda0e0c512841b048e434a032c0670a9219d428f80030a762a040a291670e9a458428c841b011d011e019806515a22fec51083071c3e1d343ac8046811f17b456a408b80660d14045807315522e1c1f18a008117023c1a28dc10ce201cc34587fd0eca022c5768e0318b9023e1a2808b006601cc5e0408b868a01cc338808b00661a2c3fd8807221e02d4537853906562ea2045c345011600cc3fc8671231a3e6c29f81c306020d14039868715d2023c078408b80e619c4345918d0ff6201c8878779011637a42a2832b15a5022e338868b100e1de43fc8add0756022c047c1991b81022e0578d1e811334740798b48810f03dc25988cc80ef1a3c2dd8448808f19d43fa400380061474023404b80660212023c0030bda012c023853b1575012e0018047198a01dc496804b00061684071404b800617b402540778bc202fa025c047198a2fbc6698119010e384461c40478096000c560853b008d012e0258077018e000c0198afd0bf603a41b080bf1ab602845bf404b809601dc0198b70809701dc001804b0be20d8474e88150eba0222025c003017e17ec2c3867306c2185c74e894d0436023c4098069047622d404a83dd0222012c045407780ee037c1b04077818e000c47680770a3a000a03bc11911b2000c6ad88e50c2e19cc03b830d156e15b471640a18b0e185c925834f0baa1afc40a881701ca02842b687d70e5e1f143d6903c818f03f406f8361018e039c108894c81fb00cc06f83610c2e031c3398b5f1c9e2dfc463808481d317d400140df8bf6000a063c0df018e02fc2c380330ce603a41b086171d66230c5b8924b129a0c3c04781191026084c10687f3022213b43e6808b111d03a6019800302423acc5bf40df8006036c07e40c7800617c41b080c70d9a206c74e40c78112021c43b8118811300cc5b881191c16021a03bce9d06b6206a031c8130e9e48a2023c51d1995000e0238063000601dc063803312661a3c06f87fb221e022206fcc771995031e42c8e7f012101de023806310b200ac023800300660d8403b8ac114ce2a443fc8d3d073e138455d4077806614e403b8b9b0b9a2e4203bc68f0a72201c03b889306b631b203bc68f0ffa1d3c03b87f9018e14d4639407780ee021a063c68f0ff213d429a8c388007018c05f8047000601ca044c1190112488c55b40898a76022427a8c6e8007011c0318521017e000c0434063808e00cc063813d01be1a3c40186c90ffa1cf409f836b0412018c074413f8b22010480b413d818e0d142d080e70066164476f8afc81d308145bf40c78be6031a06bd0170412035a063c047006603a414485a1018e164480b820905de35d483540e9808e168406386710d16168401980c70ffa1d3c1b582090452164a023c047157e30f40748c751e360232074cc3d216e2afc29c8cbf19b2046409e85a1010e23e4074413d957e14e465f84f3216e2e6461e8309027a2cf405f83251aee0e8434185970b8504f640f854d199104ee30a92248273372405240198b1e163410c8018826f14ec05e413397ae387c54c41319bee3e1c0b19010822f03040628560816b350c8bb84ab060e1de43ab86cd07520eac6c6915101ca069408b400b816a147400583a10986310c50c8fcd159104861c180ee816b365c67440a18ce6185c2c387c30fa2429c18285be80830824090873f0fd6018c05a827b05260a5c16e82e3026208141048121102a0d3434587fd0e9e0c8c19486550616066c02080a08263081410485e502421fac1a6868b0ffa1d3c9108c291c9230ba050c205069a1a2c40187d1068a18dc05086e1241608fc09840b58412048439f87eb00c608147e3834506f602d430a863b0c720b7417184c1026e0d3434587fd0e9e0c8c194830b02660a5c0cd804101421b84905823f0b5e04e2099c20902421cfc3f5806306f6185431d82dd026504e62fb80e7079209bc12c801a826f0d141f783e90bee09b413786c501cd04ce1028209024220541a2834d0d161ff4401874f0fa24884191865506160a0439a920b233204c62df8dfb0bca3282090d15f220d043e08787b28117022c3be411f811637ba08dc08b027d045e04592f8822b022c09e410f81161ada085c08b0d6500660458018820b022c35d4077958204b48a08c3e800701dc0018c3f1eba2b02001d089020a01dc10885e9066e1fec887802b0d0e00cc335824702163504001861521020c02085cb2b0bba293a03bc5e9066e1fec8878033172e01dc1fc8119021601245c8410b97b62e6a082c9790066042c2f48104821700cc57e854d14ce17745bf41059f8e20da004c009193503fe33c842c81f714ec561409380662ec451480931a362b6c096868f0ffa1d3c8a08c4a8127024c28e8d0b19ca00cc5148bb112c2021460186ff15b5024e4b0851d0126026e2fa80e2812714746858c8f14523394601885b18950246019805e811f19dc406408d811a28e4205828b2025023604689ab0066005429c8a270092) (ReplayFast.packedGroup 6 0xde43b283450b4202b45a4824f01c300040658dc8815b00cc29b80411f4e01c2050c0e90ff224945944089804201cc34788030d9218e430a80e90c7e0afc01585a1015a022429d80a0815b0084039837901d21a3c4018793068a0e9c341824f0b2e00042ef85ef04861044001920b0e8e0b9c070844880ef00840398379006603a434788030d920d141d38b070ff22c0c341824f0002165c05686390c7e185430f85df048617bc208920b00061d1c17380e100ed02b6019802b015a01e6264807881d30084083807281cb3c248c4816f0a7e1494071c41f0081034633782c8815f13cc45e900d1da618941fc8377015e1692010c0210aca03cc0688a4d0fc2297a068c53b0041031e5c48f2700d500860638033072a01cc34787fb221e1ff43e680d101c6084407390890902008419083f90b4a161407240e78eca010458e85390612297c1c6838881c700cc1ca80730d1e1ff43e680e30b4a1614190908901be1204072c2cf042e3d5434184f31d6d038e01983f9072a037c010c02122ae19842bb900281bf1a3c3fd910f01bb010429c8fad17b629a2068c0330d1e1fec88787fd0eca1d3c3e685a70b56161432a83f906460084020853914c60bd453b40c78d1e1ff43a780f314aa2cb405288070ef21d940198ef7017902d624a91e50d89028652f8a590ff2296a004c0570011017e050831f18b62bac046812d22821d3405a8c991a6625f429c80410ebe017c60740b598b62bac0508f1b147102be2c28d6a814300cc5df408b80ae1482041c5c70ba2199a040cac714fe3acc528406b80d631ec29d8aa280d71474641806b13f501e602b800280d72a8c0198c85170204b44ca8c2080af147c28d85f700d6015c041804100f214dc0528c0919da0ed4694407980e602bc3fd91610a6e339c6028e751a41015e233808b080e3f048ab804101021a3c3fe874f0066146c03c81790026049c02b4079880e146c8ab85f700f20202045c407095a17dc040851b0152455c03cc0410a6e01e407a8352810300cc203851b0092147c71040578a6e03b2004c05701160024026920901ee3e4202bc08b010200cc0048dfd0816428c001859104da08bc11482210bca004c7d586c500ae016c20482d481170dac00440818be60026039808101162f846138c7d193644348c687fb0ebe0022047cdbf03fd022e040803301162a145b38c1105d22f5a040c0a1010201cc04740a1814201cc8bd80b50ff645840208539158e39d44d240b580e63bea050c073010202bc3fe874f014245046e08bd6814301cc05780a10ff902be8bd915881430204039874f011e02843fd917a81431a1c050882d0ebe023a050c1330061024e0688134811f304457683e31475020685b807316ce19c434487fb178229bc29c80410ebe2dda03fc5390081019e2ab817f0b3901963628002808f03744a340418082011c033851d0119011e347880700ce011c020806513fa26841ad807e80cb00cc00a804180ce01940208081008e024c64681c7011e04b43a88c4881270104047812d012602840e38f828143175c0238c89117208241b540938bae0104047812d008e1a3c8c387fd100a1f3438a874f10123a2c365812b1662085404981c71845024e0b5816d02ce024c2c4810481271b843888697033a069c0be408f806601040238b8301022ebc2eb8f790d19010603380410aca020456c85d700661a343fe87cd110629ac2f28ad312f216241078215152a461c29e8129021501060408ac315b22b5404783450836019c2b285d70d1a1ff43a7803314d6010456985bd0b820b140fa823f0f5e1c9a020c08f006629ac2f98ad70b22405c114804114a5023e0198a6b015e023a040c51d00cf011c55280670a76024c561835f03a22682033c033017a011c0528c8715a23c6c510404780ce028434780930ffa1fec335874f016a031c0238081168638ac681840b1c6203ac0524047816a011c019802b0179031e2a680b500ce028401980bd018e341c34787fb221e1ff43b280931bf63a7430a8d05203a09ec09c40c7816a2544023806701421a3c3fd910f01260b1c1cc83971bf618541d740b5818e0e4405a856501be3f0c26540df80ce02848c68092818f037c2b28067014200cc07183530aca019c05080c70125038e57f80f31751037e1028046818f38ac03c40b5816a1594023806701421a3c3fd910f10061b2404990af132a394409382090a7614cc4438ac3048a3b4c56a8e3315a6165c30a8fc7203a0d4c1418855017f02a46a940b58aca02d2033c5fb008e17fc00180bf0a3a17b42fa8067018e037c44380e281bf024c019812d0a76336c0768d051a061d4c3e88404818f255c071406780ce288205fc0330a3a37d2050ce21010300ac02340658a36000a023c04701420194132800280cb019402380a10a9a3882032c04700ca02840408d0f168a00cc5d782111802024c33b830715b231244a688090f4248043ad83fd07f606540c9817306960bac484408180ca02840238033011a02043a6910f0bca0e8474e8092816b00cc6fa40a1811e00cc0508a6b015f324454040a1812619ac01980a116c62f4c7e689d68143023c0198c9101262e745b983730029023e0398033015e2ea2032c047011e019468b80731a19019603280a1011e01cc057cbfd15a637040968a228143023c032804715b2)))) (q (q (ReplayFast.packedGroup 6 0xa00bc4c90005004e20d80028023148c0c2400f8076016a006c46b010d00262578fca800b00cc002808b00ea003c020800d0011003e6fe88e900920ec42409075198e10340178fc9006a0b42004c0330a72004400b800900420c2444c801e801b01d40198dfd00ae0014045802b0d06093c00680c90082185429c8011002e0084011801f00e613ac18486750d423b84031830c801b165c024840d0669001602b800300a201bc045803f001a001401e84df001e004c8448047006e00c4021861501fe00cc01240479c861aac0378fb30a7e155c023861505e24892023c69f10261f34059888e801f022c01e84df00ae01bc0068005007e01440208539003e01cc0079089008e1854021cd950085011e6dd87e70d3d00f602b800300de0034002803d00be010429c8047003d017e028805f011500f6028808b007a14e4020805f89e6400c2408571067901460458051008214e4030805f211200f202fc0410a72007c02b800300de0034002804780e6011a028c0570116004c240855108be351a01ac05100ce00d2009c0cf0171003604580570816179414d82710816398402b8003214608bc1368229001a004a002c00500bd01d6002808c801f00140074073800a43da037c0050741018600280b080b70014676403d800a2bca01bc00516b500c60028d00804b00145e64023800a2aba010c0051539007e0028af6802f001453a4011800a2b32004ca8b000b01fc0198005001200f42d4400d80b602d2004c03d000a00cc1ca86870012102c006869d0d6240340198016801b010400485e500ae000c34787fb22c2443c3fe874f006614e401b84c3001a3eb45388f2714d1003602085390e9e001401e83a501ce008454740098d1e1fec88787fd0eca00cc0088009008214e47878a9901ca3cb2004c03d00221a3c4038779000a00cc0068009170e2c0472b8024801b00f4008868f10061b240028b21184e316462e8ea50682185483a8c5680130044004866b0b3100263fd910f0ffa1d94072801e800b0034136800900ae0034114817100221a1c1ac86011a82422430a8004801300240068227006637f4011928106ee08a412c8d9d0c3200c2011c00d044e002402b822904b209340b880331bfa1a1c26f860100ee120a006c68715c6003402b860100ae1a1c2908ae3001a350430a801106b201bc34e8005803e074c29f80050601007e008803300e500365718009006601dc006801f1bfa0dda00fc009001a0c7433186650d1e2b8c02b85e900ee093c34188030d92008c20680a90c4a0f942498495024e177c26080610c2a181c31e82d90c2500360048ae300ae01dc127868300ea007c011840d01523dfc249800d0c0e09cc30940778022254a03ac009006637f4571807508260cd40c3803080eb00240198dfd09ee120a039ca7d15d900c634787fb00e6463429f841f00823b440184073807a00447ad406f80120ad4037840d080601cc27e848280e7015c57186870c02015c34d86870f9d01be34d806f211201fa037cae300de015c343860080df00240bc82b50d3600f434385e90b2e1ac4004803310ae12546fe80be80db13cc0204061802200cc62c883d004900f60198009010a00448518952806f00941d28a9a8063004401e40218b22035a00dd00d0081004600882330036015c2d08687004223a4300402180220c7c6fe80730036015c2d086870042007c27b84830c010086008831f1bfa01cc01081790d1e1ff43a783b1006a010401b80a9081a37fc24984c108de00c48a0812700c201d429c868f0ffa1d3c008922100ae000c40187930ff6112c2d181f101a213c2018c4c1008201dc008801b00ae000c34787fb22c2200c36487fd0f6e1f343438031066625e431c85890a7218fc10782bf15262a3c172866f1fd614ac30e811b0a29006e00d802105ee07cc03b805700220c7c03985a102460bdc0f985e902f2000c26f90890aa2350403682a50c5618b490f80a9014e013416980d30d8a00d41bb850102a6022200dc0770022008417b81f300e617a40bc863500ae000c34787fd0e9e0d14144826104ee01fc26f90890aa2350403682a50c5618b490f80a9014e0b4c069803506ee04040a98d7f0112049c2808e8b166201bc00d821501960af404e8dc507f6043a044c4f707a20494858830080ff015c0b8406d856e1a6c2e4405185061bba008c077006601cc010817900da01fc02885510022007c1d84011890240ec27d90270a5e154c30c916d0cb60042028c0770066010403680890d5614dc028408980ee00cc020806d0bd2008417b868f0ff6458488785fd000602245e38ba50b0e14dc6d2813b00a1022602080c72312390429f8bf11cbd01fe34787fb221e025c04c8e4311c21fdc198406d806601b404b809910d21fdc03f406d80660094039802102f21a3c3fe87cd1bfa01b400f80df090213ec20a8483015e196c10b406d8d1e37f43fd910f10061b2401a80a901ba12041c384910cc213047e992fc80cf007c24084fb00ce01b4053827c80ef01cc01085a107220bcc1598090804301dc010807306f203ba03bc0e9004201dc5ac8687006603c403983790d1e1ff43b2802b16962c9404482370402093c5a983750c2a183c2408875008102261a280e080f314bc020407780ee008403980e90d1e1ff401580a1011202b403c80a4815b) (ReplayFast.packedGroup 6 0x5c0a1400d8026383412f89a8800f277c4ea89db13ba001c4ec400980c6013c02e8059000f004c12f400380ae016c01f8007227601c421b8009000614048fb80648007000c02b913b086e3d8c8928072801300fc02b80510691001e02b803f003e002402880071fe5002602b8009003e3a54018803f08c2006c18b804d001a38a47428f6d032e003a006c03f0012007c2308e9500360c5c02d80570492057c779805104c60034021800700dd007e001805b00ae0024124804d00a2098c13a826f0002397400f8023005600947f38ff51c8a3f3c029802706863ffa015c057009a3d947148f591e66014c01383431edd0096001849b00ae0924026815f004a42647338eeb2056009c7eb834300bd00960d18057049214040298edd1d7e0d0c3f6893f023d008e7b390c51fee14040af8eec803f01a40158f671fee39a484d902d0346011415e82911d1200948de400980ae016c7cf85010012000c03284372156007a004c05100b6002402b8f9f0a0200fc00380228063015c01b803500b600fc018803d03a20104009803b00a200c460d8017000600241a48ff6808300fc02b80310a762b3a01eca1f007e015c018803700b6004c0288a43002e000c14d834900ce3fda01dc013028a3d9c791913b086d00de02b803700b628fa01bc03500b600fc60b800b006e00c201ac06300aa010402d803f028a00f401d853700ae01b400980351ecd01ce85c802b2175008e0118dd680e31fb4490406f927e000201ad12f216601e2003c007006901ae003847e80cf001c28740058d020012031c00700d5018600381e680bb001c5024059800e27fa02ac0071411013e0038a028097001c64b40478d320012020c00717d100f60038ca08077001c64a40398d2a0012001c0050a3e0014003851d03c60014003805b0072434428e80031ff6092c00982fc80730014897851d000642cc30590d88007001c002800302123fea001c0570006377c0b28cb71de214040898065248e44bc30c803b01c5000e002851f000a00e4020803d1de2013c41f909f009a39b47eb80d51ed6140486480450bda098c1378249000240c486881ed0a860af480283d90006045411f4041800a147428f835d013625a201cc0050a3a001c4b681b1217d00c60198ae5000e078c00380050062143c01c8d89025a14ec6778d2312ee01043aa86cb02ce051460585e5013d010609680ec8073001c28785b3048e00e4009853b19dd00e602c80048063001428e81368033004c74e861701b6086c40988150d6a01a43a787d722ce04ac3e2812f0b0e0062010c6730cea002a008c5f50009003e2a785451589001e0028383000a018428f851d00b63bf4003804d0916003c086848901761ce421180470061003e6ad8004800f0014354913d000a01840078461089a07e428084fd0a3e42dc28e83a700a2102c1a48edb090a39fc02e8f9f002a1a44047800712b63aac8568ff71f9e39147fc8dd102063f9410383e10da2082c08540079f3e001c6ae8d4b1e0e35e2003cdd11b2201ec36886d30ef61b7c0108eed000e3bbc36a86f900223a62010c70b0a0e38ec7348e6b00221be2007c0050a3e42dc0078039008217ec01089b5160a04b452d4041800a01042fd89b48083001428f90b70a3a048458a8b4116962c1437f8a5a8073001400780610bda00e420580050a3a089400280610a02147c85b851d00822d1c5808b1114ae1bfc59f404187f201045a48095169901060028017015601c43998da312d2383c0b288268073001400785ed00c20fe428f851d074e17d40108225008204b48328a5f14ae296400b8450801f001403083f90a3e42dc28e80390d0217d40e585fb1d020084025800f002a01f44368e928097015403382308043001428f80610bda3bf42808ef11dda012c010835d1ab901565748a7310da2a6a007c0050bea147c03085ed1dfa14041fc90b70a3a0e9c020800f00aa005c8324055800a17d40308501015640c4025812d04222242020c00500c2140428f90b70a3a02f400b807100961864020886880730184205800500c6048428f90b700c217b477e83f90a3a01bc039805514e600e45e18ba30392004c0a28ff70e663d9a02ac055181a2ba437f8cf280ab015487a812d151101ce05e8c0700aa347a038c0050156028c01e406f800a018c348851f216e01842f68efd0a0213f41fc851d074e003c832801721a2023c81891c100260204534400f826e04b47788eed21ea005c26d800e80cf04b409b4063800a0184205851f216e00542f683f90a3a3a4c03189a71d66265a031c53b00aa2762030c0050a3e01841ae804b000a147c03080631e010186002851f216e14742fd85f500c23ce40388063800a147428f85fb06921a6403184ef214a139a031c0050a3e14742fd86a90d320d244c1809280c300142f686990a3e42dc123806480bf433486d802b21a9016e2f6800480a317ec00240498026153c0984047807608d401090d31f6e14a486740438016153c6cd4023a172008c85d401f9bae010c00f8021019e42e437690ba80873fcc6eb8d6902ca1cac77440419cda3eec0c88ef0807700ec86b403f8a3a001201ecf6b02be3fea01dd0d90a523eea01bc85b18c500d61d1842f09cd00c6036807880071064001402b887a000a012c4c50005008e21f800280431104001401f8886)) (q (ReplayFast.packedGroup 3 0x48c00e8029005a02dc06080c3018a0d744a28f9d12e201840244009800200cc07180970245001e0008033022e048a001c00b1a3a012c69680f91469000602880031d5e056c0ac80cd005e0474000808304a10006001815b250e1ccc95690c7000e0024006806b05560a741448000801b000c0ac928700721ccc95690c7001a09e414486eb0542000672380011cca41f47748ff301b2067a006c033002209a413c400980721a72003c00300ae25a2001c0110062016c01f803300ae000c00a8051000e0024005804f145a38344d34009800e002451b8a2b002e1afa004c021001200345178a170032268a006c00d1436) (q (ReplayFast.packedGroup 1 0xfc02d805700a2000c2d08001006639fc09140038022015c0018853000200cc0914003800200cc001897f0245000e0018001000a00cc0e580070012) (ReplayFast.packedGroup 0 0x8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33156 : (runProg 6 (evenMask 217) (s33156,get4 s33156 0) p33156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h78 h84 h93 h102 h106 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R Z7454 u31 31),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z4832 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1740 106),Z5486,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2713 116),Z6884,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4088 u78 78) u107 107),(R Z7646 u28 28),(R Z165 u20 20)⟩,⟨(R Z1049 u53 53),(R Z4958 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5622 u107 107),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z3048 121),Z7040,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4393 u93 93),Z387,Z387⟩,⟨(R u84 Z1227 84),Z5202,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5816 u107 107) u127 127),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3427,Z7151,Z3427,Z3427⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4702,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u84 Z1435 84),(R Z5343 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2500,Z6758,Z2500,Z2500⟩,⟨Z3635,Z7271,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3939 u107 107),(R Z7502 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z4876 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1779,(R (R Z5512 u93 93) u107 107),Z1779,Z1779⟩,⟨Z2842,Z6902,Z2842,Z2842⟩⟩,⟨⟨(R Z269 u38 38),(R Z4114 u78 78),(R Z7694 u28 28),(R Z269 u38 38)⟩,⟨Z1107,(R Z4979 u78 78),Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R Z5646 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7065,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4466 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5229 u93 93),Z1296,Z1296⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5842 u127 127),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4743 u76 76) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5385 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2560,Z6788,Z2560,Z2560⟩,⟨Z3670,Z7314,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4004 u76 76),Z7571,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z4901 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R (R Z5552 u93 93) u107 107),Z1825,Z1825⟩,⟨(R u116 Z2910 116),Z6926,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4260 u93 93),(R (R Z7738 u28 28) u31 31),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5001 u78 78) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5686 u127 127),Z2030,Z2030⟩,⟨Z3325,(R Z7086 u31 31),Z3325,Z3325⟩⟩,⟨⟨Z499,(R Z4595 u107 107),Z499,Z499⟩,⟨(R Z1339 u122 122),(R Z5282 u107 107),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2402,Z6716,Z2402,Z2402⟩,⟨Z3531,(R Z7217 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z754,(R (R Z4790 u76 76) u107 107),Z754,Z754⟩,⟨Z1643,(R Z5407 u127 127),Z1643,Z1643⟩,⟨(R Z2637 u52 52),Z6818,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3756,Z7370,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,(R Z4055 u78 78),(R Z7599 u31 31),Z87⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4937 u78 78),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1857,(R Z5579 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2961 121),Z6985,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4312 u127 127),(R Z7770 u31 31),(R u7 Z340 7)⟩,⟨Z1197,(R Z5039 u78 78),Z1197,Z1197⟩,⟨(R u102 Z2071 102),(R Z5793 u107 107),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3375,Z7121,Z3375,Z3375⟩⟩,⟨⟨Z548,(R Z4648 u127 127),Z548,Z548⟩,⟨Z1384,(R Z5318 u107 107),Z1384,Z1384⟩,⟨(R (R Z2452 u107 107) u127 127),Z6740,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3579,Z7243,Z3579,Z3579⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4811 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u1 Z1672 1),Z5437,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),(R Z6845 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3823,Z7418,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7463,(R u1 Z7 1)⟩,⟨Z864,(R (R Z4837 u76 76) u127 127),Z864,Z864⟩,⟨(R u106 Z1753 106),Z5492,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u117 Z2764 117),Z6888,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4094 u78 78),Z7661,(R Z189 u76 76)⟩,⟨Z1076,(R Z4963 u78 78),Z1076,Z1076⟩,⟨(R u102 Z1957 102),Z5626,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7046,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4399 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R Z5208 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z5821,Z2204,Z2204⟩,⟨Z3437,Z7158,Z3437,Z3437⟩⟩,⟨⟨(R Z651 u93 93),(R Z4707 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5347,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2515 57),Z6764,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3644,Z7278,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3967,(R (R Z7522 u28 28) u31 31),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R Z4882 u76 76) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1790,(R Z5516 u93 93),Z1790,Z1790⟩,⟨(R u117 Z2852 117),(R Z6907 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4119 u78 78) u127 127),Z7707,(R u102 Z292 102)⟩,⟨Z1114,(R Z4985 u78 78),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5672 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),Z7071,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z443,Z4482,Z443,Z443⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5234 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z5852 u127 127),Z2310,Z2310⟩,⟨Z3501,Z7196,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4748 u76 76) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5391,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6795,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3692,(R Z7333 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4020 u76 76),(R Z7578 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R Z4922 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5564 u93 93),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2922 116),Z6939,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4278 u107 107),(R Z7743 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z5024 u78 78) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,Z5691,Z2047,Z2047⟩,⟨Z3335,Z7096,Z3335,Z3335⟩⟩,⟨⟨Z514,(R Z4614 u107 107),Z514,Z514⟩,⟨Z1361,Z5293,Z1361,Z1361⟩,⟨Z2407,Z6720,Z2407,Z2407⟩,⟨Z3550,Z7221,Z3550,Z3550⟩⟩,⟨⟨Z771,(R Z4794 u76 76),Z771,Z771⟩,⟨Z1650,Z5415,Z1650,Z1650⟩,⟨(R u116 Z2644 116),Z6823,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3763,Z7383,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u78 78),Z7609,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4943 u78 78) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 Z1862 108),(R (R Z5586 u93 93) u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3018,(R Z6994 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R Z7779 u31 31),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R Z5044 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,(R Z5797 u107 107),Z2083,Z2083⟩,⟨Z3382,(R (R Z7128 u28 28) u31 31),Z3382,Z3382⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4662,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1389,Z5322,Z1389,Z1389⟩,⟨(R u46 Z2458 46),Z6745,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3594,(R Z7251 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4817 u76 76) u93 93) u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1692 65),(R Z5442 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6850 u31 31),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3827,Z7436,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,Z7471,(R u1 Z14 1)⟩,⟨Z882,(R Z4847 u76 76),Z882,Z882⟩,⟨Z1765,(R Z5498 u127 127),Z1765,Z1765⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6892 u31 31),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4100 u78 78),Z7675,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z4967 u78 78) u93 93),Z1088,Z1088⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5632,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7052,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4416 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),Z5216,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,(R Z5827 u127 127),Z2209,Z2209⟩,⟨Z3445,Z7175,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4731 u127 127),Z657,Z657⟩,⟨(R u126 Z1541 126),Z5355,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6779,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3651,Z7295,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3976 u76 76) u78 78),(R Z7526 u28 28),(R u65 Z32 65)⟩,⟨Z908,(R Z4887 u76 76),Z908,Z908⟩,⟨(R Z1813 u107 107),(R (R Z5523 u93 93) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2864 117),Z6914,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4199 u93 93),Z7718,(R u7 Z314 7)⟩,⟨(R Z1125 u118 118),(R (R Z4990 u78 78) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R Z5677 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3315 u127 127),Z7075,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z462 u42 42),Z4492,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1322,Z5244,Z1322,Z1322⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5861 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3517,Z7204,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),(R Z4772 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1634,(R Z5396 u127 127),Z1634,Z1634⟩,⟨(R (R Z2611 u118 118) u122 122),Z6807,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3701,Z7346,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u76 76),Z7585,(R u65 Z64 65)⟩,⟨Z969,(R (R Z4928 u78 78) u107 107),Z969,Z969⟩,⟨(R u116 Z1847 116),(R Z5569 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2941 57),Z6953,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4286,(R Z7749 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5029 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u38 38),(R Z5697 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩,⟨⟨Z519,Z4624,Z519,Z519⟩,⟨Z1370,(R Z5302 u127 127),Z1370,Z1370⟩,⟨Z2423,Z6731,Z2423,Z2423⟩,⟨Z3566,(R Z7228 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z777,(R Z4800 u76 76),Z777,Z777⟩,⟨Z1654,(R Z5419 u93 93),Z1654,Z1654⟩,⟨(R u116 Z2648 116),Z6832,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3780,(R Z7402 u31 31),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4066 u78 78) u93 93),Z7618,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4947 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1893 u38 38),Z5592,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3022 57),(R Z7002 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4358,Z7797,(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),(R (R Z5050 u78 78) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2105 u42 42),(R Z5802 u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3388,(R Z7132 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z602,Z4668,Z602,Z602⟩,⟨Z1393,(R Z5328 u93 93),Z1393,Z1393⟩,⟨(R u108 Z2485 108),Z6750,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3614,(R Z7257 u31 31),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4821 u76 76) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5451,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2703 116),Z6860,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3833,Z7441,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z7480,(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z4871 u76 76) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,Z5506,Z1771,Z1771⟩,⟨Z2831,Z6896,Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4110 u78 78),(R Z7689 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4973 u78 78) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7058 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4434 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5222 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u44 44),(R Z5836 u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3470,Z7182,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4737 u76 76) u78 78) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1585,Z5361,Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R Z6784 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7300,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u76 76),Z7552,(R u1 Z36 1)⟩,⟨Z928,(R Z4892 u76 76),Z928,Z928⟩,⟨(R Z1817 u107 107),(R Z5527 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6920,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R (R Z7733 u28 28) u31 31),(R u71 Z319 71)⟩,⟨Z1129,(R Z4996 u78 78),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5681,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,Z7081,Z3320,Z3320⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4510 u127 127),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1331,Z5251,Z1331,Z1331⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5872 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3524,Z7210,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4783 u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1639,Z5401,Z1639,Z1639⟩,⟨Z2632,Z6811,Z2632,Z2632⟩,⟨Z3739,(R Z7356 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u76 76),(R Z7591 u28 28),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4932 u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1851,(R Z5574 u93 93),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6972 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4306,(R Z7760 u28 28),(R u7 Z336 7)⟩,⟨Z1182,(R Z5034 u78 78),Z1182,Z1182⟩,⟨(R u102 Z2059 102),(R Z5707 u127 127),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3357,Z7110,Z3357,Z3357⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4643,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1375,(R Z5311 u127 127),Z1375,Z1375⟩,⟨(R (R Z2448 u107 107) u127 127),Z6735,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3572,(R Z7238 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z783,(R Z4806 u76 76),Z783,Z783⟩,⟨(R u1 Z1663 1),(R (R Z5430 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R Z6840 u28 28),Z2656,Z2656⟩,⟨Z3786,(R Z7413 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z159,(R Z4071 u78 78),Z7637,Z159⟩,⟨(R u84 Z1017 84),(R (R Z4952 u78 78) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1899 102),(R Z5617 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3032 57),Z7022,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4386 u93 93) u107 107),Z7818,(R u71 Z368 71)⟩,⟨Z1222,Z5193,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5809 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,(R Z7140 u31 31),Z3415,Z3415⟩⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨(R u84 Z1425 84),(R Z5335 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2489,(R Z6754 u28 28),Z2489,Z2489⟩,⟨Z3619,Z7265,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R Z4826 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R Z5480 u107 107) u127 127),Z1712,Z1712⟩,⟨(R u116 Z2709 116),Z6869,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3854,(R Z7447 u28 28),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7455 u31 31),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4833 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5487 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u117 Z2757 117),Z6885,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4089 u78 78),(R Z7647 u28 28),(R Z166 u20 20)⟩,⟨(R u117 Z1056 117),(R Z4959 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z5623 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3059 121),Z7042,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4394 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,Z5203,Z1232,Z1232⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5817,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3428,Z7152,Z3428,Z3428⟩⟩,⟨⟨(R Z647 u78 78),Z4703,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1438 84),Z5344,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2504 u110 110),Z6759,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3639,Z7272,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3947,Z7506,(R u65 Z23 65)⟩,⟨Z897,(R Z4877 u76 76),Z897,Z897⟩,⟨Z1782,(R Z5513 u93 93),Z1782,Z1782⟩,⟨Z2843,Z6903,Z2843,Z2843⟩⟩,⟨⟨(R Z270 u38 38),(R Z4115 u78 78),(R Z7699 u31 31),(R Z270 u38 38)⟩,⟨Z1108,(R (R Z4982 u78 78) u107 107),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7068,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4477 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5230 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z5846 u127 127),Z2295,Z2295⟩,⟨Z3495,(R Z7192 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4744 u76 76) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),(R Z5387 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2570,Z6790,Z2570,Z2570⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4014 u76 76) u107 107),Z7572,(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z4902 u76 76) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,(R (R Z5554 u93 93) u107 107),Z1831,Z1831⟩,⟨(R u116 Z2911 116),Z6934,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4265,(R (R Z7740 u28 28) u31 31),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5021 u78 78) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z5687,Z2035,Z2035⟩,⟨Z3326,Z7088,Z3326,Z3326⟩⟩,⟨⟨Z500,(R Z4596 u107 107),Z500,Z500⟩,⟨(R Z1340 u122 122),Z5285,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2403,Z6717,Z2403,Z2403⟩,⟨Z3545,(R Z7218 u31 31),Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z4791 u76 76),Z758,Z758⟩,⟨Z1644,Z5409,Z1644,Z1644⟩,⟨(R u116 Z2640 116),(R Z6819 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3757,Z7371,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R Z4056 u78 78),Z7605,Z88⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4938 u78 78) u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5580 u93 93) u127 127),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2962 121),Z6986,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R Z7771 u31 31),(R u7 Z341 7)⟩,⟨Z1198,(R Z5040 u78 78),Z1198,Z1198⟩,⟨(R u102 Z2072 102),(R Z5794 u107 107),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩,⟨⟨Z551,Z4650,Z551,Z551⟩,⟨Z1385,Z5319,Z1385,Z1385⟩,⟨(R (R Z2453 u107 107) u127 127),Z6741,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3589,(R (R Z7248 u28 28) u31 31),Z3589,Z3589⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4812 u76 76) u127 127),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u1 Z1674 1),Z5438,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2695 116),(R Z6847 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3824,Z7420,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,Z7465,(R u1 Z11 1)⟩,⟨Z869,(R Z4841 u76 76),Z869,Z869⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5493 u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6889,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z194,(R Z4095 u78 78),Z7667,Z194⟩,⟨Z1077,(R Z4964 u78 78),Z1077,Z1077⟩,⟨(R u102 Z1963 102),Z5627,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7047,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4403 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z5209,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2206,(R Z5822 u127 127),Z2206,Z2206⟩,⟨Z3439,Z7162,Z3439,Z3439⟩⟩,⟨⟨Z653,Z4722,Z653,Z653⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5349,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2516 57),(R Z6769 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3645,Z7284,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3971 u127 127),(R Z7523 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R Z4883 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1791,(R Z5518 u93 93),Z1791,Z1791⟩,⟨(R u117 Z2854 117),Z6910,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4120 u78 78) u127 127),Z7709,(R Z294 u78 78)⟩,⟨Z1116,(R Z4986 u78 78),Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R Z5673 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3304 126),(R Z7072 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z446,Z4486,Z446,Z446⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R Z2321 u61 61),Z5855,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,Z7197,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4749 u76 76) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5392,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6796 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3694,Z7336,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4022 u76 76),Z7581,(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z4923 u78 78) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5565 u93 93) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2923 116),Z6940,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4279 u107 107),(R Z7745 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5026 u78 78) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2049,(R Z5692 u127 127),Z2049,Z2049⟩,⟨Z3337,(R Z7097 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z515,(R Z4615 u107 107),Z515,Z515⟩,⟨(R (R Z1363 u28 28) u31 31),Z5295,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2411,(R Z6721 u28 28),Z2411,Z2411⟩,⟨Z3551,Z7222,Z3551,Z3551⟩⟩,⟨⟨Z774,(R Z4796 u76 76),Z774,Z774⟩,⟨Z1651,(R Z5416 u127 127),Z1651,Z1651⟩,⟨(R u116 Z2645 116),Z6826,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3775,Z7385,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4061 u78 78),Z7612,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4944 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1863 116),(R Z5589 u107 107),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3019 57),(R Z6995 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R Z7782 u31 31),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),(R Z5045 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5799 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R Z7129 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4663,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1390,Z5324,Z1390,Z1390⟩,⟨Z2463,Z6747,Z2463,Z2463⟩,⟨Z3595,(R Z7252 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z811,(R (R Z4818 u76 76) u93 93),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5446,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2700 116),(R Z6851 u31 31),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3828,Z7437,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,Z7474,(R u1 Z15 1)⟩,⟨Z883,(R (R Z4848 u76 76) u127 127),Z883,Z883⟩,⟨Z1767,Z5500,Z1767,Z1767⟩,⟨(R (R u117 Z2771 117) u125 125),Z6893,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4102 u78 78),Z7677,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4970 u78 78) u93 93) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5633,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u108 Z3107 108),Z7054,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4418 u93 93) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),Z5217,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2210 u44 44),Z5830,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3446,(R Z7178 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4734 u76 76) u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1544 126),Z5356,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6780,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z7296,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3982 u76 76),(R Z7528 u28 28),(R u65 Z33 65)⟩,⟨Z909,(R (R Z4888 u76 76) u127 127),Z909,Z909⟩,⟨Z1814,(R Z5524 u93 93),Z1814,Z1814⟩,⟨(R Z2876 u127 127),Z6916,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4218 u107 107),Z7720,(R u7 Z315 7)⟩,⟨(R Z1126 u118 118),(R (R Z4993 u78 78) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),(R Z5678 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7076,Z3317,Z3317⟩⟩,⟨⟨(R Z464 u42 42),Z4494,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1325,Z5245,Z1325,Z1325⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5862 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,(R Z7205 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),(R Z4777 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,Z5397,Z1635,Z1635⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩,⟨Z3716,Z7347,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u76 76),(R (R Z7588 u28 28) u31 31),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z4929 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1848,(R Z5570 u93 93),Z1848,Z1848⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4287,(R Z7751 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z5030 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,(R Z5701 u127 127),Z2055,Z2055⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩,⟨⟨Z531,Z4628,Z531,Z531⟩,⟨Z1372,Z5304,Z1372,Z1372⟩,⟨Z2426,Z6732,Z2426,Z2426⟩,⟨Z3568,Z7230,Z3568,Z3568⟩⟩,⟨⟨Z779,(R Z4801 u76 76),Z779,Z779⟩,⟨Z1657,(R Z5423 u93 93),Z1657,Z1657⟩,⟨(R u116 Z2649 116),Z6833,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3782,Z7404,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4067 u78 78) u93 93),Z7624,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4949 u78 78),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5593,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z3029 57),(R Z7003 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4362,Z7798,(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5054 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5804 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3390,(R Z7134 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z605,(R Z4670 u127 127),Z605,Z605⟩,⟨Z1421,(R Z5332 u93 93),Z1421,Z1421⟩,⟨(R u108 Z2486 108),Z6751,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3615,(R Z7258 u31 31),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4823 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5452,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6863,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3835,(R (R Z7444 u28 28) u31 31),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R Z7491 u28 28),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R (R Z4873 u76 76) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1773,(R Z5507 u127 127),Z1773,Z1773⟩,⟨Z2832,Z6898,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4111 u78 78),(R Z7690 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z4976 u78 78) u93 93),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5642 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R Z7059 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4442,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5223 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5837 u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3471,Z7183,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4738 u76 76) u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1600 u93 93),(R Z5362 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2548 121),Z6785,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7301,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3994 u76 76) u93 93),Z7554,(R u1 Z37 1)⟩,⟨Z932,(R (R Z4893 u76 76) u127 127),Z932,Z932⟩,⟨Z1818,(R Z5529 u93 93),Z1818,Z1818⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6922 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R (R Z7734 u28 28) u31 31),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z4997 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,Z7082,Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z4590 u107 107),Z493,Z493⟩,⟨(R Z1336 u122 122),Z5252,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6713,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3527,Z7212,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4785 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5402 u127 127),Z1640,Z1640⟩,⟨Z2633,Z6812,Z2633,Z2633⟩,⟨Z3742,(R Z7357 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4044 u76 76),(R Z7592 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),(R Z4934 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5575 u93 93),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4307,(R Z7762 u28 28),(R u7 Z337 7)⟩,⟨Z1184,(R (R Z5035 u78 78) u127 127),Z1184,Z1184⟩,⟨Z2064,(R Z5789 u107 107),Z2064,Z2064⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4644,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1377,(R Z5312 u127 127),Z1377,Z1377⟩,⟨(R Z2449 u107 107),Z6737,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3574,Z7240,Z3574,Z3574⟩⟩,⟨⟨Z794,(R Z4807 u76 76),Z794,Z794⟩,⟨(R u1 Z1666 1),Z5431,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R Z6841 u28 28),Z2657,Z2657⟩,⟨Z3787,Z7415,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4074 u78 78),Z7640,(R Z162 u20 20)⟩,⟨Z1023,(R Z4953 u78 78),Z1023,Z1023⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5618 u107 107),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z3033 57),Z7024,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4387 u93 93) u107 107),Z7824,(R u71 Z369 71)⟩,⟨Z1223,(R Z5194 u93 93),Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R (R Z5810 u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,Z7145,Z3422,Z3422⟩⟩,⟨⟨Z621,Z4687,Z621,Z621⟩,⟨Z1427,(R Z5337 u93 93),Z1427,Z1427⟩,⟨(R u108 Z2497 108),(R Z6755 u31 31),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4829 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,Z5481,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6871,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3858,(R Z7448 u28 28),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7458 u31 31),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4835 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1746 106),Z5488,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2758 117),Z6886,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4091 u78 78),(R Z7649 u28 28),(R u84 Z179 84)⟩,⟨(R u117 Z1062 117),(R Z4960 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1951 102),(R (R Z5624 u107 107) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7043 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4395 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5205,Z1235,Z1235⟩,⟨Z2200,Z5818,Z2200,Z2200⟩,⟨Z3430,Z7153,Z3430,Z3430⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4704,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1443 u76 76),Z5345,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,⟨Z3641,Z7273,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3955,Z7515,(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z4878 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1787,(R Z5514 u93 93),Z1787,Z1787⟩,⟨(R Z2848 u53 53),Z6904,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4116 u78 78),Z7705,(R Z271 u38 38)⟩,⟨Z1110,(R Z4983 u78 78),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5651 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3301 126),Z7069,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z436,(R Z4478 u107 107),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5232 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2299 46),Z5850,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3498,Z7194,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4745 u76 76) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5389 u107 107) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6793,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z7325,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4016 u76 76) u107 107),Z7573,(R u1 Z42 1)⟩,⟨Z943,(R (R Z4903 u76 76) u127 127),Z943,Z943⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5558 u93 93) u107 107) u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2914,(R Z6936 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z326 71),Z4266,(R Z7741 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5022 u78 78) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,Z5688,Z2036,Z2036⟩,⟨Z3328,Z7089,Z3328,Z3328⟩⟩,⟨⟨Z503,(R Z4600 u107 107),Z503,Z503⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨Z2404,Z6718,Z2404,Z2404⟩,⟨Z3546,Z7219,Z3546,Z3546⟩⟩,⟨⟨Z769,(R Z4792 u76 76),Z769,Z769⟩,⟨Z1646,Z5410,Z1646,Z1646⟩,⟨(R u116 Z2642 116),Z6821,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3760,Z7377,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4058 u78 78),Z7606,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4939 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1859 108),(R Z5584 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2963 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4322,(R Z7776 u31 31),(R u7 Z342 7)⟩,⟨Z1202,(R (R Z5041 u78 78) u127 127),Z1202,Z1202⟩,⟨Z2076,(R (R Z5795 u107 107) u127 127),Z2076,Z2076⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨Z1386,Z5320,Z1386,Z1386⟩,⟨Z2454,Z6742,Z2454,Z2454⟩,⟨Z3591,(R Z7249 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4813 u76 76) u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1675 1),Z5440,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6848 u31 31),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3825,Z7428,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7468,(R u1 Z12 1)⟩,⟨Z871,(R Z4843 u76 76),Z871,Z871⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5496,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6890,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4096 u78 78),Z7668,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z4965 u78 78) u127 127),Z1079,Z1079⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5630,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7048,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4414 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1245 57),Z5214,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z5825,Z2207,Z2207⟩,⟨Z3441,Z7164,Z3441,Z3441⟩⟩,⟨⟨Z654,(R Z4729 u127 127),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5351 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z6772,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,Z7293,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3974 u76 76) u78 78),(R Z7524 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R Z4884 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1794,(R Z5519 u93 93),Z1794,Z1794⟩,⟨(R u117 Z2855 117),Z6911,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4192,Z7712,(R u7 Z304 7)⟩,⟨Z1119,(R Z4988 u78 78),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z5674 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3305 126),(R Z7073 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z452,Z4488,Z452,Z452⟩,⟨Z1319,Z5240,Z1319,Z1319⟩,⟨Z2336,(R Z5856 u127 127),Z2336,Z2336⟩,⟨Z3505,Z7199,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4750 u76 76) u78 78) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5394,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2590 116),Z6800,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3696,Z7337,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4023 u76 76),Z7582,(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R Z4924 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1845,(R Z5566 u93 93),Z1845,Z1845⟩,⟨(R Z2928 u118 118),Z6941,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u71 Z330 71),Z4284,(R Z7747 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5027 u78 78) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u38 38),Z5693,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨Z517,(R (R Z4618 u107 107) u127 127),Z517,Z517⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5297 u127 127),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2412,Z6724,Z2412,Z2412⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩,⟨⟨Z775,(R Z4797 u76 76),Z775,Z775⟩,⟨Z1652,(R Z5417 u127 127),Z1652,Z1652⟩,⟨(R u116 Z2646 116),(R Z6829 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3776,Z7387,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4062 u78 78),Z7613,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4945 u78 78),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5590,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3020 57),(R Z6996 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4344,(R Z7784 u31 31),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R (R Z5046 u78 78) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),(R Z5800 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,(R Z7130 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4666,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1391,(R Z5326 u127 127),Z1391,Z1391⟩,⟨(R u46 Z2469 46),Z6748,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3596,(R Z7254 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4819 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5448,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6853 u31 31),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3829,Z7438,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z7476,(R u1 Z16 1)⟩,⟨Z884,(R (R Z4868 u76 76) u107 107),Z884,Z884⟩,⟨Z1768,Z5501,Z1768,Z1768⟩,⟨Z2825,Z6894,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4103 u78 78),Z7679,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4971 u78 78) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5637 u127 127),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7056,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4419 u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5219,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u44 44),(R Z5831 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3452,Z7180,Z3452,Z3452⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4735 u76 76) u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5357,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 Z2542 121),Z6782,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,(R Z7297 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u76 76),(R Z7533 u31 31),(R u65 Z34 65)⟩,⟨Z915,(R Z4889 u76 76),Z915,Z915⟩,⟨(R Z1815 u107 107),(R Z5525 u93 93),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2878,Z6917,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),Z4224,Z7722,(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),(R Z4994 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),(R (R Z5679 u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z7077,Z3318,Z3318⟩⟩,⟨⟨(R u106 Z476 106),Z4502,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1326,(R Z5246 u127 127),Z1326,Z1326⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5867 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3521,Z7207,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4781 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5398,Z1637,Z1637⟩,⟨Z2625,(R Z6809 u31 31),Z2625,Z2625⟩,⟨Z3722,(R (R Z7353 u28 28) u31 31),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u76 76),(R Z7589 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z4930 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1849 108),(R (R Z5571 u93 93) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2946 57),Z6964,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4291,(R Z7753 u28 28),Z334⟩,⟨(R u71 Z1174 71),(R Z5031 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2057 102),Z5705,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3353,Z7104,Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),Z4632,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1373,Z5305,Z1373,Z1373⟩,⟨Z2429,Z6733,Z2429,Z2429⟩,⟨Z3569,Z7232,Z3569,Z3569⟩⟩,⟨⟨Z780,(R (R Z4804 u76 76) u107 107),Z780,Z780⟩,⟨Z1658,(R Z5424 u93 93),Z1658,Z1658⟩,⟨Z2651,Z6834,Z2651,Z2651⟩,⟨Z3783,Z7405,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4068 u78 78) u93 93),(R Z7633 u28 28),Z141⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4950 u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5596,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z3030 57),Z7010,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4366 u127 127),Z7800,(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R (R Z5055 u78 78) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5805 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3412,(R Z7138 u31 31),Z3412,Z3412⟩⟩,⟨⟨Z609,(R Z4671 u127 127),Z609,Z609⟩,⟨(R u84 Z1422 84),(R Z5333 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2487 108),Z6752,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3616,(R Z7259 u31 31),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4824 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R Z5453 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6864,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3837,(R Z7445 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3895 u76 76),Z7494,(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R (R Z4874 u76 76) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1776,(R Z5508 u127 127),Z1776,Z1776⟩,⟨Z2833,Z6900,Z2833,Z2833⟩⟩,⟨⟨Z247,(R Z4112 u78 78),(R Z7691 u28 28),Z247⟩,⟨Z1104,(R (R Z4977 u78 78) u93 93),Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z5644,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7061,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4443,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5227 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5838,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3472,Z7188,Z3472,Z3472⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4739 u76 76) u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5382 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6786,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3666,(R Z7310 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3996 u76 76) u93 93),Z7558,(R u1 Z38 1)⟩,⟨Z935,(R Z4896 u76 76),Z935,Z935⟩,⟨Z1819,(R Z5530 u93 93),Z1819,Z1819⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6923 u31 31),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R (R Z7735 u28 28) u31 31),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z4999 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5684,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,Z7084,Z3322,Z3322⟩⟩,⟨⟨Z496,(R Z4592 u107 107),Z496,Z496⟩,⟨(R Z1337 u122 122),Z5256,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6714,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3528,Z7215,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z749 71),(R Z4786 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,Z5405,Z1641,Z1641⟩,⟨(R Z2634 u52 52),Z6813,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3743,(R Z7359 u28 28),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4046 u76 76) u127 127),(R Z7594 u28 28),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4935 u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u108 Z1853 108),(R (R Z5576 u93 93) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2956 121),(R Z6982 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4308,(R Z7767 u28 28),(R u7 Z338 7)⟩,⟨Z1186,(R Z5036 u78 78),Z1186,Z1186⟩,⟨(R u102 Z2069 102),(R Z5790 u107 107),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z545 u107 107),(R Z4646 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,Z5314,Z1378,Z1378⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6738 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3575,Z7241,Z3575,Z3575⟩⟩,⟨⟨Z804,(R Z4808 u76 76),Z804,Z804⟩,⟨(R u1 Z1668 1),Z5435,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2658,(R Z6842 u28 28),Z2658,Z2658⟩,⟨Z3789,Z7416,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4086 u78 78) u107 107),(R (R Z7643 u28 28) u31 31),Z163⟩,⟨Z1028,(R Z4954 u78 78),Z1028,Z1028⟩,⟨(R u102 Z1902 102),(R Z5619 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3034 57),Z7038,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4391 u93 93),Z7847,(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),Z5196,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5814 u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3424,Z7146,Z3424,Z3424⟩⟩,⟨⟨Z625,Z4688,Z625,Z625⟩,⟨(R u84 Z1429 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2498 108),Z6756,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3632,Z7267,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),(R Z4830 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1728,Z5482,Z1728,Z1728⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6873,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3859,(R Z7450 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7461,(R u1 Z6 1)⟩,⟨Z859,(R Z4836 u76 76),Z859,Z859⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5491,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u117 Z2761 117),Z6887,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4092 u78 78),(R Z7654 u31 31),(R u84 Z186 84)⟩,⟨(R Z1070 u93 93),(R Z4961 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1954 102),Z5625,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3071,Z7045,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z395 1),(R Z4396 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),(R Z5207 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z5820,Z2202,Z2202⟩,⟨Z3433,Z7155,Z3433,Z3433⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4706 u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5346,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z6763,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3963,Z7516,(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4881 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,(R Z5515 u93 93),Z1788,Z1788⟩,⟨(R Z2849 u53 53),Z6906,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4118 u78 78) u127 127),Z7706,(R u102 Z289 102)⟩,⟨Z1113,(R Z4984 u78 78),Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R Z5652 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),Z7070,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,(R Z4479 u107 107),Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5233 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2302 46),(R Z5851 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3500,Z7195,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4746 u76 76) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5390,Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6794,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3691,Z7326,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4018 u76 76),Z7575,(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R Z4921 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5559 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2921 116),(R Z6937 u31 31),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4268,(R Z7742 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5023 u78 78) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,Z5690,Z2038,Z2038⟩,⟨Z3333,Z7090,Z3333,Z3333⟩⟩,⟨⟨Z512,(R Z4610 u107 107),Z512,Z512⟩,⟨Z1355,Z5292,Z1355,Z1355⟩,⟨Z2406,Z6719,Z2406,Z2406⟩,⟨Z3547,Z7220,Z3547,Z3547⟩⟩,⟨⟨Z770,(R Z4793 u76 76),Z770,Z770⟩,⟨Z1649,(R Z5411 u127 127),Z1649,Z1649⟩,⟨(R u116 Z2643 116),Z6822,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3762,Z7378,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4059 u78 78),Z7607,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4940 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z5585 u93 93) u127 127),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6993 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4334 u107 107),(R Z7777 u31 31),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R Z5042 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2081,(R Z5796 u107 107),Z2081,Z2081⟩,⟨Z3380,Z7127,Z3380,Z3380⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4655,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1388,Z5321,Z1388,Z1388⟩,⟨(R u46 Z2456 46),Z6743,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3593,(R Z7250 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4814 u76 76) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),Z5441,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2697 116),(R Z6849 u31 31),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3826,(R Z7434 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,Z7469,(R u1 Z13 1)⟩,⟨Z873,(R Z4844 u76 76),Z873,Z873⟩,⟨(R u106 Z1758 106),Z5497,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4098 u78 78),Z7673,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z4966 u78 78) u93 93),Z1082,Z1082⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5631 u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7050,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4415 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,Z5826,Z2208,Z2208⟩,⟨Z3443,Z7173,Z3443,Z3443⟩⟩,⟨⟨(R u46 Z656 46),(R Z4730 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1539 126),(R Z5354 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2522 57),Z6773,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3649,Z7294,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3975 u76 76) u78 78),(R Z7525 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z4886 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1803,(R (R Z5520 u93 93) u127 127),Z1803,Z1803⟩,⟨(R u117 Z2863 117),Z6912,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4196,Z7713,(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),(R Z4989 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2010 71),(R Z5675 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3306 126),Z7074,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z457,Z4490,Z457,Z457⟩,⟨Z1320,Z5242,Z1320,Z1320⟩,⟨(R (R Z2342 u110 110) u125 125),Z5860,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3506,Z7202,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4770 u76 76) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1633,Z5395,Z1633,Z1633⟩,⟨(R u116 Z2602 116),Z6806,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3697,Z7340,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4024 u76 76),Z7583,(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R Z4925 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1846 108),(R Z5567 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2939 57),Z6943,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4285,(R Z7748 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5028 u78 78) u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u38 38),Z5696,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3341,Z7100,Z3341,Z3341⟩⟩,⟨⟨Z518,Z4623,Z518,Z518⟩,⟨(R Z1365 u28 28),Z5301,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,Z6725,Z2413,Z2413⟩,⟨Z3564,Z7227,Z3564,Z3564⟩⟩,⟨⟨Z776,(R (R Z4798 u76 76) u127 127),Z776,Z776⟩,⟨Z1653,(R Z5418 u93 93),Z1653,Z1653⟩,⟨(R u116 Z2647 116),Z6831,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3778,(R Z7401 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4064 u78 78),Z7617,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4946 u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨(R u57 Z3021 57),(R Z6998 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R Z7788 u31 31),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R Z5049 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2099 57),(R (R Z5801 u107 107) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3386,(R Z7131 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨Z1392,(R Z5327 u93 93),Z1392,Z1392⟩,⟨(R (R Z2479 u44 44) u64 64),Z6749,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3613,(R Z7256 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4820 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5449,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6856,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3830,Z7439,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,Z7478,(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R Z4869 u76 76) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1770,(R Z5502 u127 127),Z1770,Z1770⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4104 u78 78),(R (R Z7688 u28 28) u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4972 u78 78) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z5638,Z1977,Z1977⟩,⟨(R u108 Z3116 108),Z7057,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z421 65),Z4422,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5221 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),Z5835,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3469,Z7181,Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z4736 u76 76) u78 78),Z663,Z663⟩,⟨Z1584,Z5358,Z1584,Z1584⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6783 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3661,(R Z7298 u31 31),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R Z3986 u76 76),Z7541,Z35⟩,⟨Z917,(R Z4891 u76 76),Z917,Z917⟩,⟨(R Z1816 u107 107),(R Z5526 u93 93),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2888,Z6918,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),Z4227,Z7724,(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),(R Z4995 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),Z5680,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7079,Z3319,Z3319⟩⟩,⟨⟨(R u106 Z486 106),Z4506,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1328,(R Z5249 u107 107),Z1328,Z1328⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3522,Z7209,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z4782 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5400,Z1638,Z1638⟩,⟨Z2629,Z6810,Z2629,Z2629⟩,⟨Z3735,(R Z7355 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4038 u76 76),(R Z7590 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z4931 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1850 116),(R Z5572 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4304,(R Z7754 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5033 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2058 102),(R Z5706 u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3355,Z7106,Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4640,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1374,(R Z5306 u127 127),Z1374,Z1374⟩,⟨Z2431,Z6734,Z2431,Z2431⟩,⟨Z3570,Z7233,Z3570,Z3570⟩⟩,⟨⟨Z782,(R Z4805 u76 76),Z782,Z782⟩,⟨Z1659,(R Z5425 u93 93),Z1659,Z1659⟩,⟨Z2652,(R (R Z6839 u28 28) u31 31),Z2652,Z2652⟩,⟨Z3784,Z7406,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z156,(R Z4070 u78 78),Z7636,Z156⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4951 u78 78) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1897 u53 53),(R Z5597 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4374 u93 93),Z7809,(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),(R (R Z5056 u78 78) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5806 u107 107) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3413,(R Z7139 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z615,(R Z4672 u127 127),Z615,Z615⟩,⟨Z1424,(R Z5334 u93 93),Z1424,Z1424⟩,⟨Z2488,Z6753,Z2488,Z2488⟩,⟨Z3617,(R Z7262 u31 31),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,(R Z5479 u107 107),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6866,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3840,(R Z7446 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,Z7495,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1777,(R Z5509 u93 93),Z1777,Z1777⟩,⟨Z2834,Z6901,Z2834,Z2834⟩⟩,⟨⟨Z268,(R Z4113 u78 78),(R Z7692 u28 28),Z268⟩,⟨Z1105,(R (R (R Z4978 u78 78) u93 93) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5645,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7062,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4462,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5228 u93 93),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5840,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3489,Z7189,Z3489,Z3489⟩⟩,⟨⟨Z705,(R (R (R Z4742 u76 76) u78 78) u107 107),Z705,Z705⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5383 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6787,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3668,Z7313,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u76 76),(R Z7568 u28 28),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R Z4897 u76 76) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R (R Z5531 u93 93) u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6925,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4259 u93 93),(R (R Z7736 u28 28) u31 31),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5000 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5685,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,(R Z7085 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z497,(R Z4594 u107 107),Z497,Z497⟩,⟨(R Z1338 u122 122),(R Z5279 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2401,Z6715,Z2401,Z2401⟩,⟨Z3530,Z7216,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z751 71),(R Z4787 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,Z5406,Z1642,Z1642⟩,⟨(R Z2635 u52 52),Z6815,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3753,(R Z7364 u31 31),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4054 u78 78),(R Z7596 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R (R Z4936 u78 78) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1856 116),(R Z5578 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2957 121),Z6984,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4310 u127 127),(R Z7769 u31 31),(R u7 Z339 7)⟩,⟨Z1191,(R Z5037 u78 78),Z1191,Z1191⟩,⟨(R u102 Z2070 102),(R Z5791 u107 107),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3373,Z7120,Z3373,Z3373⟩⟩,⟨⟨Z547,(R Z4647 u127 127),Z547,Z547⟩,⟨Z1379,Z5315,Z1379,Z1379⟩,⟨(R Z2451 u127 127),(R Z6739 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3578,Z7242,Z3578,Z3578⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4810 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u1 Z1669 1),Z5436,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2665,(R Z6843 u28 28),Z2665,Z2665⟩,⟨Z3818,Z7417,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4087 u78 78) u107 107),(R Z7645 u28 28),(R Z164 u20 20)⟩,⟨(R Z1046 u53 53),(R (R Z4957 u78 78) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5620 u107 107),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z3046 121),Z7039,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,(R Z4392 u93 93),Z386,Z386⟩,⟨(R u84 Z1226 84),Z5200,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5815 u107 107) u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3425,Z7149,Z3425,Z3425⟩⟩,⟨⟨Z638,(R Z4692 u127 127),Z638,Z638⟩,⟨(R u84 Z1431 84),Z5340,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2499 108),Z6757,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3633,Z7269,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R Z4831 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5485,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6875,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3860,(R Z7452 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33156 ok33156)
