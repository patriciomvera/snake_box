import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31490 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150485875051465343020) (lf 155653) (lf 155653)) (node (lf 10994736881380318601250) (lf 134701180813348) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15101206673) (lf 7674566191972782178324) (lf 15101206673) (lf 15101206673)) (lf 2039929)) (node (node (lf 3288473609) (lf 136355146301546) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 134704134553680) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245066955) (lf 828753601907441700) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 10404224882845128286226) (lf 136354743648356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 175926223028256) (lf 972858889278226440) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 999913477626265638) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 123705863954589) (lf 1130500273425743892) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333810761) (lf 122059078811656) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 1071975470918910040) (lf 1925227) (lf 1925227)) (lf 3375485))) (node (node (node (lf 1409359877) (lf 8634112148975479734316) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 1130507971215212582) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 999913476418306068) (lf 51133264076821) (lf 51133264076821)) (lf 9445854497302812229816)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 138001997414468) (lf 12550824083) (lf 12550824083)) (node (lf 14832853205) (lf 8560081973902582349860) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 1286173) (lf 138000118136840) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 101166075904008) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008067021611234) (lf 101166881472560) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3375445)) (node (node (lf 11476967587) (lf 1103478675795738646) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360290619458) (lf 6493920523659648335884) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 7315742821) (lf 972886377069330500) (lf 7315742821) (lf 7315742821)) (lf 8043555121041219354652))) (node (node (node (lf 9887652997286160605188) (lf 119859653066816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318390243469) (lf 134701583466538) (lf 97318390243469) (lf 97318390243469)) (node (lf 1540279456575832086) (lf 1044936278686892054) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 2007277)) (node (node (lf 117108525670547) (lf 9150593976835685220424) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911211163) (lf 1130534361642156102) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177917086) (lf 999910178957115428) (lf 122610177917086) (lf 122610177917086)) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 16443490312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042054213) (lf 792726996127137800) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 7969930285327948841008) (lf 135805324288199) (lf 135805324288199)) (lf 3440993)) (node (node (lf 125905692565667) (lf 134702523695130) (lf 125905692565667) (lf 125905692565667)) (node (lf 129757137731786) (lf 6493974566855176880140) (lf 129757137731786) (lf 129757137731786)) (node (lf 131407411994799) (lf 8781623065464292442182) (lf 131407411994799) (lf 131407411994799)) (lf 8265096193911231774748))) (node (node (node (lf 647199) (lf 1736788) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1130512369932877872) (lf 3154468903) (lf 3154468903)) (node (lf 136903762026697) (lf 828753601639006240) (lf 136903762026697) (lf 136903762026697)) (lf 3162371)) (node (node (lf 12416458901) (lf 128657088397396) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244511) (lf 1103512766159634536) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345441489) (lf 855785095410728998) (lf 141302345441489) (lf 141302345441489)) (lf 3391797)) (node (node (lf 12819095707) (lf 1130496974353940492) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 118759604551688) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 118759604551748) (lf 57731273498697) (lf 57731273498697)) (lf 3309935)) (node (node (lf 2617548809) (lf 1130507970812559392) (lf 2617548809) (lf 2617548809)) (node (lf 16040730831) (lf 891813890684928012) (lf 16040730831) (lf 16040730831)) (lf 2056439) (lf 119858310889516)))) (node (node (node (node (lf 548883) (lf 8486457131592242069548) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 1130517866685792292) (lf 102815948431523) (lf 102815948431523)) (node (lf 696403) (lf 828753600833699860) (lf 696403) (lf 696403)) (lf 206716307046488)) (node (node (lf 5436219409) (lf 105565599039546) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 134705745166440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675210) (lf 7969741127546529169444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 102815008792731) (lf 137998104625160) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 792716001010696200) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 1044957170481561638) (lf 15772442819) (lf 15772442819)) (lf 3211591)) (node (node (lf 15100813469) (lf 1130512368053829652) (lf 15100813469) (lf 15100813469)) (node (lf 119311039013063) (lf 1044949469739221000) (lf 119311039013063) (lf 119311039013063)) (node (lf 58830516477995) (lf 936853181466968126) (lf 58830516477995) (lf 58830516477995)) (lf 3473789))) (node (node (node (lf 2483134469) (lf 136350985551916) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 1130512369261789222) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544200349672429731860) (lf 6125057705276382412822) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2056411)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (node (lf 169328146415636) (lf 16846143556) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843421) (lf 936849888569327652) (lf 1843421) (lf 1843421)) (lf 3195163)) (node (node (lf 15944730714125) (lf 16845832200) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602263833815416992) (lf 936838887815544840) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008067021611172) (lf 122058140155952) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3539285)) (node (node (lf 12013854883) (lf 1130512368188047382) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 7305577262904345001996) (lf 14698537163) (lf 14698537163)) (node (lf 1941739) (lf 972891874627551300) (lf 1941739) (lf 1941739)) (lf 109961632350236))) (node (node (node (lf 95117487743109) (lf 128655746220096) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 1130517867088445482) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901717) (lf 6493974574551758274586) (lf 8120901717) (lf 8120901717)) (lf 1941693)) (node (node (lf 117108525670533) (lf 136352864600136) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 1130534361910591562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401323098144) (lf 999917875538624548) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3309863)) (node (node (lf 1302559) (lf 134706147213320) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 101166881308680) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 999917876343930928) (lf 127008828350631) (lf 127008828350631)) (lf 3391845)) (node (node (lf 125355399856260) (lf 1130512368456482842) (lf 125355399856260) (lf 125355399856260)) (node (lf 129757137682572) (lf 7674566187574735667212) (lf 129757137682572) (lf 129757137682572)) (node (lf 131407344681134) (lf 8560262142076933308496) (lf 131407344681134) (lf 131407344681134)) (lf 119857237147676))) (node (node (node (lf 1433745) (lf 128657491050586) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1103500667773452336) (lf 7449468967) (lf 7449468967)) (node (lf 15101272265) (lf 101165807730720) (lf 15101272265) (lf 15101272265)) (lf 3227907)) (node (node (lf 101165808402580) (lf 9150593986731289870426) (lf 101165808402580) (lf 101165808402580)) (node (lf 11732417495893935505438) (lf 720652908340805640) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8302034753247350751392) (lf 936849888703545382) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522869)) (node (node (lf 14966841503) (lf 1130507969470382092) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 104458168549384) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 972886383511928902) (lf 66527500738633) (lf 66527500738633)) (lf 3391859)) (node (node (lf 7046750217) (lf 1130517866417356832) (lf 7046750217) (lf 7046750217)) (node (lf 14966972615) (lf 1071957875780075532) (lf 14966972615) (lf 14966972615)) (lf 2056419) (lf 128654404042796)))) (node (node (node (node (lf 1335429) (lf 8412697176895033917484) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 1103509463061299236) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 7674638249566820237332) (lf 14295916739) (lf 14295916739)) (lf 136905775456473)) (node (node (lf 11879587985) (lf 116560715481146) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 1130514569895690302) (lf 105564995961004) (lf 105564995961004)) (node (lf 1810525) (lf 999892586770808868) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 120409073885339) (lf 137999044263944) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744817) (lf 720660604922314760) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134568226422340206660) (lf 891813892698193962) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3162443)) (node (node (lf 12953329809) (lf 1103509461987557396) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874766045382) (lf 1071975465952673800) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407411765419) (lf 999907981678657598) (lf 131407411765419) (lf 131407411765419)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 138003608813606) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098999269854716114) (lf 828753600967917590) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2105595)) (node (node (lf 14161240211) (lf 128655746220096) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1103496271203270726) (lf 1531963) (lf 1531963)) (node (lf 1810589) (lf 1071957877390688292) (lf 1810589) (lf 1810589)) (lf 3440925)) (node (node (lf 88521223397525) (lf 16844881928) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 792724797103849480) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 8560145030894435418160) (lf 57731273252903) (lf 57731273252903)) (lf 3277145)) (node (node (lf 8338730055520019054755) (lf 138003608682518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 999880490532110348) (lf 15772377291) (lf 15772377291)) (node (lf 1941677) (lf 1044953867785797700) (lf 1941677) (lf 1941677)) (lf 125354795368476))) (node (node (node (lf 95118293049477) (lf 119860189937736) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1130531061228175402) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287332425) (lf 828753601236353050) (lf 53332287332425) (lf 53332287332425)) (lf 25636487230)) (node (node (lf 152834129715218) (lf 9150566961834990714964) (lf 152834129715218) (lf 152834129715218)) (node (lf 12685107373) (lf 1103512764549021776) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212065) (lf 7674611237864660615206) (lf 123710025212065) (lf 123710025212065)) (lf 3195179)) (node (node (lf 2080595991) (lf 1130485979237498892) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 936845484885409800) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 104465953226814) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539301)) (node (node (lf 1324114368627269666) (lf 1103509462390210586) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5436465223) (lf 7674593209172499939340) (lf 5436465223) (lf 5436465223)) (lf 811059) (lf 9150593952646429409308))) (node (node (node (lf 1695919) (lf 128657893703776) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1130531061630828592) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1044936279357980704) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 118759605141654) (lf 128657491050586) (lf 118759605141654) (lf 118759605141654)) (node (lf 105565935583406) (lf 101164465094664) (lf 105565935583406) (lf 105565935583406)) (node (lf 9445746396616225063072) (lf 1071957877524906022) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3522875)) (node (node (lf 10625612834976808796176) (lf 1103500665357533196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964745) (lf 1044939574134423560) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 936859785516154954) (lf 136904835916005) (lf 136904835916005)) (lf 3375481)) (node (node (lf 7046832137) (lf 1103473179177041956) (lf 7046832137) (lf 7046832137)) (node (lf 12396644407632502259728) (lf 6493947549655459119124) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1859763) (lf 8043618180232095678508)))) (node (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (node (lf 1053944579064430763) (lf 1103478676869480486) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981901281160872082) (lf 1044936278552674324) (lf 981901281160872082) (lf 981901281160872082)) (lf 141303956054201)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 105564995944592) (lf 1103509464806129726) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321749) (lf 7305703376888051138596) (lf 6510321749) (lf 6510321749)) (lf 3178773)) (node (node (lf 981871590655615122) (lf 137999715434504) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288670369) (lf 122056528363528) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568226422339960868) (lf 8560199070791429079082) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3178833)) (node (node (lf 1335331) (lf 1130491477466808342) (lf 1335331) (lf 1335331)) (node (lf 127557846040777) (lf 5903624713299868942348) (lf 127557846040777) (lf 127557846040777)) (node (lf 9224444023324234301610) (lf 999917877283455038) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506559))) (node (node (node (lf 4899020805) (lf 1523770) (lf 4899020805) (lf 4899020805)) (node (lf 130304007577771) (lf 1103478677137915946) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098999269854716052) (lf 999895884366217238) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 2105589)) (node (node (lf 5704491029) (lf 9150539933640156676168) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629402) (lf 134705074192454) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 936838887815807012) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211553)) (node (node (lf 88521223348365) (lf 134704133701640) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 936839987327189000) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 7969885249331675054128) (lf 128108608643239) (lf 128108608643239)) (lf 3490139)) (node (node (lf 6778363941) (lf 1130493676758532122) (lf 6778363941) (lf 6778363941)) (node (lf 14027415693) (lf 693631312992616460) (lf 14027415693) (lf 14027415693)) (node (lf 7449960527) (lf 999913479773749318) (lf 7449960527) (lf 7449960527)) (lf 8633941003393546321948))) (node (node (node (lf 774704907479523460) (lf 119860995244116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719403) (lf 1130507971886301232) (lf 3288719403) (lf 3288719403)) (node (lf 12691900407449987481672) (lf 1044936278955327514) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 17249018081)) (node (node (lf 14563860629) (lf 8486529211176512684116) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 1103509466550960216) (lf 12684992669) (lf 12684992669)) (node (lf 123710025113761) (lf 7674638259462424887334) (lf 123710025113761) (lf 123710025113761)) (lf 3457325)) (node (node (lf 10805829783) (lf 1130493675819008012) (lf 10805829783) (lf 10805829783)) (node (lf 126457260597442) (lf 104465953177608) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076870068535266164902) (lf 122058542874686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457387)) (node (node (lf 15436406946) (lf 1130496975696117792) (lf 15436406946) (lf 15436406946)) (node (lf 7449731143) (lf 7305703363693911605260) (lf 7449731143) (lf 7449731143)) (lf 2056437) (lf 102266124582956))) (node (node (node (lf 2214731789) (lf 1867876) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 16443179076) (lf 16040452267) (lf 16040452267)) (node (lf 1558296054712647706) (lf 999917875270189088) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3211529)) (node (node (lf 50029725442067) (lf 126458870415456) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015844126878) (lf 720657306387382280) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181492323) (lf 936839987327434790) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 10625756967207516225552) (lf 1130488178797658132) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 14898724872) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 1044949475108126800) (lf 136355080093924) (lf 136355080093924)) (lf 3506553)) (node (node (lf 58827831877675) (lf 1103478676735262756) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 6125039689778361270292) (lf 15101206735) (lf 15101206735)) (lf 2007269) (lf 8043645201829859950636))))) (node (node (node (node (node (lf 286725) (lf 8043735273822407524396) (lf 286725) (lf 286725)) (node (lf 96218878664867) (lf 1103490771363348516) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085524113) (lf 999887088138846228) (lf 123709085524113) (lf 123709085524113)) (lf 206716307046488)) (node (node (lf 5435957257) (lf 2031736) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 138002669437008) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 7010510435711887654948) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 175926222913568) (lf 1044916484389896200) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 8781587019075087368230) (lf 15772475619) (lf 15772475619)) (lf 3195205)) (node (node (lf 12953329823) (lf 134702523645972) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852041) (lf 1044943972181000200) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084363) (lf 127558248497256) (lf 61030211084363) (lf 61030211084363)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 134701315031078) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 8560226080294565445652) (lf 48933972254741) (lf 48933972254741)) (lf 9187586568371679461560)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 134704133701700) (lf 102266595197074) (lf 102266595197074)) (node (lf 1810651) (lf 855785095276511268) (lf 1810651) (lf 1810651)) (lf 3277079)) (node (node (lf 18143888236565) (lf 134701985955848) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 855774093314916360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003074085041039229092) (lf 891813893100847152) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391829)) (node (node (lf 12013838499) (lf 1130500273559961622) (lf 12013838499) (lf 12013838499)) (node (lf 1486246156383641666) (lf 828743704692031500) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 7315742765) (lf 122059078811716) (lf 7315742765) (lf 7315742765)) (lf 94568469331996))) (node (node (node (lf 1206980094371930116) (lf 123158187999296) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 130304007577765) (lf 1103490771766001706) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1071957876451164182) (lf 1777753) (lf 1777753)) (lf 2007261)) (node (node (lf 10537312389) (lf 125357748158536) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 1130517869235929162) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 8560199067492894195748) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 16846143496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042021381) (lf 101166478606344) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805324288167) (lf 999913478297354288) (lf 135805324288167) (lf 135805324288167)) (lf 3490145)) (node (node (lf 125905692565637) (lf 138001058578458) (lf 125905692565637) (lf 125905692565637)) (node (lf 120960239353996) (lf 828750301761896460) (lf 120960239353996) (lf 120960239353996)) (node (lf 131407344877774) (lf 1071978770393317446) (lf 131407344877774) (lf 131407344877774)) (lf 116558702215196))) (node (node (node (lf 647215) (lf 136353669906516) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1130514568956166192) (lf 4228243499) (lf 4228243499)) (node (lf 14564368585) (lf 7674593220167616217120) (lf 14564368585) (lf 14564368585)) (lf 3187075)) (node (node (lf 14563942549) (lf 136353669906516) (lf 14563942549) (lf 14563942549)) (node (lf 4362592315) (lf 1130534363923857512) (lf 4362592315) (lf 4362592315)) (node (lf 123709622460577) (lf 101166210383910) (lf 123709622460577) (lf 123709622460577)) (lf 3424565)) (node (node (lf 14966579355) (lf 1103478675124649996) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 14899675144) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274597) (lf 14899675204) (lf 7047274597) (lf 7047274597)) (lf 3342703)) (node (node (lf 7046750245) (lf 137999447261216) (lf 7046750245) (lf 7046750245)) (node (lf 13893198023) (lf 936849886958714892) (lf 13893198023) (lf 13893198023)) (lf 2023651) (lf 123156845821996)))) (node (node (node (node (lf 548899) (lf 116559775957036) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 1103500666968145956) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 7674593213570546450452) (lf 6107603027) (lf 6107603027)) (lf 141303956300009)) (node (node (lf 10805715085) (lf 8486403096093294919738) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 134706147819630) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224371956933029675162) (lf 8560036937906308562980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 120407194837147) (lf 137998641561608) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 101165136265224) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 7305703380186586021930) (lf 15772442787) (lf 15772442787)) (lf 3227975)) (node (node (lf 106113677893777) (lf 1130514567077117972) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107132035271) (lf 1071971067906097160) (lf 128107132035271) (lf 128107132035271)) (node (lf 13355938164705535475786) (lf 972881979022803006) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506557))) (node (node (node (lf 4630618117) (lf 105565599039546) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 1130514568285077542) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544182333624451366932) (lf 6493992586751244533782) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2056379)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (node (lf 20669825044) (lf 134705744511044) (lf 20669825044) (lf 20669825044)) (node (lf 15101304989) (lf 972878685588357156) (lf 15101304989) (lf 15101304989)) (lf 3244315)) (node (node (lf 18143888187405) (lf 134702925594632) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 972867685371379720) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1044936280431722544) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 15235080355) (lf 1130514567211335702) (lf 15235080355) (lf 15235080355)) (node (lf 15772278987) (lf 7453151215494289850380) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 122059749982276) (lf 15906726061) (lf 15906726061)) (lf 116558702215196))) (node (node (node (lf 95118293082253) (lf 1572928) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 134705073963050) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510288969) (lf 720660607338283034) (lf 6510288969) (lf 6510288969)) (lf 1810621)) (node (node (lf 954848892909928580) (lf 8265123246295321624660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224218816401005428890) (lf 138003609157712) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323032608) (lf 8560262117887677497380) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408169)) (node (node (lf 2214846491) (lf 138004682096648) (lf 2214846491) (lf 2214846491)) (node (lf 4899528771) (lf 855780690384781320) (lf 4899528771) (lf 4899528771)) (node (lf 135805726941383) (lf 8560262124484747264048) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 1130514567479771162) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137731724) (lf 7305649320498383061004) (lf 129757137731724) (lf 129757137731724)) (node (lf 131407076245678) (lf 8781623070961850581072) (lf 131407076245678) (lf 131407076245678)) (lf 9150566931048665137180))) (node (node (node (lf 1695889) (lf 1785946) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 134705074012208) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 891813892027105312) (lf 16711950553) (lf 16711950553)) (lf 3285391)) (node (node (lf 118757994446996) (lf 8634103167064992415834) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115691405487) (lf 738667307118723080) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397716005191840) (lf 972878685722574886) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 1130512367516958732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 891817184522125320) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032805) (lf 122059079745606) (lf 8121032805) (lf 8121032805)) (lf 3424627)) (node (node (lf 3288637449) (lf 138003608764448) (lf 3288637449) (lf 3288637449)) (node (lf 16040714439) (lf 999917873928011788) (lf 16040714439) (lf 16040714439)) (lf 2056403) (lf 1409068)))) (node (node (node (node (lf 1597573) (lf 8486484153190006341676) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 1103512761596231716) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 7969786154746709934100) (lf 14295916691) (lf 14295916691)) (lf 136905775456441)) (node (node (lf 14027071633) (lf 8486484160886587736122) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 1130517868430622782) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321755) (lf 828759099465662500) (lf 6510321755) (lf 6510321755)) (lf 3260687)) (node (node (lf 120409073901723) (lf 134700912082952) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 101165404733448) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568226422340206628) (lf 936849888971980842) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3195211)) (node (node (lf 15100813457) (lf 1130531059751780372) (lf 15100813457) (lf 15100813457)) (node (lf 118761216090310) (lf 127558247841800) (lf 118761216090310) (lf 118761216090310)) (node (lf 129207851638955) (lf 8560181067388035842110) (lf 129207851638955) (lf 129207851638955)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 125356808634426) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1103509463195516966) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 7674593214670058078230) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056429)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 1130517868967493702) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195727) (lf 7969849213937586257956) (lf 123710025195727) (lf 123710025195727)) (lf 3490077)) (node (node (lf 88521223397517) (lf 134703462531080) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 101166210138120) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 891809487940780080) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 1351717) (lf 1103509462121775126) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 8559955859918876213260) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 127558247841860) (lf 1957999) (lf 1957999)) (lf 128653330300956))) (node (node (node (lf 10537246853) (lf 123158724870216) (lf 10537246853) (lf 10537246853)) (node (lf 8707709974640019669132) (lf 1103512761998884906) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769429) (lf 7674593216869081333786) (lf 66526963769429) (lf 66526963769429)) (lf 3129406)) (node (node (lf 10604437650) (lf 8412724220483030745172) (lf 10604437650) (lf 10604437650)) (node (lf 12685107357) (lf 1130534362313244752) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179345) (lf 828759099599880230) (lf 123710025179345) (lf 123710025179345)) (lf 3244331)) (node (node (lf 4228112411) (lf 1130488178260787212) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 972874282441244680) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 891817192172601406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083)) (node (node (lf 127005338427555) (lf 1130534358689366042) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 999890386136907788) (lf 7449747535) (lf 7449747535)) (lf 679987) (lf 125354795368476))) (node (node (node (lf 113261375897744) (lf 1835104) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040468655) (lf 1103512762401538096) (lf 16040468655) (lf 16040468655)) (node (lf 51133398212635) (lf 7674701306558673305632) (lf 51133398212635) (lf 51133398212635)) (lf 3449251)) (node (node (lf 118759605141652) (lf 136354072559706) (lf 118759605141652) (lf 118759605141652)) (node (lf 105565935583390) (lf 936825693675814920) (lf 105565935583390) (lf 105565935583390)) (node (lf 1859683) (lf 7674701309857208188966) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 10625756950164884652048) (lf 138003608600588) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259986953) (lf 108856349327368) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659657) (lf 972888582535184458) (lf 128108608659657) (lf 128108608659657)) (lf 3408249)) (node (node (lf 1333122667527847972) (lf 1130494776941264932) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1513254010252492816) (lf 693635711039127572) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1728691) (lf 8264979109117012951084)))) (node (node (node (node (lf 106663500726404) (lf 9150593961442522431532) (lf 106663500726404) (lf 106663500726404)) (node (lf 1053944578930204834) (lf 1130500274633703462) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1744981) (lf 936830091722784788) (lf 1744981) (lf 1744981)) (lf 136904835801273)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1130531062570352702) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 7674638258362913259556) (lf 6510321693) (lf 6510321693)) (lf 3195157)) (node (node (lf 981886983952629915) (lf 134701314785288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197695665) (lf 747687700647411720) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132963) (lf 8560226092389193351210) (lf 130307766132963) (lf 130307766132963)) (lf 3211601)) (node (node (lf 2885984291) (lf 1130493676490096662) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 8560262132181328658494) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539327))) (node (node (node (lf 4899086345) (lf 136351925076026) (lf 4899086345) (lf 4899086345)) (node (lf 103915460059301) (lf 1130500274902138922) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973270551) (lf 855785094336987158) (lf 5973270551) (lf 5973270551)) (lf 2105581)) (node (node (lf 10182981046450943836164) (lf 8634058121173113978952) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414162721943142426) (lf 138003609075782) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373598) (lf 122056797093924) (lf 123160269373598) (lf 123160269373598)) (lf 3244321)) (node (node (lf 121506840682637) (lf 138002668584968) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 972868784883023880) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 999907980739133488) (lf 135805726957799) (lf 135805726957799)) (lf 3539291)) (node (node (lf 827429) (lf 1130494776270176282) (lf 827429) (lf 827429)) (node (lf 14832722061) (lf 7305604284502109274124) (lf 14832722061) (lf 14832722061)) (node (lf 7449927759) (lf 8560226107782356140102) (lf 7449927759) (lf 7449927759)) (lf 105563585773596))) (node (node (node (lf 253969) (lf 123159530176596) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 134701986119728) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493385) (lf 999903581216161818) (lf 123709622493385) (lf 123709622493385)) (lf 17249018049)) (node (node (lf 12416458903) (lf 125358553464916) (lf 12416458903) (lf 12416458903)) (node (lf 864795044787617948) (lf 134705745477736) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345490593) (lf 7969786164642314584102) (lf 141302345490593) (lf 141302345490593)) (lf 3522861)) (node (node (lf 12819112095) (lf 1103473177566429196) (lf 12819112095) (lf 12819112095)) (node (lf 126457663258823) (lf 12348588040) (lf 126457663258823) (lf 126457663258823)) (node (lf 9076870067985174806694) (lf 1044939579503476798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539307)) (node (node (lf 15436464295) (lf 1103478676466827296) (lf 15436464295) (lf 15436464295)) (node (lf 14027448523) (lf 7969786150348663422988) (lf 14027448523) (lf 14027448523)) (lf 2007267) (lf 105564659515436))) (node (node (node (lf 3288473613) (lf 136354743648356) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 134703463465030) (lf 12819226791) (lf 12819226791)) (node (lf 1558296054712582170) (lf 8560262115688654241824) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3227913)) (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 747678904554258440) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 7674737338654227218470) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 10625756967207516209168) (lf 1130491477332590612) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57730333745221) (lf 127550328700936) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 1071971072872398928) (lf 128108541542600) (lf 128108541542600)) (lf 3539321)) (node (node (lf 10994520702001000833058) (lf 1130500274499485732) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123709085573321) (lf 6493974571253223391252) (lf 123709085573321) (lf 123709085573321)) (lf 2007253) (lf 105564659515436))))) (node (node (node (node (node (lf 548869) (lf 8265096202707324796972) (lf 548869) (lf 548869)) (node (lf 102816082665643) (lf 1130512369127571492) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229322158224) (lf 7674584206371291693076) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 25233924200)) (node (node (lf 3288604689) (lf 8043645209526441345082) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 134704671424600) (lf 4362477615) (lf 4362477615)) (node (lf 122610245001371) (lf 7305658340891777351716) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 10404369013426501156891) (lf 136355146301546) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115691421881) (lf 738672804676943880) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 8560262118987189125158) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 10805813393) (lf 138001058529300) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874249) (lf 972891874627551240) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801099) (lf 1071984267011932264) (lf 61030076801099) (lf 61030076801099)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 128654404042796) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 137999849914406) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 8781623037976501747732) (lf 51132995510293) (lf 51132995510293)) (lf 9445854496202495295672)) (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (node (lf 20669939748) (lf 134704670638148) (lf 20669939748) (lf 20669939748)) (node (lf 14832853149) (lf 101166076166180) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 18143888236557) (lf 138000520839176) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 90164517175304) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867797004452) (lf 936849889374634032) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3424597)) (node (node (lf 15235063971) (lf 1130507970141470742) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188972619) (lf 7010429357724455305228) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7315693613) (lf 1044943972181000260) (lf 7315693613) (lf 7315693613)) (lf 102265050841116))) (node (node (node (lf 1206988890464952324) (lf 125357211287616) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 130304007577741) (lf 1130512369530224682) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510288981) (lf 999903580947726358) (lf 6510288981) (lf 6510288981)) (lf 2007229)) (node (node (lf 14295474325) (lf 126457259802696) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029098) (lf 1130522267282505802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 7969930278730879074340) (lf 53332287299617) (lf 53332287299617)) (lf 3227943)) (node (node (lf 8117414155484147122316) (lf 134705744510984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868501719538221060) (lf 936842186350477320) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608413863) (lf 8560226095687728234544) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)) (node (node (lf 94569074278532) (lf 1130507970409906202) (lf 94569074278532) (lf 94569074278532)) (node (lf 129756332376204) (lf 720652910756888588) (lf 129756332376204) (lf 129756332376204)) (node (lf 131407344877742) (lf 8781623067663315697738) (lf 131407344877742) (lf 131407344877742)) (lf 8265123215508996046876))) (node (node (node (lf 1216014783430770704) (lf 123159932829786) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 7449468971) (lf 1103496269726875696) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 7674638256163890004000) (lf 16711885013) (lf 16711885013)) (lf 3195139)) (node (node (lf 14564139157) (lf 8412724223781565628506) (lf 14564139157) (lf 14564139157)) (node (lf 4228341807) (lf 666609712007053320) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 891813892429758502) (lf 141302345375905) (lf 141302345375905)) (lf 3473717)) (node (node (lf 12819095703) (lf 1130500272888872972) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 127555697704968) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 127555697705028) (lf 8121032807) (lf 8121032807)) (lf 3482023)) (node (node (lf 3288653833) (lf 1130512368859136032) (lf 3288653833) (lf 3288653833)) (node (lf 14966972619) (lf 972878683977744396) (lf 14966972619) (lf 14966972619)) (lf 2023635) (lf 125355869110316)))) (node (node (node (node (lf 1161964990027153412) (lf 9150539918246993887276) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129205167038635) (lf 134705073913892) (lf 129205167038635) (lf 129205167038635)) (node (lf 745555) (lf 7969741118750436147220) (lf 745555) (lf 745555)) (lf 141303956299993)) (node (node (lf 11879456909) (lf 109963645616186) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 138001460527166) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029609626) (lf 7305676355290286866468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162383)) (node (node (lf 102814874558611) (lf 134700240912392) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744825) (lf 936831191234035720) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 7969786166841337839658) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 123705863938193) (lf 1130517865612050452) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906183) (lf 122060286918664) (lf 128107668906183) (lf 128107668906183)) (node (lf 13355938164705535475754) (lf 7674737351848366751806) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539325))) (node (node (node (lf 2483200005) (lf 109963645616186) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 1103496269055787046) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200348022960848916) (lf 828752501456273430) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 893021)) (node (node (lf 14161207443) (lf 125357211287616) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 138004682096708) (lf 16711688377) (lf 16711688377)) (node (lf 1810645) (lf 122058140057636) (lf 1810645) (lf 1810645)) (lf 3277083)) (node (node (lf 10478164982626875818004) (lf 138001460477960) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4765294659) (lf 122056796831752) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 1071957878195994672) (lf 61029942616135) (lf 61029942616135)) (lf 3408215)) (node (node (lf 12013887651) (lf 1103500666028621846) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 7674512144379207122956) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 1044949469739221060) (lf 1941733) (lf 1941733)) (lf 119857237147676))) (node (node (node (lf 10537279629) (lf 136352327729216) (lf 10537279629) (lf 10537279629)) (node (lf 8707709976289488486564) (lf 138003608846378) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8120967257) (lf 7305631313796454940698) (lf 8120967257) (lf 8120967257)) (lf 9445858999802391134396)) (node (node (lf 1237015) (lf 8412697198885266473044) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1103509466014089296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 8781695104366632828964) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522857)) (node (node (lf 2214846487) (lf 1103463281961631756) (lf 2214846487) (lf 2214846487)) (node (lf 6912811079) (lf 96761587040264) (lf 6912811079) (lf 6912811079)) (node (lf 131407143297191) (lf 8781623053369664536624) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 125355869642884) (lf 1130517866014703642) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 7969732107153134878732) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 1044957173300133968) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 8412724189696705167388))) (node (node (node (lf 1433759) (lf 136354072559706) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 138003608895536) (lf 11879702699) (lf 11879702699)) (node (lf 16711885001) (lf 936849888300892192) (lf 16711885001) (lf 16711885001)) (lf 3293443)) (node (node (lf 972878685320429716) (lf 8634112174264247173210) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691405471) (lf 765688905285599240) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746397716005126304) (lf 122058140074022) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391803)) (node (node (lf 1318945) (lf 1130514566540247052) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 936853181466918920) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 1044943977549987910) (lf 7047258185) (lf 7047258185)) (lf 3539315)) (node (node (lf 7046832165) (lf 1103509462792863776) (lf 7046832165) (lf 7046832165)) (node (lf 16040845519) (lf 8560262104693537964044) (lf 16040845519) (lf 16040845519)) (lf 2056371) (lf 136350985551916)))) (node (node (node (node (lf 1335443) (lf 119858310889516) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 1130534359360454692) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698569923) (lf 8560081965106489327636) (lf 14698569923) (lf 14698569923)) (lf 141303956185305)) (node (node (lf 14027202705) (lf 8634058113476532584506) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 1130522266477199422) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869909) (lf 7010555471708161441828) (lf 6241869909) (lf 6241869909)) (lf 3293455)) (node (node (lf 120409073868947) (lf 137999446966280) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 101165807435784) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134550210374361710628) (lf 972878685991010346) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3244363)) (node (node (lf 15101075617) (lf 1130534358286712852) (lf 15101075617) (lf 15101075617)) (node (lf 127557309112518) (lf 5534689831825006821388) (lf 127557309112518) (lf 127557309112518)) (node (lf 9224444023324234498250) (lf 7969930293024530235454) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 126456320278586) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 1103512761730449446) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098997070630109332) (lf 828759098526138390) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2056413)) (node (node (lf 1220629) (lf 8265096218100487585864) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1103500669249847366) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 999903581887250468) (lf 123710025195679) (lf 123710025195679)) (lf 3522845)) (node (node (lf 86322065875085) (lf 138001997414408) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 855775192826560520) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 936845484885573680) (lf 131407277777123) (lf 131407277777123)) (lf 3391835)) (node (node (lf 303139) (lf 1130534358420930582) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 8781316788803793485836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960551) (lf 999910181238816838) (lf 7449960551) (lf 7449960551)) (lf 1277980))) (node (node (node (lf 11610988677) (lf 128656283091016) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488437388) (lf 1130534359763107882) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865737) (lf 101165405077530) (lf 66526426865737) (lf 66526426865737)) (lf 25636487230)) (node (node (lf 10805764245) (lf 123159530176596) (lf 10805764245) (lf 10805764245)) (node (lf 12953559213) (lf 134705074339928) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179297) (lf 7010555472807673069606) (lf 123710025179297) (lf 123710025179297)) (lf 3260715)) (node (node (lf 4228112407) (lf 1130491476795719692) (lf 4228112407) (lf 4228112407)) (node (lf 113263121064130) (lf 122057602236424) (lf 113263121064130) (lf 113263121064130)) (node (lf 8781695141208057757862) (lf 936853188446388286) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851)) (node (node (lf 11678310562) (lf 1130493677161185312) (lf 11678310562) (lf 11678310562)) (node (lf 5302214727) (lf 7305676342096147333132) (lf 5302214727) (lf 5302214727)) (lf 203416228479026) (lf 128653330300956))) (node (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1130534360165761072) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 999903581618815008) (lf 50033349713947) (lf 50033349713947)) (lf 3383707)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 122055186022408) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 7969849215037097885734) (lf 6913040483) (lf 6913040483)) (lf 3277119)) (node (node (lf 10625756967207516225564) (lf 1130534357749841932) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933703852101) (lf 114354578554888) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 972891881070067792) (lf 136904835915977) (lf 136904835915977)) (lf 3424633)) (node (node (lf 1333122667527831560) (lf 1103475378200330276) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12396644407632502259728) (lf 7305604288900155785236) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9224480056518695862450) (lf 8633913990591875072044)))) (node (node (node (node (lf 1089541) (lf 125355869110316) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422562) (lf 134702523793446) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 122055723352084) (lf 51132995625029) (lf 51132995625029)) (lf 9445854497302812360920)) (node (node (lf 1812111379) (lf 9150611983537613340730) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 1130534361105285182) (lf 483379) (lf 483379)) (node (lf 6241820701) (lf 7969786163542802956324) (lf 6241820701) (lf 6241820701)) (lf 3227925)) (node (node (lf 981886983818403986) (lf 137999849668616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 141300197630113) (lf 765702099425329160) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425509) (lf 1071978768514269226) (lf 128108474425509) (lf 128108474425509)) (lf 3244369)) (node (node (lf 2886000675) (lf 1130494776001740822) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 6124985642184786214924) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444022773874507946) (lf 8781695118660283990078) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 94568469331996))) (node (node (node (lf 1188989885118226436) (lf 109964048269376) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 95119232770189) (lf 138001058709546) (lf 95119232770189) (lf 95119232770189)) (node (lf 188022394601542) (lf 936849887629803542) (lf 188022394601542) (lf 188022394601542)) (lf 2105565)) (node (node (lf 10537312403) (lf 119860189937736) (lf 10537312403) (lf 10537312403)) (node (lf 105016045559979) (lf 1103509465343000646) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926708908190) (lf 999907979933827108) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277089)) (node (node (lf 103914386137229) (lf 134704670638088) (lf 103914386137229) (lf 103914386137229)) (node (lf 1017928978064261315) (lf 122056931065864) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407277777095) (lf 8560181059691454447664) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 3020201989) (lf 1130496975293464602) (lf 3020201989) (lf 3020201989)) (node (lf 15906463885) (lf 7674539165976971395084) (lf 15906463885) (lf 15906463885)) (node (lf 13503516619794991923246) (lf 999917877820325958) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 8043681221830785957916))) (node (node (node (lf 385041) (lf 125358553464916) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 138000521003056) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 999917874867535898) (lf 136904298930389) (lf 136904298930389)) (lf 17248821441)) (node (node (lf 14563942551) (lf 9150611997831264501844) (lf 14563942551) (lf 14563942551)) (node (lf 1564735) (lf 138004280361064) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 999895885439959078) (lf 123709890961617) (lf 123709890961617)) (lf 3309873)) (node (node (lf 14966595743) (lf 1130494775330652172) (lf 14966595743) (lf 14966595743)) (node (lf 126457663250626) (lf 108863999754248) (lf 126457663250626) (lf 126457663250626)) (node (lf 1908841) (lf 108863999754308) (lf 1908841) (lf 1908841)) (lf 3244399)) (node (node (lf 126455515504802) (lf 1130500274231050272) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448519) (lf 999895883695128588) (lf 14027448519) (lf 14027448519)) (lf 2007251) (lf 109962706092076))) (node (node (node (lf 5435957261) (lf 1884262) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 138001998348358) (lf 16040452263) (lf 16040452263)) (node (lf 12765561280206010400794) (lf 8781623044573571514400) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260681)) (node (node (lf 50031738740763) (lf 126459138850916) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 792714901499052040) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 8560181054193896308774) (lf 15772459235) (lf 15772459235)) (lf 3506497)) (node (node (lf 10805829789) (lf 1130494775867523092) (lf 10805829789) (lf 10805829789)) (node (lf 48933166948361) (lf 936857579513495560) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 122060287705176) (lf 136355080093896) (lf 136355080093896)) (lf 3187075)) (node (node (lf 10994736874783114616866) (lf 134702523777060) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15101206729) (lf 720657308803399700) (lf 15101206729) (lf 15101206729)) (lf 16712130791) (lf 7822320301741961707564))))) (node (node (node (node (node (lf 286739) (lf 8412670155297269645356) (lf 286739) (lf 286739)) (node (lf 129204361732267) (lf 1130514568150859812) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 6494001592850987663380) (lf 1728595) (lf 1728595)) (lf 25233924184)) (node (node (lf 5436088337) (lf 8633941019886220738618) (lf 5436088337) (lf 5436088337)) (node (lf 4362477613) (lf 16846143672) (lf 4362477613) (lf 4362477613)) (node (lf 120410684874907) (lf 7674593222366639472676) (lf 120410684874907) (lf 120410684874907)) (lf 3260685)) (node (node (lf 10404369013426501148690) (lf 134699569741832) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691421873) (lf 747680004065902600) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 8781623047872106397734) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 12953329821) (lf 1130507970007253012) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745161) (lf 122059749982216) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 891817184522174526) (lf 61030076604459) (lf 61030076604459)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 9150638997438796218412) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 1103490771497566246) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200349672429731908) (lf 999883789738131478) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2056427)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (node (lf 20669939732) (lf 138003205521476) (lf 20669939732) (lf 20669939732)) (node (lf 15101305045) (lf 891813892295540772) (lf 15101305045) (lf 15101305045)) (lf 3162395)) (node (node (lf 51129505521691) (lf 16443179016) (lf 51129505521691) (lf 51129505521691)) (node (lf 9445602264933327044768) (lf 891802890870751240) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008066820260004) (lf 972878686393663536) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490133)) (node (node (lf 11476983971) (lf 1103490770423824406) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519692063694914) (lf 666609715228344332) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726117) (lf 122059347279940) (lf 15906726117) (lf 15906726117)) (lf 105563585773596))) (node (node (node (lf 1206988891270258692) (lf 126456722931776) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103915460010125) (lf 1130514568553513002) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385289) (lf 6125039693076896153626) (lf 5973385289) (lf 5973385289)) (lf 1941725)) (node (node (lf 14295408773) (lf 128656283091016) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029082) (lf 138003609108554) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401323098192) (lf 8560226089090658467876) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260711)) (node (node (lf 8117414157133615890572) (lf 138004279394312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940559313576148996) (lf 1044928579017981960) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 8781587024572645507120) (lf 131407143526599) (lf 131407143526599)) (lf 3539297)) (node (node (lf 125355869642914) (lf 137999044608026) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472298791052) (lf 7305631306099873546252) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1076488969238724782) (lf 999917878491414608) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 8412697168098940895260))) (node (node (node (lf 1302673) (lf 125358956118106) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1130517867491098672) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 999895885037305888) (lf 136904298930377) (lf 136904298930377)) (lf 3219847)) (node (node (lf 14564139169) (lf 123159932829786) (lf 14564139169) (lf 14564139169)) (node (lf 4228341791) (lf 693631310173929480) (lf 4228341791) (lf 4228341791)) (node (lf 9445746397716005191888) (lf 909828290939273254) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3506485)) (node (node (lf 14966579351) (lf 134702523580428) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 130854232637448) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 936857586492899398) (lf 7047274569) (lf 7047274569)) (lf 3359091)) (node (node (lf 7046832167) (lf 1130514567882424352) (lf 7046832167) (lf 7046832167)) (node (lf 16040714443) (lf 1044936278015803404) (lf 16040714443) (lf 16040714443)) (lf 2023603) (lf 126455380754476)))) (node (node (node (node (lf 1204357) (lf 8265123224305089069100) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 138003608797220) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698586323) (lf 8560036929110215540756) (lf 14698586323) (lf 14698586323)) (lf 141303956299961)) (node (node (lf 14026940557) (lf 8265096210403906191418) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 1130512370872401982) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224362949183415074970) (lf 7969759141945038684196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211535)) (node (node (lf 120407060603027) (lf 137998775795720) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 122055857192968) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162274341) (lf 101166478819370) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 123708011454621) (lf 138003608666132) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107668971721) (lf 1044953867785797640) (lf 128107668971721) (lf 128107668971721)) (node (lf 13355929156955920744490) (lf 7969885257028256448574) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 119859250413626) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 1130517866820010022) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307530389) (lf 6494001593950499291158) (lf 119311307530389) (lf 119311307530389)) (lf 25502253148)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 1130514570432561222) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 1044936279626416164) (lf 14832803997) (lf 14832803997)) (lf 3293467)) (node (node (lf 10478164982626875768844) (lf 16442228744) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033730115) (lf 1044925280483049480) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 7969849220534656024624) (lf 61029942616103) (lf 61029942616103)) (lf 3490135)) (node (node (lf 15235113123) (lf 134705073799190) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 7969660049559096819724) (lf 15772246211) (lf 15772246211)) (node (lf 15906676909) (lf 122060286918724) (lf 15906676909) (lf 15906676909)) (lf 123155772080156))) (node (node (node (lf 11611021453) (lf 116561655005256) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 1103509463463952426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120901705) (lf 7674566195271317061658) (lf 8120901705) (lf 8120901705)) (lf 3129454)) (node (node (lf 2080563219) (lf 119860995244116) (lf 2080563219) (lf 2080563219)) (node (lf 12953559227) (lf 1130531063778312272) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212113) (lf 828755801064947750) (lf 123710025212113) (lf 123710025212113)) (lf 3162411)) (node (node (lf 4228128799) (lf 1130484879725854732) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106405347394) (lf 891809487940616200) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 135805189808295) (lf 1044957171152650288) (lf 135805189808295) (lf 135805189808295)) (lf 3506533)) (node (node (lf 1368103) (lf 138003608715290) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 828753600296828940) (lf 5436465227) (lf 5436465227)) (lf 811091) (lf 123155772080156))) (node (node (node (lf 1695903) (lf 125359358771296) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1103509463866605616) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867454554312) (lf 972878685319921696) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3318163)) (node (node (lf 118759605059732) (lf 126458467762266) (lf 118759605059732) (lf 118759605059732)) (node (lf 864796144299262110) (lf 792710503452475400) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746397715736690848) (lf 1044936279760633894) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440955)) (node (node (lf 53330676293661) (lf 1130517865075179532) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 972881979022753800) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 1071965575314260038) (lf 8121032777) (lf 8121032777)) (lf 3252619)) (node (node (lf 7046733833) (lf 1130534359092019232) (lf 7046733833) (lf 7046733833)) (node (lf 1712209) (lf 6125012668180596998164) (lf 1712209) (lf 1712209)) (lf 1859795) (lf 7822257251347178405932)))) (node (node (node (node (lf 1597587) (lf 8412724198492798189612) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 1130496976098770982) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14698569875) (lf 936849887495585812) (lf 14698569875) (lf 14698569875)) (lf 141303956185273)) (node (node (lf 936845490254913676) (lf 119859250413626) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105564995960976) (lf 138003609010238) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869853) (lf 792723698934480932) (lf 6241869853) (lf 6241869853)) (lf 3326223)) (node (node (lf 837756402579759250) (lf 134701180551176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557105825) (lf 936836688792256520) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134568224772871192612) (lf 1044928579018194986) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3293515)) (node (node (lf 8265006124671624773776) (lf 1130488178931875862) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127557845983430) (lf 5682263784414951669772) (lf 127557845983430) (lf 127557845983430)) (node (lf 9224444023324234498218) (lf 999913479236878398) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473791))) (node (node (node (lf 11074183301) (lf 128655343566906) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1130534359494672422) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269653364884) (lf 7674638250666331865110) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056381)) (node (node (lf 5704425491) (lf 116561655005256) (lf 5704425491) (lf 5704425491)) (node (lf 1414164371814629418) (lf 1130522267014070342) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373646) (lf 8560145024297365651492) (lf 123160269373646) (lf 123160269373646)) (lf 3178785)) (node (node (lf 103914386186389) (lf 138002265882632) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 891803990382395400) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 972874282441408560) (lf 128108608643271) (lf 128108608643271)) (lf 3440987)) (node (node (lf 368677) (lf 1130491477735243802) (lf 368677) (lf 368677)) (node (lf 15906513099) (lf 6125012663782550487052) (lf 15906513099) (lf 15906513099)) (node (lf 61030076833871) (lf 7969930297422576746566) (lf 61030076833871) (lf 61030076833871)) (lf 102265050841116))) (node (node (node (lf 11611119757) (lf 1638472) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 134702523875376) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 936849887898239002) (lf 66526963769417) (lf 66526963769417)) (lf 25636487230)) (node (node (lf 12416376981) (lf 9150593983432754987092) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 138003609223256) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 7305703377987562766374) (lf 141302345490641) (lf 141302345490641)) (lf 3309867)) (node (node (lf 10805829787) (lf 1103472078054785036) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177416278210) (lf 1044931877552914440) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076843046387410583718) (lf 972881985465417790) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441003)) (node (node (lf 126455515504802) (lf 1130494776672829472) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731147) (lf 7969759128750899150860) (lf 7449731147) (lf 7449731147)) (lf 2023669) (lf 136349911810076))) (node (node (node (lf 1140957193) (lf 128658162139236) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 134702926594110) (lf 12819226795) (lf 12819226795)) (node (lf 1558296054712647754) (lf 122056528658464) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 3178761)) (node (node (lf 32437539397651) (lf 9150612004428334268512) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935485086) (lf 693635708220506120) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181475939) (lf 8560145025396877279270) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 1130485979774369812) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874309) (lf 118753161936904) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 122059750834256) (lf 136904835899593) (lf 136904835899593)) (lf 3449251)) (node (node (lf 1400875) (lf 1130496975964553252) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 7674539170375017906196) (lf 14027448521) (lf 14027448521)) (lf 2040053) (lf 102266124582956)))) (node (node (node (node (lf 872488965) (lf 9150611975841031946284) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 138001058676774) (lf 1417261) (lf 1417261)) (node (lf 51133264076869) (lf 7969930269934786052116) (lf 51133264076869) (lf 51133264076869)) (lf 9445854497302812360888)) (node (node (lf 1812127763) (lf 8634112156672061128762) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 134703462531140) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 999895885305741348) (lf 15101305051) (lf 15101305051)) (lf 3162391)) (node (node (lf 981886983952621714) (lf 134701583253512) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7121298999747529801888) (lf 792723697592205320) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307766132901) (lf 855785096081817648) (lf 130307766132901) (lf 130307766132901)) (lf 3342673)) (node (node (lf 11208532131) (lf 1130496975025029142) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 6272559594774731063308) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 936857579513495620) (lf 1941613) (lf 1941613)) (lf 7822194192156302082076))) (node (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1130507971483648042) (lf 103915728511141) (lf 103915728511141)) (node (lf 188022394601494) (lf 122058139942934) (lf 188022394601494) (lf 188022394601494)) (lf 2105533)) (node (node (lf 14295408787) (lf 123158724870216) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 1130531063107223622) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269275294) (lf 8560181053094384680996) (lf 123160269275294) (lf 123160269275294)) (lf 3326241)) (node (node (lf 121506572181645) (lf 138003205521416) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 1044926379994693640) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 7674755358550294872112) (lf 131407277777063) (lf 131407277777063)) (lf 3408225)) (node (node (lf 6778363941) (lf 1130500273828397082) (lf 6778363941) (lf 6778363941)) (node (lf 15906513037) (lf 6125039685380314759180) (lf 15906513037) (lf 15906513037)) (node (lf 131407411994831) (lf 8560262136579375169606) (lf 131407411994831) (lf 131407411994831)) (lf 8043735265026314502172))) (node (node (node (lf 647185) (lf 128657088397396) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1103490772168654896) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 999889287967440928) (lf 15101272277) (lf 15101272277)) (lf 141303889002688)) (node (node (lf 14564139159) (lf 126458065109076) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244527) (lf 138004683014254) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890896033) (lf 8560081975002093977638) (lf 123709890896033) (lf 123709890896033)) (lf 3375413)) (node (node (lf 10671579287) (lf 1103475376589717516) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 114361557975048) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 114361557975108) (lf 66527500755045) (lf 66527500755045)) (lf 3285391)) (node (node (lf 3288653861) (lf 138001058627616) (lf 3288653861) (lf 3288653861)) (node (lf 14966989007) (lf 101164465553420) (lf 14966989007) (lf 14966989007)) (lf 2007219) (lf 116559775957036))) (node (node (node (lf 2214731785) (lf 1917034) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 138002266783818) (lf 16040583343) (lf 16040583343)) (node (lf 121510733439131) (lf 6494001601647080685604) (lf 121510733439131) (lf 121510733439131)) (lf 3326217)) (node (node (lf 50031738707987) (lf 128658162139236) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 936830091722391560) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 7969930279830390702118) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 106113677910173) (lf 1130496974890811412) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 972886377069330440) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080077512) (lf 1044953873154637912) (lf 136355080077512) (lf 136355080077512)) (lf 3219847)) (node (node (lf 10994736881380318609451) (lf 1130507971080994852) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14027399313) (lf 7305631310497920057364) (lf 14027399313) (lf 14027399313)) (lf 16645021926) (lf 8265042159511796252716))))))
set_option maxRecDepth 524288 in
private def p31490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c490890b033a026c06886a30ebe1b542dd81fd1e3e3c1279dc1e51d023c6479e8f3a8cd719ac2ddc6930d8e01942dd81d09d5707f40328eab0da11b3e3be86ce9e7b0f5c1ec8e9e9e773a0412f862b1d7e0a2279cc6290c4e291c7178a449e6f067429981d09e6b1dbc3624f3381a2267a798c08100f62422782c0811e0a161c49b4f2f83be079448c46638c56059474882f105f20bec0388f190cc53cb635d8f278ede19ea331ce930cc63a9e0f289108cc7035c75386630d6e3c9c0f289149e4f18a40b881790246130c25e898e9d4f097c346806507ae0f640f28e9f8c52189c49b8e2f12693a3e740825f0cce18ac7948f271d1e05947498e9113760bc44eb82fb0296035c4be81231d4d3a3e3338f271d0218a4313899d1d1e05240a6815113ae26ec74f8e731d7201c413b80171d66257450b83b5044628ac2c388249d1f199c7408f2904be18ac032868d0cc61adc7968e8f13ad3cb6315862905e20bec0bc84c3096e28c2795c58714553ca6314862707ae0f645158e2f14513c9e040891c9e4b18a42608a309e4702240324f21854a396415c46eb8f221baa78fc08100f63b3c1dc89089e3b01bc17c4f1b8c52189c717896b07722aca78cc0850102245278bc2a51e2b39a43024f059d2e3c12789c14d02a226da788ca2b0a662aba787c77f0d053c3631486271376272c2998e2f139137c62ea862f1be21d9a33ac6750ca53c2e5598f0115953c260478f07806a0162782c08112413c0e3bf86d09e030fa47764eff81fa228277ec14b024a01940218efb8d1a1df43404ef987ae0f6455746718e1e019433886969def1a440324ef5865a3bce032834f0d223bc63b7870a9ddf066410e4edb8c6e18c43158eda9ddb18a42604eeb802a0872774ceb913b93b9e314862707ae0f64772ca631c5e2982771ce2f15753b86315815b05f13b7e04483d3051119be33783d312753b761ed80728ccf09ec73c86669db70ca41784ed98dba019276bc76f0d413b5631388b10b6a22ba769c6a10ede1a4236ec66b0d2519be12f8ecf0513019434a82890cde1b72768c58713553b3e044808112753b3601a81c49d9704e47424ec98efa1a7a763c0651d133a2433b46678cce3b0e13d81d48ccf09ec7618e810c52189c00c8ec500de05240b4815b076a29340cc8a0f0cce29b2356c75f0d59199e0f58221126e09941eb858703fa1b44333868f00ca02144f54ec584f63a72761c62b0c4e069c10e4aad83360ee45568ac900620cbc0064ec18c560c24178466b8cd61a8c0684eb784e23a72740ce811d6d3afe17d82f09d7b09ec17c4ebb82a2034275cc1331d453ade74e80710c523a32360c77d0d813ad63bf86a89d6718dc319862b0c4e094412a82771d5d3ac612a8eaf83420872756c3e509811c1e3be87069d571dfc3474ea982b618ac138830f05e93a9e0b88ea580ca3a2435b4ea38c5618a408d4ea185f209c41944e9f8c56056c18582f49d3b18ac17c4e9b82c239ca74cc6b90efe1a6a74bc62b0c4e0732364c66f0d913a563c987558f0a1d52749c62b0c523a2a0e6c2770431071e0e3801103993a463158e8f86160bc2746c4c115bd3a2e054811e9d131df43464e878242048c092899512ea3a1601980589d072b047178ac89d0305a456f4e7f9cf2285273ec06700d20be273dc27b1cf3067c0ea4e779bc2180a73ac01300320712328c6510ceb1e3c33a87818f0218ba739c62b0c52047a179c3e909810bc6179806d05e139c62fd84ad0861396672c86ea9cdf06a40d585f49c930b5c2588e489cdb17dc23085750c3939ae02683ca9cd31dcc733c7850dc1399614182fe9cc7198c38c83f29cc30d3421e4e5d80e212fa265c62f099639743c14e5f834a006a72ec7850e7d1b8e06281408ce71b8c18086730df5396e3c78e598f221b7a72bc2a71c3318bc70c86e29cab112c1a68dc08ed71dac2ea47258eee1c92399c7910e65394e0c784f08e571e443954e518c560b1c164829f042d393e3588e4d8eee1b8a725c4b1009a06340a14e49831601340a14e4785ae1932722c2770429390e13a82169c8312b42d683c09c7f16a425183b1078138f63018e3b898e1d063ba87770e8138e62fc85210c8e10c271bc1a3034238b271ac2c71c5a0684719c277042d08ee0d0823b042938c61f48e0c9c5f0f8c19983b48c4b196431242cb8c560b441654e2d8c560b2a715c06700d612e2714c3e91c4f059c25c4e2585aa1932711c75f0d45388629b85410be9387e0b380d29c3b146470dc62f0e9638663bb8786834b068c0d285f49c2f0f8c1aa4e1587ca0ed2709c61d0bfa0d72708c3ed00e5383e25483c69c1b057425c4e0b8bfa188a704c4a90795381e23386249c0b17dc3124e0389b238061ef84049bff0a5c272c06d032d137e0488319052d135e13985ca899f139426f864c8977135c267864c896f12ec03784b69bfb057426c8dfb87be12f26fcc62f05fe1e0c3c286f89bef12c416c864c9beb12c43264df38c5e1ccc6f8c7910f0137be13c82189bdb18142898deb8ee61d263c287489bd317ac2ee8de78b62100e254864c87f70fec20180729bcb18146f1c6511bc31dc46efc7910f1d377605881189bb717bc2f285570aa2376613e81d49baf113422488d49bab1044209801a83bb069c13a81dc9ba7124c6e8c40d08ed373e226844f10a5) (ReplayFast.packedGroup 6 0x12dc5128a9309a62a541be8a8c944b0de454649f78c521aa43bf86b90d8f3da40b9428585f601fc2db814900ce01b44fb86c713763e0434f86a30efa1d7c3408693144a019414289f3004607ac50d8a1f051e3e7410f8f5d12b90a162db89bb05f601fc033806d050a286c4bc828f12ba087c00f8f5c944b28c40b48a2105fa3e6450d46c78b6e019c03681e50d8e0a5c4df46c78292079403f8f810d461d7c34986c71ef207845124fc38a5617327aec12500813b5e52a8f8b142928960a4806f00da189c4fd819d04c201940e88ee70a56173453a49f785f6289431b863502da16dc0a181491eba3e040f081e50d421dbc355809f024201b408089f713f629b40fb81691f1927de0368f9b1e0e283c4fb81691dae27fa7aec5b700da07940f08f5d137d289631b863502da16dc0a1812100fe052431486271376027c7c0869f0d461a843be875f0ede19dc34986ab0202040c7e18a2b1c5e0ee45148a2f144a0db47e2c02500793f0e0a48a3102d2288442482df073a01927e0c26304b229627d8c06f00da189c1ea83d715762b7c56ec54d0b9916de0b185b714623edc5078f6d149a03d40da806f00da18a431381ef03aa2b7400c8fb1076a3efe56f8fbd8b0e2b1a7a4c01f004225747a4897c9f7700941bf803c9f7309ac52a4fb780da39e273fc06d1cfd2afe2a68fb1140a07bc55f4fb586ce0d3a7d9c52b03ad3ec6037806d0c4e14fc2e645b782c63a4c4d885b702c63ebe0f28a6c9f5b18a431582e3105d3eae4f38e2f13c916de0368067052e055c0f08f6702c60bec2db8a0f02c63e2c5264fa993b23e2c4ea4f6780ce01b403f807713aa3d9c4aa45b781ea06d40ab8163029201bc03685b70ebe1a8c35e89eb029218a431580d102e20264090811c8b6f09840ce86270d261b1c03281d10a5616dc2e68ade9daf027c0a882b502023e0476b86aa9d5f212444346d78e7a1b5a4fdc6270c5627ec7578a3a9f4f09cc2e64fa19f42274a7c5c1a11f153e9603884049f471c641fa4fa1856a2952382c76f0e093e7e0d082508e1f1bdc3874f9d84ae02347cd8a1704c6288418482969f37189c315823704313e6631383cd1e5228dc7cbc2730b913e5677d80649f2700d411e8f91834207127c7c68f00c93e3651d82b514b13e2e313862b0466086a7c4c12102e13e1e15a81009f0b01dc020803d1f073c9c3424f81813e03427bfc2b503f53df6249840d08f13dee13882f49ef301b47b24f779ce6028c0a34f75850e0c0a7b9c6370c6a18a4315800f006e00d408e811f02ae051a7b8c2e305fd3dbe136821c9edb189c31582e48ddb1e143764f6b80fe05340b880d11dae1aea7b2c067052d3d7e04882968d131b5c39e86889ebb26e4783c08d04820a3a4e1c26f052d25e604682411e0d1ece0ca84f085cb069c13a821c836b18dc172816d0c6a270c7ae814112f23d7c4248f530c620b7419185d90c4e17ac3d980b910be10cc06f81b5132d3d767b281631ce60264314862b023604847af89c305ca3d74424814f01a21a7c3be86b702ea3da626184b69ecb3d7c4e182e51eba3a4c0b681b5131d3d76749816d1ed23d94318863710923d4c16e816d1eba0c927b4c6290c4e3a4c31b86350c56266c0db87e91ed21b8408d466d8dae003439e866c9ed33a4c7b24f6784820a4a752c26f03a93a26302897b8c5e1dcc3c287828dc3015c0a342e593863d8c7af88491ea618a431582e505ce1b844bd81870306065408d89790042273c25e8dfd079a0fa44e689c901060db456bc0651d1200f24bdcf5f0c5221247a9862b1222055c08d818f096e250a370c9c3136e25ec7498999036b026c31b8f5f10923d4c31882dd06463d8c31382e705ca270c06882ad01d61a8c44084430ebe0a7430386d50ee61e1437086ed054a0aec0da81b703f9270e7af86290c56270c051811d1ce604c40b18ad682ef3a940bb4ad78c6e21247a9863105ba0c8c06282ad01ca189c42f888108922b5a4e1cf5f10923d4c16e86370c62270c19080e10649270e7af88491ea6244405a89c3055a3d8c3138881053a0a9c37487010ef618140f781e913723d844dd4f6582c626c27b1c6270c5620da7b0c26f1cf11d063a084c89ebf18ac7af8627106d1e3e3c787709ebf0a7415c86f10e021e6c3294f5d8c5218ac08f811b0c6e18d400a800f0146071412081469eb73a3c50d4f598f261cd63c287348eeb1ddc3ba46958d2a0192391c7850e453d5e14e82a69eab0ed4548484985f6189c3158849106d3d4e313862b110e212631382e310913d4614e82a49e9f2a441eb8a9c9e97189c3158f4a9e9b058417c4f4b8436086400a806d1ce53a4e0af8e929e9318a431580a3026a0472765c08b1d953d1e313827f07c217223c7c7910f1e194a34dc69b0efe19e27a2c9bd0b0e272a331c2831e8a199c3318a1f03ca24a27a2c62b04fe0be4331828302b63b6a7a1c3e100e53c4e78982f89e8307ac4f94f3f84fe3c8631385c88cc70a0c3318f211d1d3cf60cf81c49e77019c74246638cc63c8613f862b05f209fc3138f1380de1722753c3cd0b913a4614e8f208cc7198c0a48e911d4e3c4c7398015001e07147974f139e26265c0a589989d4f198c74881490c5218ac74982f900e23a9c0a584c113d53c160a489d9029605344de8e93133d198e740825b1d2e198c0f28f3b01c2)) (q (ReplayFast.packedGroup 6 0x3dc7708f67029207f44ff81691f962a344d249ff930e3b847aa8f9902923f1c4ff80649f8f07f44c38fc683fb261c07c81fc930f3d9c4c340f781ee3b847b38f551f320a147b681491fb601944ff81691fbb28fc1328a9c93ff0a147b685b702d627fc7404fdb9ece0524314868d0efa1adc7e386c71f953f1e346877d0d6e3b8442485b7029218ac0b58ec113be3afe75f81709dc33d9c06681651f8d03de7b380f703fa261e0b68ee083fb07f40b4898693ff0994526498783fa1a7c42441fd82423d9c7aa8f9910920a147b68149147e2a744f0826502460494032898712d21a3c4bc8f3b0efe27fc10f86650da207f27d0cfa1020e027c4d84fa1856a29324e3cf551f320a142db806f00da18a43138fcf076a3e844e34fd993b2048c4bf4fd786da00f24cdc99f12a2266c79d8f0d83363c327eac0a101953d9e1428f6d1eaa05247cc8fa900ca1a443b786a11f6e3e647b38fcf050a3db47aa81491f520194347877f0da20ad47eb81fb043e3f527ebc28500da06640ea4fd590923f4e033806d05253f4629581da9f9f0a147b685b71f9306d47a289d2874f161c1d34fb9856637c27d9c5b7050a3db44de81491f653ede1428f6d0b6e26f40a48a4d1f67059c7c0899e9f53098c7dc4f6780de18a431383b500323d9a7d0c6910ede1c2c195801906ce3ecc1a74f67850a01b40ea4f559f320d241428f6d0b6e05241ec83d11df2274c52a8e8115be2b4c1dc8a9d02ba059c4ba82b513de26d40928a8c95bb3da41fa48a99e4e1c72424c849115229640b48a6c936f161c1d149818c4e2b721cfc263056a00240058107073e0802454c5b7109226fc1428f6d14760ad40a486370c6622a44ee8a6d02ce268c5468121024604944c089651f6e093479d48a982ba29b2424c06f00da189c2e488a9050a199c7aa8849050a3db43338f5d115216dc0a486370c62189c3158fa11db601947d48691136e2764192876f056a221c38585871ecd3b6e1eb8eda9f5305741428fb703d6283a424c8a910923e864f7815d15bd212614288a90cce3db47ae8f55029221247d485871db60194348876f0e163d9e76d806f0c52189c2da8f6702ba279c71783b513ca0cac1a7836713c53d9e03786290c4e2b1c71783b515760cac7b34edb8c52189c7d08eda9f5327640ae8a4c9f430f640ae8ee29ed738bc5634f559f962a5a0fec2851eda28fc03786290c4e008c0cd800d03fa0cac2c38f54915318c431b816d050a01bc313806d0b92199c1928f6d0b6e18a43158fa1050e22a444488b103f226f407f80fb149a059c7b5899e9f430a147b6806f0c4e01b42e486671eba18c431b816d064a16dc0a48fa90c4e18ac1448889116216e47d08a9c9f530bf414281eb1f513be677c8ac107aa2b227e3ca9702ce26927dac68d00c93ea67db89fe9ebb3f0412e8a3e850b01bc03686270b920a12174ca710a7a2982142c28502ca0ba44cbc99704d209ac5104997946e099c54e42e985d22b7c4cb828502ca0ba42db86290c4e28c454b89cf1eba293415a8fa91f570f5c1ec8ee39dc62b1a7d4cf5d149a06740a4806f0c52189c032868f0d221dfc3b786d10e1608042c38ac71c5e0ed455d832b0a663d9e7da8aa89ebb01b4313862b043a2a560d081e1141d26762c383a4932f0a140ac82e900fe27aa142c2e9050a26c2174c2850b6e189c315816902ce26944cb899d03ca07844d1899b1f16267c15a8f99136a0ba441bc5b5106d0ba61428167133a07944d18f990b6e265c0b489a503c2266c7c5899f056a0ba4133815d133201fc0a48a95136a18a42f485e10c4e18ac100889f0da2156c3bf8e2f0d1e26ac1eb8064952b059c142899d03ca268c7cc85b7132e05a44d281e113363e2c4cf82b50c56228431485e90bc2189c4da855b0b0e38bc4d542e980da189c3158199033a08744cf4285850a2a547ae82e91f913b6e314862707ae0f647d546f3843e0862174c5b71db607840f28267029201bc03686271f8e27747b38fa9033a0ad417486f30dea1dbc3af86c50b7607447e189ee9f8f07940ae8fc7150e0c645364ee180da3b827e6c06d0b913f2603682851dc33f2c7704f5d850a3d747e48fcb82ba05a44f04fc980da0a147ae8ee08ed31e143b485d49dc32a5c77089ea9ebb0bec54a82850b6e3b6c7ae8fc780ce01b40f2829714d93d76133814900ce01b40ae8f810d461d7c36a81e503c227747d4828f033a0ad4786c21f03f53b6e4e7815d136d3a3e1c48404952b0a144eb815d146121063148840850b0a1454a8e8f1d82287a747c285152a05b4037806d0c4e286c76d85c91d1d2a5654a81691f5d2a560b4869f9d822a1a142c28500fe16dc0a48a9503ca3c344e28a59013e3e047b5869f024204943be8a2512d219dc01e8979004627fa786ca9503c207942f082850b6e01bc03686290bd2189c7ae81b5137e26e47c589bd0b92274c7a285871c5e3c342ad887c9ebb05241338629013e3e047b586a10ede1bcc17480fb10d52a560b680cd0b6e05ac142814900da26ec510809f1f022a547b586a112ba0484091876f12fa1bcc79d8f5d142e098c7cec2b505d13e66037806d1e413d767cd823d1e82286a54ac5b713760a1403f814900da189c315812502e22a3435e82b50ebe285c3438219043e007c0204a8d813e27dc0804a2582da03342db816b0c52) (ReplayFast.packedGroup 6 0x189c55685c89d070f3c1988e7f86da0d3a556cac715962ab455f8a96950f0c245434abf80ba3a72556c3eb15760db419883cf0106189c0a98999149a098c03286910ede1c2c1a78a958a5617124ccc6270c563db44cc4965810201dc4b24a8d9d52298a4c4c6370c66189c3158219043a01cc0d08988944b000401e4a0f8c6a18cc1e349f787c23c824f1c2210cc5271e13f82f89333087454a8a30931f09fc2e44989811e09524c3c62b0c4e09e410e80190c520f9c1da45b78c4e18ac5238f6d04f216da4a8c3e10d8f189c334c2790b9116de10e8a2b0342018e0f08a0680bb189c036806f0b6e018c03b808300ba254c4e683b90b923f3a142cf6d1499017603180770106017478d866902ba2b1c334815d00da01bc1428f2115be3db4526815b152e0ad4313862b0b0e060c757469789c6101202ec66902ba018c0418077010219b4563805d14d919b64b983b9159503de4ba83b915a501761428f6d00c601dc334815d149a056c54b82b502b226c404f8f9900ba01b41988adf12e6161c07b8a0f12f205fc783466980c6020403f89dd0cd23b044ef466980c601fc03b8955010627a41dc89e70cd20cbc4f1466980c601fc03b8955010627a41dc89e7050a3db44ec8f9913de161c04089dd00ba278415a89eb02ce266404f80f713aa067c1208ecc81ef008c0cd866d0401018e14285b700de01b4314862701ee018c4e48e2f13023f3a031c0f7050a3db40a4806f00da018c334815902b605744a889c700ca1a3c3bf86a90da21c4c36389810c4e18a43638e2f149a1a5c741809f020e0ad44c34697936a1a5c54e46c7935229145478697813e19ee15a81068cd3018c07b8285029201bc03686290c4e18ac363816902ce25447cc86690cf638bc34b89890d521dfc347806513ee3d3c15a8895151a16e44f749898206041404f82b513491a5e036806f050a03dc4c746699f321b1c0b3816900c603dc14281490c52189c3158abf0d2e212471789f71e9e027c15a8895020e16e435589ef03fa1dbc09283cf0cd225d45698aad1cfd212656089e51df20f4c0928f1a8d2f2afc7cc806d00de0a1407b86c702d225440b380631092052403386290c4e0194346868f0efa1dfc33b86a90da21c4c34b89891c5e3a0c04f8107056a27845488a25074e3afe002803c9d0726944d5839f074d262654782b513112afe7cc806d00de0a1407b86c7131f05a44a88f6d131e2afa363c2851eda1b1c7cc806d00de03dc4a88e8104ca21244ffcec114791b1e7cc8285109203dc4e380631eda052403286c71d823a0474189ff0c4e18a4717814900ca1a3c3bf87130d1a1df433b80631d7e0e9c53f4ebf80de0cac00283551d0f0d7c01e4e8381ee29f24ffc2851eda28f2363c68f0efe1c4c36886a9029218a431386c7020a040c00489ff056a2a3c54e8e2f074e2a424ffc68f0efe1c4c1d08f388d8f052403386290c4e293434b86c7151e26767178987933a2a42363c6290c4e18ac15a898913fe225234bc9ef153a3a1c15a821f020e001c0fd41ff8d2e0192031c0f7050a3db40a4806f00da18a4313806302b6057454b8951149a271c032868f0efe1aa436887131f322aec7178adf12ee2b1a031c0f7050a0524037806d0c52189c4c3816902ce018c4a886c71d0619ec71789811e9e0ad44fb8a8d03fd27de4da83d7135519ee0b3816901ee0a147b6814913ca27dc33d4e839eda29144c0898e92a325441318265151e260454e49519eda28fc52289811f511b1e031898702ce05a407b82851eda0524037806d0c52189c032868f0efe1aa4368867b1c5e26044a886c70202001c04f82011da226d2363c98700c62544346877d0d6e05a40a48629056a1b1c4f049518d221dbc3508fb28cf726a45228a8f013e3e1a031c9511f32018c0ffcedb13dd018e1428f6d01ee263c03180f901f60484424806f00ce048c09281ff07a60f5c78d898b12da2abc4bc8f3b140e087c011819b03f61b4c3b786690cf6003401e89b786560d7c1aa41ff824a018c07c80fb03fa3a1c4ba83cf073a087c1208ad303fe285455686d30ede19a24c7cf3907ae29524a8c98702d20a147b6898f12a2266e7d48fdc92a3261c4c780fb01ee21240a486290c4e019434786910efe1dbc35486d10e261a8455f89891c5e25444f78fcb13ce25de1cf89b692a303ec090816710920a147b68149024604947c0897712a225e44cd4989824227940918125131225ac4bc8f3b1e1a281255fc14900ca1a443b786a11f6d263e09080f710920a14037806d0c4e17344c089e5024a25ac4bc8abe930f03dc2db82851eda05243158a4d138e263c0b58e831d020994032868d0efa1adc4c38ebf13d5261e2db82851eda03dc4e38149149a263c0b58e831d020994032868f0efe1b443148627024203ec4c38aba9d07212414285b702d63b0407b806f00da260453e498f850a03dc4e38f6d149a0524314862702ca2a5c15a826300ca263c347877f0d521b447cc8101000e080455d8adf13ff38bc7de49c78c52189c55d8fb11ed5263e09082851eda03dc5268165152e098c15a81490c52189c032868f0efe1b447cc8abb15be261e4f58e2f02460494563898f12e6161c79d821f03fd07f631486271d0503de2db82851eda05247cc8f5501ee274c4de89c704ca019207bc629130e03dc3158897130e))) (q (q (ReplayFast.packedGroup 6 0x28410e810702060ad47ec40f982a603dc0048331020e0ad42db40f780ba1a7c07b80f900ea01fc040808313c23ff41388ea913d23f461ef807281f31a7c314805d01f213024f0c629152637f44f04fc78c56052c17c89e09f6302348004f118c5237f47548a9294fb18a431383b481f303dc34f83e907da03e45478a7d14c2199c53fc1e5145129f602e80710c5603dc34f83e914fa03e607b869f07da0f7c07c8a9314fe299c3338a8383ca28ba53fc05d00e218ac07b869f07be03e454982f506122a0a07cc0f70d3e0fb454e83e5079a189c315836d01f2099453f8f110cce2a442c388a301fa398a788c69f07da29fc07b8a9d01f209941f283cd0c4e18ac7ee85871e22019407e88a294ff03dc34f83e51f622a447608a7e9f633ec407b869f07da2a7407c86270c563fc27d8c3cd01ee1a7c1f68a9d01f2099407e80651e231a343be871915b903e634f83ed01ee03e47888f6d0cce28fa788c69f07da03e407b8a9d07ca0fa41e685e90bc2156c4ff8f1101fa20dc450c62b11413c467e88f0584be09a450d49ff947625560f28a1681f303dc07c8f6d13fe28fa07cc0f70d3e0fb454e83e507d20f7c1e685e90bc2156c7d88f111fea03e47cd8a3f142e3aa41348fc71e0a19c207cc0f712d203e4754814b12a93fd631a8633007e0f1a788c62b1e213ec607b869f079a01c402e862b01fa03ec55480f91f3628fc17a8309147903e607b869f07da2a741f283cd12c2257413480f89553007c02186830efe1c6c56e40f78d3e01743148aa900fe020c07b8f0b1bfa279678089e491170f7c1f48ab281ef1a7c554807f00ee020c7ff80811ffa3fec15a807500ba18a42f485e10c560d247fa84bd20023e5c7d880f70ab60ee44f48a2f09aa14cc55383931115400613780729feb1a7c1f28ff49fff18a44b78dfd12a93ec61a486290bd21784313862b1f2e156c7d88dfd13ce27bc4eb8587113d3ec65618ad30b0e3ec27fec62913ba37f45334ffb8c523fe46fe89d91f3625527fcc96f1f3629227fbca551f3625d27facaa9010601dc040869f0c4e18ac1ef8ee11586299c4b78f9b14923fce15a8ff18b0e228a4bbc6a90da21c4c4bb4fb1869217a42f086270c563ec4517488d8c520f9402e84bd056a18ac7cb895909a60ff44468aa786e20d9c553495992b228ba554c6290d3e01747568aa89fdf0de41f84fed8c6609bc7aa8073011a3822554c69f00ba18a455483cd0981260613e8980910f0bf44434f978c4e3e5a7f1c34907aa0f4477c8ac313ee09cc13e8fdc9f6707945154aa99552098c0a9869f00ba18a4032868f0efe1aa436887131f663fb44bb8fe29fdb3ecc34f805d0c523fa42604fcb8c4e3f2a7f5c26f1e410ba60f281e905d13fa61f483ed15813ece34f805d0c523ecc2604ac586e20db456284d315853ece554826302a60194347877f0d521b443898fb312ee1a343be87190d3e0f7c7b58ac29fcf01ac7f2c07105253c4678888a092ef054c4bb4fcb84fa17227d9caa904c6054c032868d0efa1c6434f8add00ba18a42608ee187be0fb45694add8c522b72554c69f155218a402e8eac95531a7c02e8a871f663b8413581530d3e017431480650d1a1df438c8aa91eda3f2c7efcf6d0c523f7c776c05d1dd93f7e1ef8a4915bb0db456e4aa99dc209ac0a9869f1f9e03e47ef8aa89fc70bcc5574aa98d3e2aa47f0c05d0c520bcc5144aa980ba18a41798aa89fbf09ac0a98fd19fa23f7651581e514c53f4602e8629140e286c7e88fdb80e213027e8c6270c5608740d08f40940f0194348876f0e16017431485331d0613041ef895983ca299a07cc0650d3e0174313862b04da3e2c7cd8219043a087c0cc80f91e021a343be86811db625aa07cc0650d1e1dfc332868d0efa1a044ac802303c228ac4ae833101f12566347877f0cca1a343be8681140e2564198801f01f303e40204fcf84d6054c03286910ede1c2c02e8629148e285c7e38fcb85e629127e3c05d0c5214cc7418a491f6f0f7c2604ee18d3e2a1c7704fb39e023be2770ca551eda28dc7708ed794aa3db451b81e11dad2ab612e826714352aa60f28a60950f18a402e89eb87da130234fcaad13d62a1c34f866d8cda054c15a8aa88cdb01dc041866c95532b7c1328fb30c4e18a47178abb07b22aa441bc6270c5620da554c0650d221dbc385834f065a2aa27d7cfd11cfd2a1e5268f6d14622a1c7d74fb38c4e18a47178abb06ce2aa2543c26d133127ae5568adf158e2a1c03f808100ee27ac53689731d522a5c7cd8a4d0b0e0ad47b14fb18ab6227e299889e9f3709b47cd4a87955a2b1c7d8869f952e2a1c518869f0ccd2a1e7d7805d0c5609c454382f49f632ab456f83d702a609ac032868f0efe1aa436887131f623db44bb8a4c9f632ab456f83d702a609ac032868f0efe1b445188fb1149a161c15a819d04013ec65188aad15be0f5c0a9826b00ca3ebc346877d0d02189c315826d1f3608644b9821f1db503e607c800c9f0f0194346877d0e323dae1b683f29ecf088c76d4f5b9eb6287a53eca8f05ea0c2453e4f5587b63c6e04a8072953b3a0454e4f0d946e3b860f28a749cc70194731868c9db7007c0224a8d80fe020454689e69da301ac14b4aad955a3b4476d46d39e4e1b4a76dc3e71e412ab676889f7155a3b46139827d14da3b360f28a30955b) (ReplayFast.packedGroup 6 0x3dc2f485e11566156c7778153153a3c16314862711e216d44774eef80122acc7c38ebf932e3c147404ab380e2017431583ed15663aa617c8ab6956701c402e862b05f20f9c0388009111628844efc1e514b1222e0048627155a002a336cfc10017277c032400980ba002c7b6826f00120f34336888b1e422acc54e83d71e361c2a559c0f700ba2aec517cf011091222e33683cd04de0d241ea870b1eaa3e5c77c470b8c522b2c5618fed097919b61e6862907a20f4c1e7899903fa12f44c08fed155d0026005826f00ba002433681531f8e3aa47888ab68cdb002c137805d0c560be43368009001609bc7b680f700ba1c2c7908eef1e362a4a385c88b0e162aec54983dd151d1c2e1f083eb156519b6005826f00ba18ac17c8009001609bc7b680f700ba19b4790899b00ca1a3c3bf8713145e1c2a336c00900163db434f899b00ca19b454983df152d19b6347877f0e26002434f800b1eda03dc75f866d07be0f9477083a715851a7e1f6869e8e1728fc5498a9d1eaa0e9c5484009801609bc02e862900121c2c0a98fc71d523a762608ab68e171c2c005805d04de3a72385c009001601743858fcb1dde2a5c7808a8e9ddf3db407b805d0c523ade2608abb8c52189c3158abb149a2b7c7178f388e1700240058f6d01ee0174314870b13360194347877f0e2628bc51f8a9d152e0e9c25e8fed152128be347877f0e26002c7b6805d0c521304336c0f715be293433683a7158d1c2e7f5800a8013002c137805d0c560be400443a786620e9a004c0090e16054c55b83e9151d1c2e004800b1eda28bc4cd80f70c52189c032868f0efe1c4c3858a3f133b2a3c4ce8a9c8e17002c7b6800901ee18a4315870b134b0ad444b470b949a0fa4522400980160174004815302a23adc4d2400980163db4517899b01ee0194347877f0e26002454b83e515220cc41d0400980163db4517899b00ca1a443b7870b0d1e1dfc354826f01ee3afc15a810700123eba75fcf6d149a1a343be87191fbd3ade7528add802a034a517c00b1eda03dc1f683e707d62adc5178a8f148a2abc131839f80ca1a3c3bf86a90da21c4c1cf4ab782a62a5a517c3e707da002c7b68a2f00ca2a5c550c263149928be005826f0c4e277e54a80f98d221dbc385868f0efe1aa47418e7f01f22a424dbc05d04e218ac17a83091d52277a005c00b12fb017475b400b801625f4549805d0c523edc54b497d80ba18a44be83cd098226da424c629079a017425e80f701ea18dc31a8ef915660ee46fe84d307fa050c5508849156e0df43de49b78c52189c4db8fab15bd26de1e68f9692fb25f40058eed01ee18a42f485e107be0fa41f68ee1111628bc2ad89b692fb28c4005897d1f2e265c07b86290c4e18ac56e83491c5e3afc7778f39856a3ef444a4eef80ba3b5e5658a4d012a0e9275fc15300ca1a3c3bf87130da21aa407b8ed7073e07f256ec0f70c5217a42f0855b15762b7c4dbc53311dd25f6005897d132e26dc55d83dd159526de2f485e10692156c518815300ca1a443b786c500e203dc31486270c562b7c2998893056a293477781d0873f0e7c1d0497d80161a7e1f08aca80c7189c54a400b8016018c1e68eec80c7018c510800b00ba18a426080f707d20fb41f28a8f153a2a4429983310d3e3a0a4b5c7090b6f1dfc389406380c60f341e883d3079e3e5c0fe406380160174314806309810e96136807280c7054c00583e907da265c032868d0efa1c640318add1451018e0a980650d1e1dfc389868d0efa1a041f283e900e203dc313862b00c60db47f48aaf074a0e842c3800512d5018e0a980650d1e1dfc38986d10d520fb41f483e501ee018c557897d0741018e0a980650d1e1dfc354868d0efa19dc07b8fff02a60194348876f0e163b5c7e785331f163a0c031400b8b6e26640058a96933318a431383cf1dc5002e00585b71f2e265c55d86270c5238bc0a980650d1e1dfc38980f7133226dc75f8fd915bd3afe347877f0e2603dc79c49999d7e26627ffc2b5144b289408349998c4e18a4717868f0efe1c4c07b89989feb0234039400b952e0f342db80f70c52189c0a98ff5132e0194347877f0e262aec7178fff00163ce47ecc3a7158d3ce61f786350c660e847ec8f3893330e84563400b8b6e03dc7fa83cd02a6265c0328abb146226641af86910ede1b14195800b06b214ac0e84fff8d1e1dfc36886a902a607f476b839f1ffd266631386291c5e1a3c3bf87131d7e3ffc1e6807101ee26627ffc68f0efe1c4c1e680f7074207f24ccc999158e0e9c5264ebf8d1a1df433b8ebe9feb054c1e680710c4e18ac1f383eb155e28a413380650d1a1a3c3be877f0d021aa43688713074200141cf896b948a3e6c10c896b140b087c022497d82a60e7c52281e11f1628122dbca970b6e3e5c4cb83d102a601947cb86910ede1c2c346877d0cee2b7c1b683d11d7e39fc2998a308b6f16dc54b469f8e121dfc38983a08b6f0db41e881530d3e265c032868d0d1e1a443be877f0ede19dc354870b1fea16dc06a803d000a008473f89950a6625f22dbc0f700ba16da7fac15300ca1a3c3bf86a900e203dc4cc8fa08d3f0f9c0a983d107de18d4319869f00ca098c1338a171fb33e6c1e3469f87ce01c41e886270d1e1a443bf876f0d521c2c07c8a951cfd16de069815300e2189c31580150132)) (q (ReplayFast.packedGroup 6 0xf847cb42858012017431486270c5627141428a3e873f002402e86290c4e18ac4e4828514890ba6004805d0c52189c31589cb148e0a16775811e83fb05544d88e93139d041631380f7952a002e3388e8280130174314862701ee002403a80810106002c082896514ce0ee454682851d02199c1748a1b14c20f744c48a3b0b0e00ec0f481fd11750a1613f8f42820b002c004807f136d002e0048083010201fc08280090016020c03f89e1152d002e02e80f70012020403b808300160e7c354826f1eaa0a1403a86290c4e18ac15a889520020f7c7de805d01ee002404080770106002c1cf80750d5240041ef8ade8d530a1402e80f70012020403b808300160e7c3548969153a28841dc8a910b0e1c2c142800b153a017407b8009010201dc041839f12d20ee454885870c52189c01d81e911760e2c54d470b94422a7431485e90bc2189c2ad8a8f0a6623b2354c897050b0024040808300fe04140048077010601fc7fd8285001201dc03f80831ff6002c7fb805d1dae017407b8009010201dc041800b073e17a42f083dd130d0e7e31485e90bc2189c3158a6715262b4c7fc82b5112a2b2c2c385b51586224c71783e50e16156a0fec38b14e1002e00583e11f2e0024040807f010604167fe8a6c80170024041808100ea017453382730d3e01ca004c009020a002c0fe8e810cce19b40f28f2883fb002c08283cd1e7d002e082800901ee18dc31486310c4e18ac0fe839f0cda1aa400582b5112a16e456f8dfd064a27bc17e8884801704141cf800b0c52189c7a78a9d152e38bc1ec8848873f04141cf827d0c4e3a9a1cfc105079a0174314839f09822a5a1cfc7bd11160e7c0fe800901ee017431b86290c6218ac15a888d1bfa0c9444282fd13c92236766839e8f7b222c1cf81fd020a0f3400580f701ea017431b86350c520f544468a97152212f44f08dfd0772134c1fe814312d22a9c09287bc911b04141ea800b001203dc15a8951111a3f8a4a8c1f70c6e18a4319862b158e0ee4128897304461fc2445c1fd001601745498f0b020a0f347e5800b07aa2b0c4468aca873f04141e68fcb001229640fe805d11160e7c53048419f5a2102445c105001600241ea8a63111a29b20fec1050016002402e81fd0cda1b1c1ec83d7145e1c4e31486271dc51b1e52a8f6d11151aa6082800b0c52189c5698acb07b20f5c4248e2f158519b67738a7483fb04140fe8a87149907f61e686c6820b00240fe81050cda199c4d2466d820a09fc55f410583fa002c00480f70c52189c4aa89511eda3d74032868f0efe1c4c08286a9131a19b44ce498d8d520414005895503fa00244a88f6d1eba0194347877f0e261a343be868101ee26345498a9d074e2a441dc8f6712d1263644b86a88cdb0ad433646a992a23db43548a3c8da30e2c2a2835a8d5325447b6800b149228fc4aa81fd00123d74032868f0efe1aa407b86370c5218c47d68841064a37f406d8fa0820b002c4aa81fd001225447b68f5d00ca1a3c3bf86d10d52189c13e899b020a2a4c1f085cd0a7e07c454d410584fa002c07b82b5020e0414003809d024207ec10f8223044227dc4c6896f14123f2c01b806b00b1266e13e8f6d0c4e29241f085cd0a7e07c452849999e5628da4a8c951133607940fe495192a217842f483490ab603dc78280091e192546005895112ab054c0a589e1156d25464a8899900123f040fe80f700ca1a3c3bf86a90da2079451082b5020e0414003812103f6087c111822112ba3c244f9495183fa26644a88954933307f40058a82931309dc4c442e98cce286c53a86370c5217a42f086330c4e18ac1a485330ab623b444981e105d207dc2c381f914c6204c1dc825085d328ec13b89fa83fb00240058a6714da0f7c776400b80160f441e983cf13322a1c0fe40f98c52189c772400b801203e4005866705d226960f28f5a873f3c04536400b81f2002c07b805d0c520e7c4e38f6d1d6e26924e3c2e9001607944cdcfe114610e7e07c800b01ee0e7c7b6899b134b18a43138a9d151e28fc7178eee93373db407c800b01ee266c1f48aba933718a431589a514890e7e17480f7001603e41cf83e91d990e7e2f485e1130e2b02174c009001629841748eed14d90ba600483e914d903e602e862b138e002c00480f705d203e47b68fcb1eba0fb41f383eb156e2abc547839f148903e600582e9133600243138a2501f22882512c89700160ba44cd86270b9209e44aa499b87d629fa174c0090c4e29841f58981143603e617485c28017002407b85e90bc20d2407c800b0cce3a044c3c55b1e09002e005805d0c523a7407c89871eda266a44bc2b5112d261e00480f9001603dc1a485e10bd2156c02e8629098229b4782888b83ca28da07cc00b0c4e263c0058fcb00ba18a474e836d01f2222c44b82b503ca2882445c0091f820194347877f0d521a343be867703ee03dc7c68a2481f3002444580f9155a096c51040f99116002c313806512aa261c13c8fc301f1222e0048a591476261c13c888a8017002407b86290c4e2acc7b6800b0cce3aa40a98ab7153a28fc1f28eef9522161c4784ea980122acc7b6800b0cce266e4cd8f86912f03dc336c6290c56225a005c07100ba18ac1f68ea900e2017431582f907ce01c400486270cda0f9c5598f6d00e200243138a3f147609740054ab38692) (ReplayFast.packedGroup 6 0x189c314805d0c560b9c08f8897002e0ed41e683db07ca0194346877d0e323dac56542e78012017431489bf13a602041ec80650d1a1df438c82e70982273a173c00913a60f644df808107b63dac4e6428587ce3f2a0fecead03f903e607b86270c520414717839b050a29fc07c428581ee041414286270c5201743158885023e005c1da82e907b60f945654285801201741f38a7d002e39cc1424105801206d4082839f1eda1b74749888d020a0e7c7b686dd0c5218ac02e811f0146005c00a80f7112e3ea4173866b155e262c010869f00ca0f342608ac68d3f1a343be86770d3d19ae082839f1eda1b74314862b00ba047c0518017002a03dc44b8009036a22ec7d482e70cd601941e683d71d1919ae00481b51eda1a343be86770cd6161c522897f00421a7e01e835f03aa01c41aa466b8d1a1df433b89951582008401e81f106be2b8c2a28358873f0b9c07b800900ba18a44428e93073e05540fe82f313510e7e07b82e7073e3ecc07c439f820a265c07b88851d26225c314862b00ba047c00a80990cd60e7c0fb869f0cda0f5c363469f9e96087c314862b00ba047c04c8ea30242225c74980650d1a1a443be876f0d021a8434f81e51e9201044ae823d1e811a7e06889a2873f1a7c7768ade85cf041407b8009036a0b9c7b686dd1d26225c45d888d0dba18a4315805d023e028c7d483491df2224c1cf898b00420194346877d0cee00f41b68ac50e1612f21cfc62900ba13047d480650d1a1df435b8677001206d4314862b00ba047c0518ea302420f7c385839f1552161c44a82fd02e1224e0048893036922ee5318a3b0b0e29d2173c10501ee00244cb82e711da07f445d82e90e1523b607b8105132e0b9c314862b00ba047c04c80151d26225c33584c1020a265c07b82e71d26225c314862b00ba047c00a80990cd623b4792466b8c4e18ac038821d0cd50b9e1a485e10bd2156c77c800913a6272c4dd853312a20b9c4504951801226fc0408a07139d04160828fcb020a017431484c1146223b60f280f714d922ee004805d0c5213040fe489780ba01fc0408ee912c922160048285937e00240f289ba820b03dc02e86290c5601c41f58285023e00540828a6103ca0754514410581ee18ac03886270c520174142811f002a087444580a300120fb40fe83e1020a075c295853f1109222e7e08f5d1475221644b8acf03e2299a1cfc88512fe29240108fd6820b03dc1f089591fba0f3407b8aad00120fb40fe83e1110a01c4082428580120fb40fe83e1110a0fac1e68071137e272c4e689c904ba041207bc009036a017431486270c5603dc1cf89c5153a047c00b82850b0e1a8e54883b507ca2a5a142c39f050a09b451f469f8c5218ac02e811f01323a4c00481b507ae161c4cf80d10d461d7c349806500fe01dc4ec8eb912c10e7e1cf805d0c5213041cf800900ba18a4313869f076a005c73989ce8d3f03dc1cf8009036a017434f888b04da224e7df8a4c911718dc31a86290c56222a36ec0091f910e7e1cf86dd00e203dc7b68893001206d402e89cd13a63d547a246dd873e1b74385c071001206d402e86290c4e18ac1ef8ee107ca2734561811f0b0e005410e8a488dbb0e7c038805d0dba3d5456546dd801207f407b899700e206d402e86290c4e18ac36e8e93023e005404c821d0cd601fc03b8a4d112a161c4f38eb912d91b7600481b513a626ec36e8f44873f03dc004805d0c5218ac385839f03fa23b47b68fa9109222ea476c0090e160e7c0fe80f7132e23b21cfc071001206d402e8fe91e020f941cf8587155d23b604183cd00e2017431486270c5622ec749811f002a026410e866b1c5e3b644d4466b879a00240da88ed00ca1a443b786a10cd6161c06889aa91db0f340328ed31e6522ee04183cd00e200240da86290c4e18ac4e489d31c5e3d147c58f9b043226e44a9821f00ca008c77d8044912f0db404183cd0016262c0108ad68e1703dc38582e9112718a4315805d10910ba631580710c4e18a402e811f002a087404c8e93001206d444983e505d222360aa89b51356161c4cf42e99f52020c1e68009036a0ba444680650d221dbc35089990a6619ae06889b485d3020c1e6807100162b2451582e90cd626aa449ce930c5601c4313862900ba047c00a821d0132020c449489593de3ae44ba4893801207f47d48adf149a28c44d8866b833a19aa446ca550a66285a385c083079a00240da89d304d61c2c7b68f4507ca07f47c3470b8012274c0da89bb0e163d141f289ce8e17002436ecf8b03c226e234fc009139d03de004805d0c6e18d4314862b04e61c2c31382730b921b7407b869e8dbb00241f681fd07d60f34338888504e60174314862b073e27241318e93023e01944d480990db903de1f683e7158e03dc7b6800907da07f41e68671110a09cc02e86290c56223408f801503ae14ac550800a911b03dc7b6800907da07f41e68671110a09cc4de8263020903de1f683e7158e00241f681fd079a09cc02e86290c4e18ac07b811f002a0874446826304ce285a446c671110a09cc08240f780120fb40fe83cd0ce2221413986271376099c07b470b938a3a8c08f80a30e160fb454b488b9d46047c051870b8e1601ca442c00900ba01fc03b808313d225bc75c89cc9093047c3dec0151d491c2e0468091028d1aa638386768ce3)))) (q (q (q (ReplayFast.packedGroup 6 0x380a291c5f90a45165e3138596858f18ac163461d8bee1872219c5fb0865122e314848a8b37189c2cd448d8c521232247c629091d122631484888a4317e429045298bf214a2292c5f90a49149e2fc8526887317ec21c44358bf610d2218c5fb086110de2fd84368b33189c2cc459d8c4e16722cac6270b29187e2fb861e8c4717dc31146218bee1882166c62b05990b2631582c8858b18ac162490f87360e72485c0091d3d24261998e169177002449f4893801224ea446c0091269221e00489309093002448e484180122462415c00912291ee6004890e8e27002448446d98012251a353c5ad0c991a8604e812302011a4e284801a8d231d9436c468f8cba0b546f3468d8b620f02341c1531f010c9e26a831f82ba12fa0dac3270c7e0c7a07bc0f703690e760318ec10d4503de7828f630c4e03ec3ea40658efa1a9a031c06301ee00240328937125a055c751813102423ae474980090c5224944878f311212242c12e8155004e0e7402086830efe1a3c449893b1bfa250a1cec009043e088c7a5892080cb00244968063073a3db4445806501ed11d600a81d480cb3a4c00489251e32243c48a815505fa11d400486291d4604840b886bd0ebe1a4c03283cd0982250a23ac16312850e76004892d001224dc07b86310c6e018c192884101ea06d41ce8aad1d260024314862b124a3c64487891502aa0bf4032868d0d221df43b786b70d4211d448580a31f12047223ac09b01a1018e03180f70c5218ac23a8157109111d603180f708ea2a4407a8f6d147e06d47528587002a2a74739806f1f951bce12986c5811a0a5a23ac0f701ea06d40318f6d01ee002449b892108ea161c4a54475801224540a7826f1eda18a4313862b08ea19c438986f30a5617340eb806f073f005408f406381ee18a4315806302ae047c00a839f0c4e18ac7b7439f81ee018c0ab8eb901ea0e7c0da46a3801224a21cfc0090c6a18cc49b89210b0e1a8c4a540638f4a018c07b4105837637b2031c0f5036a002448e8937122a099c0a7806312960f5c2c389211e963e2c7cd821f1232242403c80290cd5018e00486270c5609cc338893b05d20f3c03286910ede1b1403181d10332067410e892080c709cc03140f782ee1e9407b8f6d020a0e7a38cc19f1bb10416004810512850e7e004839f126d1c4e13786270a7e171237ac06700d61302379c00912420ba449d8935128e098c1e7833106d63bca336c3d715bd11d61f5898081ef03dc0bbc009122103de3d28009126e054c07b888d02ee18a402e8dfd0d3e19b444f84750c5619be17188388cdb223438c44758012189c315891d0cde087c10d81a11e5d11ce23a84731be10a26004893682ef223407b8aad02a618dc31886270c560c940bb806d0cda298c56489e705fa02147a9882b056a16e452386f3051119b60bb806d0c6218dc07b8325111a189c315866d0432221c3158839108203ec02b87128cdb18c431b8325155a189c315866d0dea27647f989ee8deb2104239847502a618ac17e80851ea60e7403286930ebe1bd44b081531f3a2952336c6270c5622ec7c68eae82ef18c431b80f7064a223455681530c5219b45158a631592279c17e8953158e257453189e7010a18dc31a86290c4e25b40a18887024a01c43dc84bd0b72130c0bb495394c6279c17e86310c6e0c943158a47056a2222336c6310c6e03dc192888d0c5219b444f805d12a625644eb84c10c4e18ac0388219047a077c4ea49618b0a160c7dc882a92b32ab431482fd12b2130451b85e90bc20fa42ad8ed492b30bf40a9862912b2257626086270c5601c41ef8219043e08f476f81df1411256631484c10c4e18ac0388219047a077c50a49538c523f6c443c6370c66189c3158eb1043119b6318863701ee0c94446866d0012189c315894b124224542c382b5110d19b65568a1b147619b453a897714da1dfc3618f011e6e2982446c627111a25460378fcc91db37f402e489f8012249244bc69300c9224e1e78f22911b18a44f5805c81ef00244888009125a002449b888d132e03dc02e815d11263e2c7cd80091296245448c890907ae00a444ac0791df9224e38c888d9f3203da442c46909e11e96004892c8e3300241cfc39f12411a7e004894a81ef00244888009125a03dc1368f9b0d3e283c363c09507ba01ca34fc62b01ee189c1368f8b1f36086410f86c702a63be434f86dd00b91c4e315870b8f4a0b8c3d346dd812a3f42363c0f71f3618d431986a38ce20f1a34fc009123a24ec48c890904ce00a403e866b9f2a01121cfc2b50012189c3158ff1129503de17380f71f9200242f485e10c4e18ac48e892d126e252c15a858712863c042ad889f126903de07b8f9685d3002448a808712750b9e004892083fb09cc14b40f787da01764a1800981ee002402e8ec48013002402e86290c4e18ac173811f002e0ed403882e8801303dc02e862b1d7a00240da81fd01ee0ba413b827f11763a044ff85871f650ba6315805d05f203da173c88503fb25f407b40f984e20be207bc00900ba18a4313862b01f2271408f80170d46002407c89c50c5218ac02e811f002a06d407b8a211eda28fc2c38dd9153904161f68fca81ef03dc4ef80f981ee002402e8629020a03e47b6888b050a07f431386291c5e0e6c004805d0c560b9c4e4811f002e0ed41f2871285cf) (ReplayFast.packedGroup 6 0x39bc0ea4003874616f439e871680030ad4111800302020004003868880071abc35686d70d0e3dfc00180409e83016479fc2d31be91a2612c868886770cec2fa41d184c2074279cc0ad01a504de09b8a969e670b640a189d50146047a798c19501d53cbe31582cf0c99389632e8e24849f0e5c12783989e5711847384f298ba20aa2288c4f70a213c9625584ec959f056c5674f238c4e3a0413f85c4954f12645534f2187620f22775c4fb1dd53c6e31e863b07560f1a788c49308ed3c3616c85b100ae0942785cb3319c60d9c67246cd8ea21b340f94f0989f61482780c5fd0cb6187a77ec0b505513bee3b38e4d05493be632d8eef88ca1882776c46b0c413bae2b985209dd32b4c2644ee7832a0ca2772c3fd09e13b8e0ca83229dc31c9c2134edf89620f1a76bc4ad07913b5622d84309da7144c766c74d0dc93b1605a81449c3338647a84ec18ee6399c7a84ebd89ee144a75dc40b08513ae637487288a6b14d42fa4eb7853a395a758c01f007a3e0c76d4eaf830e0c8a756c18902852ef6095812317793aa651e876694eb29d4213422d9cce1d1411682aa8ca3168c2da8650835f06b40d785f49d4f096434a4ea3833e075a74fc1f119dd31de6d784c518ed3a760b082c1022d3a360488e7f82b601ca736c319052138d60488e1d82ba01ca70bcd6106f235d2709c3eb06b5384613682929c17068410a4e0797ce009c60c4e038b4a38726ffcdeb0c09145e27b85169bcf3d6423c4c278126022c5d646898446010434481fa95c7054404f810095bf22a41f94ad79f060102569c7430f0d24d60178934959f09dc0394acb9c5e2b262d485968d370df4211869b00792b1e04d809f172d1a6e34d80ba958b02bc08f4ac380d601a42e44abf851a0b542d8804f04a12aee2d68526956f057c05480d295070f8c54142998b1a0b740fb82c485230a6403482908df7393437d46e189621b82559caa7088a2ab416e872306461cfc0b684c8955f13d42894aad881211142144aa788122a9a554c7430f312a9e222865308521c943ca4aa188d612ac2754a9d8cb6193254dc4a708612a5e0518116952b10c4549c5ef0a412a462078e70951f09dc17b4a8d87da172a543c2ad0c412a0e199835694ff18742f1852294eb1c9c3c34a71881e10da531c4a300ae04440a24a598eda1d642c746ef8dde39347ab4a55841a0b2a51fc449147e10a2528c4fd0b29293616e82c69493128c1d88488948b12945224a478e7e131a522c111091528fe39387790c0d28f639284289477032421b4a378a0213fc00d4a3188a610a405a8147079605b41f784cc945f103c2444a2b85a21932514c18d030201ca512c0c5086528861068596942f03940a0497b92f6180a50ac20d0589283e14e82ba9413068410b4a0792f6181a4ffc7370eea181a4fdc4f70b1d27de13b82c11e9927ce1eb871093df022c03949eb801e07124f4c4a3091d25d60b889750081279e01b81c893cb279c0a889e493cf316c0aa8153184d27960a98c4493c30fa40ab89cd0906063425c49df82ba024c7e849d98bf207224ebc5030b29275625581468d5300941b3834f0d5200f24e9c27307c2171a4e7c5b1079127362418ddc89df11a4274c4ef0c7a13a24e5c15501a1272603e802b008925962d38964938f045c08d80b109111dfe1c7877e938b025414946938a161a4a4dec471097126ee1ef84be8a97005c05280a706ba151e2a3854b0be926e6257864c866f0cdc19a85f4863b09c418489b0827704ec4dc8317863a0c5c32649b980ae0a624dbc3dd06ad26d620584769363025414b49ab82ca01ca4d4c3130c99266600f8379133126960928042933f16a42cd499d89fa14824cdc273052526664a9803c932b12b4326498d856a098c03286cf131a001c100498d856a054c080498b861226261388296930f0bb4039498184e205a436e496d82d225b24bfc5cb0b92140c2cd497d8142034a4bbc04312eb3c3c35c497387da24da4b7c3e906b925b613f8e1092d30fa41ad496589fa166a4b0c69d0d0925761f4835492b3019408149538cf23c3c02142b7853a0ada4a5c52b0af5251e7a88e59056d250e1ee8354927f13140b942498a7a0d72123c249048e193249dc30d0c9924de13f85ca926b108c05d49319c6e0712496c52b06b924a60d281ca924b02041c1878892430cb41a7424f87ba0d72125c24f0c92092a3c8c5a90c991e3670d85168f1716ac128478987a60fca3c2c27f05ed1e0e3c38743098d1dfe30d857c8b7709a42dd400b87aa002a3bec0831fdd1dde2fb8e128edf18ac71a476b812237fa3b2c3d11cfd1d8e01b81c48ec317dc703475f8eee1daa3a5c7770e951d163c287828d3b1dbc34e47118efa3ed2330c77d0cc11c063be87108dff1c0437f46f18e021bc2374c7010dd11b6e38086da8d9b1c0436646b58e021ad23a1c7450e851ce63a287388e5f1d1439747278e8a1c9a359c7450d651d663b287588e9b1d943a646658f2219923a9c7910ea51bde37b87628e3f1bdc38f473d8e7a1d82398c75f0e611af63af86bc801b1dfc00647038efe1c0a317c78d0c5d1e1e3c5862e8f071e0c317476d8f1218ba3b3c7870c5d17563b685d48ccb1d9c2ea400d8cca0032330c6610019247604f8eba8d43052c35046d187ba1b4248cc5fd1cd918962fb8624922b17dc70549118126)) (q (ReplayFast.packedGroup 6 0x12c47355081a102180a854c187028d410628090408f8b125424c87c49e7f18ac79f50a78f3216d432750a5881629d2851c5d70bb61542850c4990f5d399616e8e64a13f1134469509d9d9a0aaa84dc2d30946044424585ef0be61dbc29350998be21dba212c6070ee61d247338517084a0aaa84bc04d030a050a84ac16d0605407625282d320390cee19c833a9f973f2c317458b89f216d42c55093812a0a3a848c6e90551423e2af86049fdf3fbc216473f8e7e2ab2846c15702b60b22845c2c502c20462844c2af01d1421e27b85a11c37386c2895085867202c400d5083895a0f6c2188411081e0ed2515c62b145542063b987351ba541fe1ed8404a0fb17f42ad507b80d60ed283ccf57106541de82a86069cd339a43044aa99552131a83ac3b507b60f2a839c06f05ed28ee2568a3a953b0b5454e4f9d9f3a14a2829c06d00de414a523c735148d41c607a8a0e9463114c5188608a0df02d4153506d87fe01ca835c5f70cb219324fdc5a113f541a60be8072a0cf02d407a8144946312c43b987790e461d0c5184e599cb20ada78acf151ead41961f3827920a7087400c83b493ff114c4ff9052a06b40d43ca48bf88aa22fa831c15f015204627fec7731cce1c8c7fe50618366149a82fc093080941762b884fb20b1416e0b7812e9e1315c478450598bfa1542462c5b5118923e62da88f8a0af16d446f50558ab21dca829c40b1e2141460448e62820b13dc2b58104947f102451f504f8556393439b504d80260722825c5d70c9941260ab8324a08f25f40784a9d8bee2a72822ca0f1cb23d42821c78f0c0d41060d08526a07f156c2a9857506a940f639387790c0540ee1fe846709cd28fe05c8a3ea07315d42a950378386149a81ac7750c0940ce3eb80b911c540c60ab8072a05f0b8c748502d84da0a5a815c7d50b421f4a72ac5b51ca931de2d08c769ffb10a47f7c5d3054d31de27b8a589807110c7f784c518ee108c6014fef9b56108c610400387ae000a799c4ab1e65000612e80009e8318ac7a0468980f61a222a5c3eb0a95002e041800a9f9b0fbc7fe4fc38b563fba014c0291f993ea61b98fa89b7f3f0c6df4f2189463c82550c189154101f603e80429d1b09c47465029892611ea531c2d314c5266603e89989eff098c7bf43a787aa0e9a79bc2651e6d3e1600f8f849dab129c76a501f894a407a7fbc3cf1fed12f60b184bca04f058c2704fd9804e3f62588c4b11621409613984de8a2f168428b4ef9855a3be2811c1690f092ab624c8aac9db701dc76d47618cb21d82810c6290c56047400b8627023601bc1da816100c529462d38a508907058c24142bd84ee0af24e6c1631399407e088848ca03b044424585f31c59406e1f6827900e540661608324a02f06fc118501588b6139a809c18f1e494046323863b08621794310500f8ac606e42d28aaea01b09bc0ed500b8e921b2a804c015001e0722803c19f03b1401627e85a70a4525f64be80f28b8f0f9c13c85910b8d07460ce81d0a00700dc0654441889210242204fff894e10ca7fec36d1b49120e05884829ff7103c2454a9782c62a5a7fcc507003539de73b864e9fef0cbc1d04fbf85f20bdc1678e2c8e2f14f438b4e43834e390a642cc8503ca3efa7f9c53f03b512f61f2848509793fc62d48509075e16522e2c16505ed170e2e180710b893fbe106824c9fdb12c40a34de19bc218227f5c361170d3f8624a840b084d37863b9849508163f82569c64f1bc2181a266cad309993fa626989bc89c3121408c44dd89ba138215ec2bd04753f8e0e2852689c313843264ea783f61b5c753497580f225d27f0c723084d33f60f28cfc9b4b36941bc837f1b7536966cf83851b492a7e1bf8a9e9fbf134c0754fcf89ba3f3a7ecc12b1fb13f7611e80589fb706740064fd980f2010a7ebc5211fa317bc21b4fcf89c20efc3264fa986d63ea27e6c227008926a618d89a89f971ba41554fc99f922d741be8d5c9f930dc41b18b5a9f8f181473482a686df0dbc1bd8b72862b1974326831509d536fe6df8da1070e36926dfc37d06fe36fa7e1c36706e60dc46d84fc18b4a06fc1558ecd0a313efe0f08c989f7b0da41b18b749f732e0c1b18b7a9f6f24cc1b1892e86270c4c4d84fb583be2d3a7d9c9e909813ebe01582230cd5278e4f182e69d77125475d4fad8b5a15fa7d5c1e119513ea61b28b749f4313dc2d085129eb313ec2914b3f9eb22cfa7cec57f0afa3e6e27d85269a2316dc36145599cce0aaa2aac5590bc61552626c3671abd2f1e68882231a452eee5dd8c4d02522f1a5ddc12b02462eea7ccc4ad086d3e5e1d88594962316c402b83ca95f30b8c3294af79cce0a92574c1bb1ea12b9e5738af915ca049457b4ae795ce2ba40948b1095cf04ac0918ae692c3258405d4f9586c22d6a7c6cf8716b91cfe391873f093213227aac2d31ea93e2e012803d068e1c0c33c4f89892619d27c3c36d06f235727c0c5af0c993dae2048426985310ec61446a9865a1aa2642cc8503d6335a7b3c1df03c22d4a7b1cecd05493d7638183449eb70bfc37f879a9eb3077c5ab46e185b21b827aac4a50222050257ecc1515fa07a46034f5383ca07846494f4f89f6155a7a6c1e51a453d262f785f303613d1616882c68e7b1c1438a471787d60d5a357c5451d45173603580690b99120e241811e800f) (ReplayFast.packedGroup 6 0x122e74a848a88e7124c3c087330e8a1e4c3298f7d08e60b7407a829b058d105624982c505ba19d21c8cf7d2176194a0e5c299039608c686685a30b4220720e5c1cb01ea0e4443584931be5072e14c8879053210541c882d30962072c16e82c7059217cc14d81f70b8e19443f581bf0461194624c88ca83970e4425b84b1053219440e58f8911e119461c886510be6171c7c49115100519461698a8f02fa050406286750b1712643e041cb85a612c488881bf0b1617cc14d829f039632d415f8c910eb2124c81487450b0e19423acc6530cea1e5424c90b1119d162e0df82d309622a3c0be8141016a162a2e3c0c508ca10ca2c5c2ab0dd218bc3489106891713dc2c6439182220b4c88785f3100e0b4c088910f0be6103c2529097058e0b7471681f7080e0e4414c848d0736122c1d485c7159e05040a180b5007e21fc46c87590f2e11142c54759894a044424680b511b224241cd87590eb6126463b475b93f61d6c36d90171ca91d6605a84a502221234221875891b32a9c87e47978b161264754458b8b1623623acc39b13f61d643ab849914791d661cd88e113f61d643cb8652900f434c547439185320e4440390cd14b3168c40e480787220b4c088910f0be60b1c16e90dd053229644039115893219d252cc39121ba0a6452c91138932236a52cd10f05a604442f98a8f02220b4c88785f31c5a07dc25290d3091a0e6c43f8a590ba206dc1184fe38be644321c8c299072210562d090cc87230b4c088910f0be62a3c08882d3221e17cc7168e4303ee11b42f284150bde12942fb862b00de05f486986690286123481f83b9073621fc7f189fb07221d5c2ae874b03763af2888c0c300a60512886c4a502220b4c547817d21a64432887c11105a627a452283a921a612fa886c48d22130ef40a1510789324432466c4990926233287bc34110c143ce7b18ebc9be737cc7be50e381ae036c0a050a786ba0e4a836c3f720d9426e0df8efaa13306fc40a47f983721fe27f1c33706b9378e6f18606861b1ccc23c4299861a441c14c8fe3022242627f1c2990b5a235c879852091bf16b429048c181c2188214cc30d0aee0b4c2d682990222426c46088df0962014c87d891102852a3e7168a8f058d0a6618685ad221215c443990f705a6235c85380f5053217c414f8fe2a14f235c2d682d31182237e498852685330a6431690fd21c6168c87f88230e72429a14cc8df09321e1c39c8299093243fc40a429989321e043a987870e720a6487f88ee91bf443440587810ea60a6446f510d8926233a884c87321ee0c34837861711c218542bb9108a217005400c8418a2130a4441288b1118e0a1c2288d26942f039c50b51078cb641ba84cc5ad05a64262882c19f0aad440e03584bea2031d143c9864e8cab0bdc72846518f26195227cc4fb0a490a6632885b509f20a6271dce3b0c0d43fe2058478a1e7140427f90f2a1fb23842d1880aa1f712c42d690c291af12c42d6801300a641d2460c5f10a0238ca45cc28705fd0c36169830d0222426c86984b10b5a12fc1ef83a9078122d645a8445089a22e245fd0ef0589083e0d8820f00e522d645a88bf118122d646b844f116941061aa85549183111c460430da1ee0c342d69041217217fc25885ad20ea43ec02990e521e522e622588b8a1f70b4c2f785f30832149c086876e861b16b418690418032004c27f8fe2861b41bc32f90f708de12c42d682d320ea014c026904107820c3420250418b5a12c483a805320de0b4c1da830da1e643bc038806f002a410406982c51c5a0c3409a80eea1ef1a4487b50f982b6050287bd06f0cbe41bc2d684af05a603140c384371fda05042f785f30a4e2adc0748f93061a0b1287ad0ef058d43ce16990ef0036043471950f19b2e131463a50ef853e0a8400d50ed830a03aa83ad075079143ae1e490e9811e1012873c0bb1d3205ca872c5f90c560a7c28085f48d2312bc3484a47948e374a871c8f10b462052870c5710c45437e2d187eaa1bb12bc0628463087142a606290a89d8b101c2e98ec4a1b703d41634f5b9eb6195a86cc1b70549426629090990a51435e2ab855321ab0fac1aa50d380da05a472850b98b5a3baa837c5f90b5a3cfa814c4930f021ccc3b6875920523c4407a85cf0b1e19d40fb90b89d8b41bc21b469188ca4312118c7670eda393434882a9046200fc762501d88da2452245c5fd0962044480e83ad0752122c72186690bde40fa868c6f906051ad60b786b5025d1cfe222873ea13716b484d50cf844e0aaa866c8ff0b4a20926f6c6051bda1dcc2e88af6a19736ac6dc8367170d432605a8443218f415430450c5818a10e235ac6b50c5d23a67668aae8fa3393479447cb8f9623a424b87d08f97124c24d87caa187014c1e54e339c5a38cc16350c190de42fe2498866a17b33a40f28b5ea17703d485cc2dd059142de2f882c4a163393485882a8a16b37ac30145698ad237b2859c6070366415284ed09d0a2d42c605a84369da73b4c15550af8942103c01b8436949b194c07a8a4c9bf30a1c6fc458b8b6a162c74ace950cad395640287fd1caa2022820d041042d232e42c849310b51f06401849310091efe3df8493092e1f023dfc8cb09361efa288c5a11bfe144284ac283212942b62d287449dc31444770874ea157192c25581191c591f1624e87c49cd7))) (q (q (ReplayFast.packedGroup 6 0xb4c869818109d10c360e5865905a612ac315906b154206242b08a591fc610aa14ac40b092a0c32098c1cb052a04c422f862b039612ac2fd82d30cba19340c784f109d60efc2b084310286103c19f4517837e37b21dec1f70b1d0e46088848e867f12ac31d89ff0a2d04c614a83bd0262072c25582af067e0e4455b80c501d90e4616986e2867f06240e54131852a072c255839103960a5432c84ab077a17ec19f85170222042426083f909e204c421c458f8736163a392c06900ce0bda19fc1cb09560b4c3158a8f21a6060419f46898afe154228bc4ab087204c4275442580561a221dec29508be072a1a1c3e700e50a561de8295053608c41a188690a2e125442f4295884a0a5439285a1140e1254435472586860ef2212c295077a0a6c40585a1037e15ac879441584e20bda1dec3bd04620a544308725082a10944784725902a109624a8a06882b06fc2128a06877b0a541698111082a0b1a19fc72502850a5619f829507791c96255864d077e3c922c6c429016a16340a0442b85a60444884848e841f17cc10743bd904e0a6c4318343077a13dc48243bd90da103424a8df0868717cc0e584ab041d0a5614a81cb05a612ac315906b0b3e23bc470872511e21254205842a852b072c2f387e903960b4c255862b20d6167c14d8861077a0a544778757092a06fc14d8efa852b0a5440a81bf068621423abc495214a0d043ee472583960ef616984ab0c5641ac2f98111091e0ef4756458d81ea11e2215ca75068221521a1c34106850cfe19f842a8ac30b4c08490d2861b0c343c0442b920a209c16988e3085623cc24a875a8857238c0e584ab05a604441638e2d03ee09dc2b084b50302291480f81410286101c1cd83b9016a27ec3ab872508560d0427788c8867f072c19f818f0b72221219fc33f0b1a125443048ef895606244384295852a16d446688ee852b1964255903b10e2057426083e907da0f941e683fd08ce0d7c26182951b8a372c6e0808906620fc41d085b70e350a5632c84ab08ce40ec438815d031a130403883ed052a3532466c5fd11992216442810914b319642558aa108d627fe26088cf87f213c2442c1cb031e196416984ab0c5641ac0a183bf08d613c219fc231110a0cfa466c65908ce232e2ba861c910b0b4c3ad4807881a379c327433f839612ac118858d031e16e440385fd10e223c446788ef117a102419f48718cb2119c772480783961fa632c846b150d16e61698111058e0bac17685608b1b072c31582d3095641ac886886a8ac30b4c0e581111c9601cc1d484b3203d0cfe1a085611dc10a661fe8884845f10041fc8072839708bc4038299045e21dc14c833f053617cc0e5822f221e1fa425785b910ce181c20687730ee21cd43b48ddf0b1a374a3f4c22f05320cfc2f9910f03961134433829b10ba102430389ff0ee61dc43b48ddf0b1b1614327433f8fd208bc14c858d067e42fa3f4c2990b1a0cfc0e5822f089a0b4c433840d11991636117829922260a641178a59045e0a642c682d30eb6219a2c6c29905a6044416382dd046219d2117c22f0b1a21c22dcc4431449145e31786e9054a06fc3f4422f8a2e08bc2f98aa6845f163411785b908a6217a107c111041d16e6117858d11961fa42dc88688b1b163463b48cb9196145a63bc5170be608bc553c0c5149b12bc21b4a3d8bde104486b45178a2e21ca475c5051ff11d6e20687870cea1ce416e90db08f11d2e2d081bf0ece39343a5875a8a2f072c226851691b302d421c45b9892616e228bc51703960a642498231140d233630388118ee61dc439a8ddf149a11e23a9c0871cc51b6e85a85128b73169450345178396145c434858d8b42041228bc1cb05a60444163844d082b0b7482143439ec6145a0e5c1cb11050cfe207910e845f072c14c8901039623ec0e58829102208bc14d84990396209c84d422f9022072c46688810396209c1698121056208bc0fb841510d908be0df84990eda1d3428b8343067e0d043c087530e6618bc37486db09ee31dc2c69017045e16e403d80430d021a2c03287010e3e0e841f990ff09961a8415548cd85a6044416382dd0932209c33a48cb8be6443a413c5a50b42209a408c1cb11c5201e14c88f48f2f02241f947598eb218223cac19d0edf09647534425884a107c210909c8eb7145c21182aa841f083c24747599bd63af2328c72b0ee1171e18686de891710346f386528397072c439447380a63fb21c8c5f30b8d083e252811105a60eb488890ee8397072c32d85f705320b4c107848b08e623ac249876f072111ce14c81cb041e122c3ac85f70cb61dbc16988cd0ca20b4c81487450f26193c2c284728ca3196c40885a30ca1122e1078299221e103c889875a841f072c3ac81cb041e441c32d85f709161dbe2cf8f3e8917196c169865087231d143c9865305ba1e04399865b1efa0e4407a8e5104da0ab4190420f8396443c2f785f3081e1e5424c885f02220b4c7168e4303ee0b1c17682dd1c661dbc2fb865b094a3cbc2cf8e49041e0ea480f83ed07d2122c83e90568f2b443c2f981cb05a6044416382dd0bee196c2528f2f0b3e19d23acc4af0eb1194633a82dd0ca11d6e14c81cb0cb60b4c08884a5221e101c2f285f3081e0b1c16e82ad030e18840a08443016a194c3c987230852236a3accef90bca171a328c2ad1d5d) (ReplayFast.packedGroup 6 0x2aaa894c0831c953dde0178f76957310ec55c42bb853a07e415d51278b56449628185969cd306ec2b44e57893a395a4a3c29d128d0ce619c848107692a5e05a8f57088639a2244c9e9152e1222891c2090595407e0dd8dec9bd70fb46f54cdf8762407a645c3ed07ca275a5ebc16317ad2cfe6458b3f165d322e64581e503c23282645cc8b03d6337a0e6c6370c6609340e64c65810601fc63251218032004416988bea23f067c4f345178b4a145a873c09b029a439a39ec32f07461cf41a3511d87da263a294c5ad0a512ede0958123176d446e13c821ca2330f741ad5117895a10e2887c4e7012613aa625c49d0e892f1632c845d0c392ee65dc812902462f125dccbb90256312a5facbf517512fbe5f78b9c97e304945f84bf997e604945fe4bf597fe04945fa4bef97de04945fc510da21e443288ac1bb222706dc3f2510f8aca15ac47e510d9202158c48151098ada2402883c023007943fe0d289e6a1e30b5c0a150db835e08524e3c1610582271a869c14d1da5433e238811892fb03c40b3897ca19b14e42fa50c5a04205da4d5c9ab01e142fe19883d5069d42ee00f803ca16b1974253845f09d603ac21990b182ce3ce284ec4a7213942967ab87f6a13b117c278509b9d6a1ae284bc65909e124fe043893ea11343c46cc506989f615c42915065834e09d40ea504587c60ccc1ae504384e63b4426b4f538b4e3d4a81ec3b113d140ee13e81daa06f0f3c1f950358c763c22814c409089240f421441bd837a3d4280bc4970e89404e32c84670c393fee87a80a900353fe6299852f1ad93f8e10882050395055e0ab81169f8b16c41484fc39cde07626e0c021013a048c03f81031b8200f27c4c35d003207627bec0a9204d1a6e010869a9eef0cb41b1842306893d8e2c886689ea713f42cb4f4189423fea796ceb915593c962818a209cb7396c7ab4f218b2e07dc5074efb85a60b1a77cc39b0b2928962578a249dcb03ec7be42b9853a0ae276fc4631ce13b4e03f81711e5a00f2762c3671b593af62318a909d5b399c14e86650e8a12447624ea7966614cc5ae4e9b8e463daa50ac2d114293a662d78fd10a4d3a5e510820d216d28862d58a209d2b153445e4e59895240ea32ac0570ca921c62548870872312941c847c58cba404a3dfc7c50f7d39562d890369ca316448324e4f85a23f0a014c07b005134ae2d48f20958316bc6954a458c5629121e2c6290c4e2b047408e2f00c504ee047813a87870f1432383c29c970de47e2422d9c9608ae115822d21a1392e3a287670df2393486783029c930a3414580729c6702e47ab4df59c9e3d5a6f9c45f1ffd37ae1398e34899305bc24d84c88f1f1e3c301484d9b7e2ddc4268b8e9bcf2a0c4db83c08ce70a7417186729b9717942f380b29b8b13fc290400180f600026e0ceb50cf1275616b818f13a90bd60b482f49a9f103c209811e9a5714040e085229a1b043c05e81449a1333840f08b5899bb006c08690f4951f056c5474c919d3202ea331c89f0cc61c4a420c29d1081291e2498a46991f104421b4c7784420ada5edc63f028d0e7e1cf821497af05a41634bcd979a34345ed822519392f365e68221044e2f5a5e6cbcd0446323a637c2e30fb1210617182b8839b227c03181cd10812d563268f7702852cf605a90c6954309b41398596950f0a1c0fa46639d2e198c11182e680fb00ac03e4a7582c2047a52cc1f9208927ae00a89ea93c709dc10e41cd8c4e07344f14a4580320054314811f1d3601bc4ffca7d00c527ee22f8438831b13f40c646738ce60a92468cb611a4e0794675430185c60c02426c36516fd20b6206840911a11f763ee884c90370b8c41647e98fd22c847a98c80901b06dc7a8480186d60e145ae47fd8ffe114c3fe44519002206c228880c910b059c07847e9910a1fa20c6c18d0b2d261e6988b7103ca33da478c8f119ba07c459e48f183ce07a45aa48ef9726353c0f28d08917b09f40eb488583d6077c5994869855e35fa431cb651a560794677485f828e05140be811e90ab05f40b5485180ae3b7a427c18909d1209e6ab8d2705fa31ba3f4ccd31ea62d223eec2e310751d6e252810b091d1d5e255906a8e97029405385f48dc711b430e4185830a41a2277c4ef19a607a45a446558962273a2dccf5105c639622c7c29d106115a67608604831b06342d585691e12189c2fc85ab05b2197c6fa456989fa16ac2cd83e70b9609cc786418d89fa16ac2cd830d0319158605e8140831b015c78683b104e60a5c033818d1e6513be0f381f116650c3618684fd0b5608342cd859705b2015c25890371e1a0ebc129827303820a5c048801b021a050a25dd0350c9d0c3610684fd0b56166c1869037075e43ba215c2eb130d0cfe2d5862709563892186c2d9058a41bc1888f0c830304c42218181039612ac32e818f09d6158427883f908020b4c26081110b72050c2ef8053077e3d02107c1bf1da5060609881810396110c25590c483031fac1078131046221fc22181cb0312060419f842b08aa0c3445e442b89ee06fc2b4884e8303072c25582d30c5604440a18181077e0ee41c8901f0bba12ea19fc1cb0c02110c1fe8181039612ac0c482990c760ff4277856105a6130403883e50caa383c55b813521110c3624a874a841f0c344414181839612ac16981110302083c54741818396)) (q (ReplayFast.packedGroup 6 0x2b405584170132005c00a894f129a17d42818e45173e067415a86d50402161c5d5918b112e1ab408384711c2a2ec28c5c017019e3ece1e983d9175a2ea483689428dab105c04c86d51e061ab47c7810707b20f5c2388ba91c5e2eaa722c21d1e8a085a2a7c5490a9e17d220bc257002a075412b80cf173a09a45da918b00e62b0c5ce8261173e099c5d28e450582462c1348bb5019e2ec47d98417098139165ce825b1742033c12b918b04ce2e940398261173e0054722828d05dd462e5ce826923132ed48c3c3ed176146161f48bb0a3070e2c4a146c787a60f645d686c7175146061e9826b1ded45d633b8711174645b65d28155172a053c7edc0db173105c633b87070cf20d7c18e838b174a2ea45d38267065a45d45cf819d1fb602640b88273176a0f64299834e82e345d45cf831d174a19f435e86770d9e033c4d889c509be0bec10f8b9903f63dfc0a782b1172e45b40b8517584da45d27a1c2731e8545fe19683d906c614ac1a7870f0cfe00948bd8ef5173145f6040803ca2f701fc01e4ef59746036c741c43b1729392e1b08ef48d2f14ac34b900d17391a5e2958533176a0fb426b40cf819e2eb42dd8bb102ce058c5ca8b9715ca2474711867d0d051a3e77b8f270d07392c5d345bb81062b92002c03d000a0d3a067c0cf15c906ae3478404819f033c34b81ab0d063a0a0d5c1ab173a0524037806d0d4a388c36481e103ca2e6c5d08ba3138a137c1198b99173e01fc0ce81d10b7614ac26b8bb4a2eb08cc4e240cf819e2e927dfc1af043937a60408ae492db15140eb4697972a059c5d841ab95ca019c03681d5033e2e6c0f58ba1052e2b945d181eb17420c6418481ab17310c6e1c4890886270e3c34b41ab92da2ecc572807f174a0524037806700da253c4a68e7903aa41940ed8ba3173606ac0d48b9f0a8a150c29f81eb0bea2ea45da8ba107b245a4793910706be0db45d689b106260c6c1498de9080925b6572806d12d93a0e5cb8163176125b60f7915c8e1308cc14940cf82d22ec2006c19f17362e544b6827b176205a40cc852b019e1c245d5800d175a02540f58ba08e13069c0d4827b02d21bd42428fbe86732b2419c40cf97362e545d8819900e60f7c1f28bad17562b94006c33100463a0c0058709019e00324b6c1a7173e067c5cd8265176a25b48b9c265176a09645d0917522e505960b280d2a2f341945cf5177887603445d7814d01ce2e62563c3e517611bde0aa91688cf70f3c19783a283ff14ac0ff8bad04de2e8412b87110d6e01c40368bb1097e130c26c8b9905fa05e20ffc275173e09bc5d0827d176a095c038806d01120f4c0ff8f8f0dee3ad42de858717562ec42608471090a2e5c563867aa2eb2b9429f81ef176545ce04a8bad22e62b940f08b9d00d245dc5d4917503ad45de0488b9915ca053404a8bad00ea0db48838bb10cee3c9c388916904ca2e944b98bb4a2eb0064035835ca2e70f3c1e89171975641145d44fb382d216447d9516f84660a428b6c121022d45ae0a7825d0e2145a61318ef6a2ab0f441e783d317522eac5d88bb5208a37ac8aa8ba0a2cf0f8426984bea2cb26f47fb516381ba2eba8b0c1a7033e0b442d88252a2bf0c245d1496d92da2ec2731c31917451d768ac8b9d033e1d747788e630a560762731c36d1d06398c5d591511761457673c8b9aa2b70f9419c515983ca2b928abc4851c5d455629e8bb30a9a079c5ce515385a63fb28a8c3e5029202241e8914f069e3bc438e83f5098612f45cb8153029605445d28b99172a09ec03981910b89453e1968ba69cc7097c04483d11cc5453606f8ae506e22eba377c6ef057114d629d853480970b640258146917322e437d90d89d633ac45bb836d1b513ac61b08367170931be422884785c620ca41ac84705c620d23edcc6f0fb52c0e1688b029d2b12c41e04e5787d63a542a6801906b937de04d8ed8981f04e447b4ab980ee3ac247bc0330195237681b85870e3616dc1d148d38bf217dc46e88d3089206ec47b48dd8bf217dc2fd8445089a23724d7c43b135d2ad64d38ab91569301e2fb82af15112eee5dd8caf19de07845b24bbb977607a40f18b20977732040f78b32967f11ac30e4b0385960584162486389de218a57ec2e310612bee57e8afb160607946074afb980e079c57d4b31967e2cc45dd8df7167e2cc45dd8b1e96632cfc0f681ef03c62cc26fbc1e716353696206843c98ff0db41b08b7a989302e472b4c0783d207c46034bfb8b6237da5fac1d50aa52f1e2f385f10aa12f062ae83731b492efe5fd8bc1025231225ddc1e903e207bc63f4b4182522efa577cbc717c12bb65dd8bf495d72bb45a08aeb04422bba5a0c223044a2c7a58ec12502e52bb65768b1d044e2d028a5c4610871452654189b7078d451e00c801705453f462568fd115754516168823704e238b40b08072a28718b480fc56b203d4506795841120e944fe0c380c50dc1045600d811521e94066168901904a10ea62d8828b1c9208bc1d48e0ea27b14040e08abaa26717e48994af7928a2bdc566513b87ce24da7c1cf831db52bde1b68abc8ba32bdc2e885149c1b12147065139810602045325137a002154a46ec1bb11b944d61f283ed0b29205e0dd81b7102d44ce12081c6a2631744152512f8bf217dc2bf48d38bf217ec0dd88d2a25b063c275512b8716) (q (ReplayFast.packedGroup 6 0x1ca1e6cf3503a100161e88ae506da16ec34b826903c22e6c5d1831906122e645d2814f0e122e7c8ba91691de20012005cba900e20f3414b86970c8e2e7436e8bad23122b941348ba3061245b400586c88c8f3f9432586470d2b41947b08252879b01c414983cd00e22b9402f80cf043e237432482970472090c5cf8b9b033607845ce8ba309be0c245cc8147174a01fc0a782630d2a3a9436b91611efe1b0a46ec071052e22f64a7894d13522e8a36ec071019e1b745d84697912e2e74295869703fa2ed42998ba9117a2a0c46e8bad07ba0a440eb89ce91bb1a5c81687bd17661a5c0fe8bb5112e2e742998ba90a5622f45418bab15ca2e7c5d3873d8b0e0f5c01283790e7a14342bd48bd8f7a2ecc34b81fd176a0e2c5d39185019e0e945cf852b208a2eb41e985bb15ca2eac19788dc8d2f225c5ce852b0f7a2ecc572869713360a4c5da807104ae09c41368533173e2ea45d38025117a15ec1ab8a8306562eac4908bad03ae16b41e4492187ae2b942dd88dd86f2237245ec7bd17662b941af838b175a16ec1e9917502f345ec0bc4697819e0a2c34b8ba917620fa403946978d2e2ec244bc52b20191ef657281e903de2e747b08b9a8e1b2e845cd870984da1c2236ac25f1ded1b265638baa8d87045c5cb46ad87a20d84490406187d201841ae46a58b7609ec13e8ba5176a05548c0406180c22ebc1c185bb00320cac1998bab079e077445e8b9f11ba2ed2030c969071a2ecc80680608a8713f42934313973e053c8b4417186262b940b88ba11766225c0348ff2862705c45d083e1019e2b940f28b9d04fa01ca0ffc09307c20c4a0b8cbb307c2253c4a6809504e607fc0b881d7074f2e8c193c095136226a42d8829282e314fc5ce8ae506be2e9c0128ba3204a2e6403f917b02e207845cd41ff87c2135a0ebc4a9080905e67318b98820f02547a140d1879a033c25f80cd1fbd017e067805f175203445cb810707b20f541e88bb517622eac5d684bd0a8608ba083c1ff173a2ec402f8ba902f22e54067843b175e075c2dd8de9020e2eb45d0807109a609cc13684b9176a2e7c29981d11a220e9a0ebc05f175205e45ca843b175e07fc5ce8bb101a22e5c04c81d7029a2e6426a86a515ca105c5da8bab0a660cc419389df175a1d943868e2322ee2e8a193c071064d11d624284c083af05e40eb8b9483ff11d40c9826f174237a40bc8b9504f62e940aa81fe874f03445cb805f175211c424283a717551a961f68326882f0f947064107819e01d42dd807307be2eb2068c10701a22e82083c107176a05e45ca815100be2ea420b8099019e09cc36a86a500e602545d683d11db11a96083918881a303441004107820e2e846f486a4820f1ab4038805f175203445ce8179172a054404c80cf04da09c45cf8ba5056a10ec79b86a517622ebc36185bb1d6a2eb47f481068d5b1ab4352c05f0d4a2ea2356c0cf0d5903460688193802a0762068c0151d862e940688bb30a7e064a352c3d902f22e540a881d78132105c76c419380be2ea45da83d902f22e540a884170132005406787bd174237a40ea90651f1e01c45cf8eb5056a041c23884c1176103460bc805f01ea1574068827d08e903466e58bc70aa217bc059406183e22e8202fd185002e0d540308e230cfa2b9402f8b9d01a22e846f48193175a37a4341419387162ecc7dd8ba681a30054067819304de24b202fcae500c2388c33e81e501a22e8402f819281a307a45d9838b0d062eb2030c6a5174a0344030819317422b9444b827b03ad03460bc8b9501320342352c179172a02644e5419382f22e5420b8099002e2784139826f04e209b45da8b9d174a2e7c0aa81931dee16ec5d6835507162ecc29781d10d921a944e549e182f22e5420b8099019e01cc03a80911732053476c41d7819e01cc0bc8b95002a253c4a6814d02a22ec45cc8b9713c202bc2a781d6925b1b1c5da854d03ad064e79a892d03a105e60bc8193176a150e1398ba104fa08068ac8b9c832745340bc80ad0156105c4a7894d0a862e841378b9d0402064c57281e917663bd47108ba89deb0f647c7807f17323bd48b141938402453420b81931f1e2e8c572807f1fb508060548b9702f2150c5d08271174a09b45cf82b504de2e740ce914d00e2105c04c80171e063ad410081070b02161c23883b51755150e8ac8b9d15ca005405580ad129e25340f88bb303b2150c866514d82f201c40548b970296054c5cc8ba51d1a09ec5728ba1112f07945ce4179819e225c0398179174a11d45ce915917422e8c7d9c3090e490c7618e8ba2912f01ac0bc8ba508ea2e748ac8ba122be0a5a0bcc179230e05e423a8b9d015a02ac4a7894d112e14d45d98e4583d22b9270ac4710981225e2e581788dab033c03a85bb00e60f845d64179819e05e4356c0750b7601cc5d683df176105e65da81791762064c00b896f17522e8c23a8b9d0a6602a45cb841702a63bdc7938ef1229a0014572419387b20f5c8b84179976a02a400b80cf1c2a178c36a8fb3172e054c16e8417002e003c00a88970d5a1af45d8817907ca322c2ce86490b5643d410a417982a602640678073098212fc23884c30326041c5cc82e302f11b560548b9702a60b7423a8b9d015600547228b9f033a0ad436a8f7f043e2b940f089eb173538565da80a9172e054c16e8475173a) (ReplayFast.packedGroup 6 0x16142c48d1c9c9739142f98f989c8b02fc063801a8623052c1884bb193162ec26e0c14b1b81388e0b4916698ff0dac63f4e1d8ad639a20e6c62b039938460ca90b48f2f0f4c3cb41818a1a0602098c50d026100060a980009c1b079474f4b9f8cba2e7a3aec6270eb9198e75986629bd312b48a54c65810231926e5c077217536de1f38f629b43196472c4a2f894228ba4cec5a71339367e0af8e8a931f189c2f085e90b86155c1f586291c5e263c0314d119ce6028c31b90210c6a005c4ff8e8d028e09c47fa49fb894e27ea66ec2d319b9330e2d090f2991716847704c278bfa40fa5edc49f21550a662548298963b12c4888458b8986162a1cfc0371cbd0c4603c8b1c80970b04033806914ea0e7c051804a860f0c1c188864c978f09e42c88a088d2f1a5c75883711f791a5e34b8bc706fa0dd45be4bc79b3e0e0c5b946978d2e36825dacf8d1acd2e8e25485ad17452ece13d81da9763072c5d7c5b11e7d2eb6286857897570e3438b47418e82181a5d4c5fd20ba3d3c38c8f58974f15d47804ba588c22a42512c45f14492e8e1fe83c0974312ac729458d881616325cfc4ab22592e762d88a2a973717e47c046978d2e36da5ccc575203904b605c849d02592e5e84787731d5a1dc25cac9030b6a24121d6c4a30b5a0eb41e44b7f87c21012572c0ab05452b1e2cd859504f2172a4f0c9eb2005272e8a38336938741940ed827b058926e610981b09337333c15a8ce0931716a479f45438b4e150a4b5c1bb0a250fce1e883f28a271db4317874d0dd2144a4a7c5a5037e1d247338513a262144a4a6cec10c0d24b60a681728bab13d42ea4489881e0ec42448436874f13f41db85ad0a8634ac0d08035047a0e9a490c53f2075157e2af8f1691bb0cdc1aa48bd8796128c1da83c290a319747974811813a1a6a3dec037006a05123b2c15b032e01a4177475d8b562a7239ec0a302311c562ad85570b66157473b421b8b523e5a10ac019042a086c13c8ff08dab06ec36a82aa8e1b114c4bd47098b56083416882528dbb1d247338f290a251b5e31e83ca8dab3b3428a46d1a0163e82364c03701dd1b1e666858719851b0e1f28e1c8d4b0ff470446979d620de45bf468f8c4e447474046838b5e149a323c331000516f620688108b7702f4370454d991612fa20bc169097d0f362d5820d0b350ede1d8899e874f0164034808f1c7e085a18ec08f00b1014e2578053079109d6169862b0bf626e212dc5b110a1092613f8e7e8403021436a41fd85ae0c92068c63d17b5025e2e185cb07ce166a02fc2d300bd018604682371c21017e0298cdc801b0eac2d489d6800b025c5ce805f172a003400280611ec22e6c8b99178812f025c5d140cf855e186c0754097800a003412d8ba104ce3ecc5d2406183fa2e82006c005001a01848aa8c2680c300340308005012e017c0688b9480c300341008ba9000a01ac03480cf012a1b1c5d68bb5079e01845d58b9d066639141248bb280c308045d48ae507a62ec45da854d00c1080602f8b95000a0f445d68c2701a303445d8400d840209d45ce805f000a01a457281d503b639ec5cd81ef176615140068ba884eb017c5ca800500ea2b940f28ba1012a02445d68b99029a1c4433b800500ea1a0c572420180be2e54002807515ca2e940aa81fd174202543478bac83fb2b940f581e503fa2e6c0cf8b9c83fb00140348ae503ca07545ce417989aa105a0b8c35f1211017e02f80cf01a5002e2698e00800b001410080051bd22b940b8825704fa09d45da8b9f03fa2eb41e9817917520db40f58b9b0eba002c29585bd0b0e2ec45d591511c962e9a005c00b15c905e618e81fd175a05c413a8b9f04fa2ed457281790a8a2e9c541873d17550c76572800503fa2eb40f88bb3074e0c745d443a795ca15140308bb0863b2e9c5728005174605c40f58b9b03fa2eb41a4832d0726401c572852b0eca037c77886a517290c4e26c841683fb001457281fd03e22eca0fec1fd0da22ea20fecae503fa002e0029007001507f60b8827d176a09ec5d28257000a2e9c196852b07b237a45728ba3174e0d9c8bf834f175e3bc406f8ef702aa2e520bccae5176607c40024171800a2b940f5915c801707ac5cd400597421ef45d9800500162e742a2900c8017002c5d68ba1019e05e40b883d30c8d05c65d0869702e22e7c130800b175a16ec0fe83cd1ded07f65d18ba1131645b20bccba1230a00120b8cae503c21c32005cba1019e1ef45d9800507ba40045ce800b071610140eb8fc505222b944a781e1173608fc5d1906b055d002e3de8bb3000a0f741c58171176a033c1d28b9f03ae1a5c45e83b717562e9c1eb8587065e0e8c1e68714800b1a5c3de894f129a2ea4005800502e22ed40fe817903ae453c1d383d915ca09b45cf88bd076e2eac5d3858706ce0e8c4b5834e82f32e9c1968ae5174e00941af83d9069e1c3c33f817883fb07f45d48ae5174e0d9c5d487bd000a2e9c1968171176a0f6434b8ae5069e3bc418e86c3052e2e945cc826d00fe0c4a361cba90f7a00145d9800b15ca253c4a681e105222e6c5d18243047e133c202838f01b63a0c5d741fd93862e72002cba9175a0f442dd800b019e40045ce80050d862e7c14b81fd174609c45da8ba522da45a479a8f368d87033c1d240058016033c8008b9d17520014323cbb504e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205a3fdc5a30ff541461b38b6490bb21743efc5170fbd0ef60d983bca07f0d6419a8430900b2e9440250258962414278bc0891e2d0ce61f283389c7b113471e4ba18cba2e8208dc16102353ab6255903e9cff0b448124bc98aee2f222c4c4ff11bd0afe15f8588937f10447cc49a3829626fc0a68e93134528c624c8a308e1b12643864b3f8cb22cfa5d4c25f1cfd201625691408fff15c45d4448989461222332c08522d506362d5818c88a3199422847fd8a2e13dc75687d8877b40b41de86548ccb1ff43ff8457100914460099110883b13dc288841d0cc92166439849910c11f1e249849b0f8d1eae3d5849d092a1eb23d5c859092e1eaa8aac85d093221ba882c79d09361f8a850c7df18961e7244dc56b11352f068828bc1217242828a8c63b0c7e09328a7c49710d5427e078909f02c91ece234865d0f652a4e2d68a92a29b02d45384c778b5a31da8a5c19501e544b6437849b0f6144162b58878a19b118c05a9116a143159443e483f91220b8c41f509f81e60284078478582c21e12731c5f30bce001c7314fa9806e10e2623cdd512752fbe7a88832976f09a40ce85871d55044e0898bb7091a17cc5eb4bb78226123a5a0cbef176e2d04623485b8892427a3e0c7c110b6126c3d54ddba20a376a5e0c56f10ad2dce2d88994901f2f047d48b7306ee2df2400c80116be0dcc6b347c1893a42822c5c58b0f8212544074e4790da0aaa0a3c035006e051a0c2c185028d3176257855d0b5a38e429480c118b93716255865d1c8d31e62d78e249277118c2184305860a24ea5bfcac316fd31762ae8dc50bf214842f785e90bc643325f5cbeb18ba049463c488f889a223a549ca931ce131de2ae8dc51c7214842808e44929b01ac03781968c0f181c3bd86ff0ee61bb4171894d18ee3dc288ec49f0c9942a616b90a8a207019c8814e9b9d361e4a888c05520e9442625684310a0f12b42088e45087114162838504a1f312fc0b1848ea1e7104421845058bde14147228432a1b7093475c8250a1ab124c71d50cd873e10da51fc3dd11b90476051811c8b8f125c2e3448b892e122a37dc49d147d10a67a886fb1ee10aa620480b9055210a274bc2d11d2d42ee25484f0a16f0b6485ac0570962050a0fec65d031e07f2773c65d1dcd30d625581890282367c076483d8b7e1704039481b903620f25cbc4f5172d214e6ea84328f531ea424d885289cb01a42724c2d986a30b40f58b0a9c7b124c71e50958dc242547ef50ab85b2015c42f502d85b240b2379c6f3049942468a388dca11f058487c4c01818a117c6004ecd9d9a396a82ec5a5037e3a7a828cb9d1316060281fc46b0312425a816c5b100ae094a812c20d216e0f32160d025058240f2812c5a907620edc2cc850312e5271e5248cdf0bde271a80ec3ed097d271e25183b1076e271c24650158b5a3822805c8f71baa39c208dc2c102353fe6048902c9feb02548004ff3865a0d12754c4091d513b8e32e8ee28abf0a742af4fe987a21aa22c6c1df123505ee24c858c82eb16ac2cb405b82f6016c0ba42998cba065414c4a71894229c2617c1e1185d2f165e2845d0bca3ffa7a7c533193131167a78c448e8311343a04fe589ea1b527efc2d900ae16c412a4fdb85b216bc3ab4cb19962329a7ebc5fd0c413f366538c81196314cc6584fbd894e40527d9c1eb16753b161098e2c9b7717d416190da98ff31fc5c48ec51b7509e62ca859b04f2436a2c4c2770b1131fe7e68c7f17053e5e649861b193938e62d684ad1fad2a562bb84610c3a18ec31e8a94980312bc21c4bc98bc617942308e388a4714040cf8522919323240948125180123260028123179100060928000918723242b5856f1185232688488c89f1f0d847794c73829a0554639448b81f6122a7c6c2d105893e0614388289ec7116c25384389eb3375421b4ef3865a3bca69dc43b1a753d3e6c8843b1b313bce1ec8ef2816717bc0594f438b621a9279bcd23087630d279ac43b1acd3ca6456856b11653c5e1e983f49e0726c40388e689deb13c40ae84e69dc32be4563468f8d1e018a76cd0030a4d17560dd90910ba93b061e683e714413ae601a81c891f7375c47d844511c53ace2d5850b0416165a758c2d1041a1e2a74fc49d01723f2a746c06700de101272dc4f50376396a745cec10c0526562fd89949d070b3c16247ff88aa114c3ff4d859b0a3fe46774e7f87a6414273bc3d90d51096612c8ef69cd302542024a7d82c60f94739801714f9398e2f385f10aa5397e02b85b120e923a60dd8ae90ac623a272dc5630a29396673885ef1575394e23191169c972a844d84df58aca181268ec5731eb11c5e1998a830e2e449a661c0170026032a096c0fb017204b257cc5c113ad171e07d85c71ead02ce05988ea945f0a74335c1bb198501ee03d866a825b37d4096486d912202e43db426790f2168443f426384ce098c66748679cb62be23b4c1b3205d1946091830085533ae415445898bce177c2f685f31f7d16160558164835b118c72581a9053e06b42f885e706b2435c4848943088639042ae890906aa0fa451783490b0a219c70e882e8b0b10343018651087906b6231890921aa0d541f48e4b035a17c42ce8589088611943b4890521aa0d541f4829b069216123b4c465145e21b22c4c46508be23ea2c2c40d087a1cb439a87691ba6) (ReplayFast.packedGroup 6 0x2884581883d012d2fbe31385ab17dd16f62f985bc955f15ac40e480997662eea36ec1bb0a322abc30287730a2e1b74211880888a3180428b8450a1832ecc59850b3a28e0cea854c1b719253be62d98ef8a12b32147c08b26818317bc0608a4ca0ff12bc85450738e963b626f0c8611bae3784435506190161c3440c4fe190163f8440a4ffd81723ff43014d2799562d840f58d269037206c1a6883481e703cc077815901a5415e1d8821b158e0f841e050298312197a6d6c65d1b59407e86f887e9a1334246514cdb83d2336a7f5c9b1090e096a7ebd06d07953ed65fe8f871086114c46d4f81990a3ed459b48b39f0222ca7e4c3ab00e52ed61cd8964816717c405945738ae62ed27dcc1b91c353ece05a82ba9f2b0fec27842bb94e20aea3e6c5a703b22f0c29147c78f8e1f3272fc4b11cbd3e1e78e88f49a9b08bc7074901920a16844804d07802201625fcc417104d2ee65dc8bf900092e466838b9103ca353210ac693042a006a45bc449116d200e1f68ac6863b0c741e0479f8f3e127424b88029c5b458c1e04afda29e1ed2447c5a50fd5210e2268f1c8f431124447479f8f3e12543d0479b95fa210a39ece2d1e761cf232bc79b0cad3d9e16282f71e770b140b08e2c97fb2ff44144a3d8866179451e4f1d8b4a2062789c94d20bd31ae83f83c898d3034c0744b15962a31ac6344e998b520ebc1fe8e949bdb01c48394ddba0ae23826e7c509042b08546b74dbf8b5238223c8c6270f2136b6314911c98d70d9c63546518ca22c526b7c3af133d2ffe2818ac897fb16944804bf38b52025a5bdc6350c660f2a426c57f10992c761d789648f73052c0a681771d261ee2426c8c30db11ff60f08cfe86f72dec58e838706f60e045ba436f909a36fc1b787fc95db2bb45738367177200145fe812517e52ff65fe836717fd2dee58e8b7b06fa0dd45c44b7b96f60e0c6d64cf787ba101258ecb1d19ee0ddc1bc8b8e99ef2e141bf8dc8991f32dc67b81e116e132262d48ed698ff24247098a50978741944908f52918f2f0c59948c5918a231a626c65b1fad2fbe2538e248c0f3f24303452d8a5a14bc2988d6e8a5b33942968cf0978733941b68ce8812f025c2cb4bb5921214f45284b2b96f23fac5c04b1d9b6236a41c28b7694c7298c7b38b2b03ca3272531ccdb1f66322219bd119066e460a4acc07700fe2f0a328c65118d921966408bcf044a333a42ecd231a420d9c5a44841a13e0c8a2a0c54111b920c61ee8e68866f150419b482f84fe3c4a407c021003e0012400c80f18fd198e33183208ffb36fc7dc47ad8bde17946ed47a99126221c1b0888c877b0ef43d4838506ee2d6a3d4cb6506f235923acc8010eb11b6e5da86db189a2d7a3d3c5ad13291d665b28d7906da35b2303c6071ac11d562b88f008db73e1c7ca469980e23c72328c37918d1181e5b083671ad10ef66bc8b5f06fe357a0fac6cb03e90aee15d8fd085c31bd427442bb895a16b46479075006a3d6489e805900d6023c1da8e4083f321043288f56817702ec43f41bd8b6a21f205fc3fd162102ee0de917903f206f405f80bb057621845e086050ee6399c24a80bb031202fc224884b0b5a1fac435860710720b4c0888f55163a02d405e8a3720c20aaa15dc1890dc202d405e80c3146e218422490b30d0507e60de9179017606f40c48bc11d12437c37080b5205221820dec0bf0176180479d40bf90f2450c5e082671d1102ee4ac80bb0eaa216205dc959017621645e086090ee6399c24881bd03f202fc0d982bb0f5e431c24b80b514e2219215dc49b09261eb48a690c6817f3f4455d80bf018e28da0fcc0c503963f4453881b303f2124c15bcf51106107e67a8882e837b1dcc733913d1d32391405a84ff157606cc15540bb92b218b45e083bd01761d548aa885d222237b205dc3bd12b218b45e086090ee61dc48a081cb037a02ec8aa885d09ee444436d40bb824202ec3d341bd8c5a11c424990c1102e1d6205dc41b0dda399c3fe87e5106641e415d81bd03f2027415b80bb05c21a623d3c7fd10890ef64ac862d17820ef43aa901f22a91d5622187550f4e1ebc24b8a9110c91e9e22b849309361d543d68ebd0f511d5686e8dce877b18b489683bd0f4e18243bd86ff0ee6399c31680c5212a45ac0d990c114c62fba1dec6090ee61d5431687c122aa13dc1de86da8f4f18243b987550c5a210c422849b09ee1b6c1de87a692b345b48bb8bc11bae25ec86f887312b245e643086fb0f6925662d6895910c145b68bb8bc122da110c8b390df1d1145b65e0917712f6437c256913d22f23a668b68e98a2f302d405f80c7146e42cc55d5177978245dc226886f0b423a228bbcbc104ce25ea8baca370a4d45ce2e7842ca2e33f4489e916d83863d628b5c6050ee61d543a484f7077a3e82472c01f12e91f3647284970f9922de22788b6a2d311a485c8ba307fa458a4acc40912b13cee22f84a7180216b4738911722ce2a4415784111e7641d27cec0c505a23e747225167a27a44228b1d045072545861688f9c9e773cec76590469f3b0a7c1048e2d16061cf2518c5ad1f39256616c8a308d33256434c4a3180ae28c2896c97b225a13dc2d081bb0db5457e7ef8ff9205945761c7857e9edf094c7b78254818303240608a36a2b3079468f5141978208c43a2912d220b145c88251118932)) (q (ReplayFast.packedGroup 6 0x9d602f86010cbe02ec44781050b5209d42fd85ff05da103c1d88a3b207a09e408786928227017c08280bb022618b43c7883f0e1a1e6a089c2d3072217bc08942ed8ee61d1428b87e30926204c5cb87f085d7039c07286e0842b0ffc73541fd8ab60e342a9405f8ad6017a0c0c7670fa2386a098c10d0ac1042e16b8fed21e202f453a40f98b520eac1f08e9481933a84191405f820a017c89f8105030e032402f8c010209032608282d700be032409880f9030216842088aa68193032423940f98216041416b81fd00be143407c806f1b9e180486e88571d1a0d542bf88008217017c08282d70c02143408581fd21ba17ec55380f90bca17ac2f785f300de254446e8688821718143b9874900be041425882d7021606cc0fe847301f23d6403684370432076c7a441fd80be031408240f9896203e2098c05f020a12c416b80c520fe030c0a0908f009a07f40988181021a1a4c10a41fd820a0b5c258805f018a05044fb80c30262060408682eb0d262fca098c10505ae12c402f80c50282423c6a7843681f305046a78f9880bf04140c3805f0b62041402b84b121e203e42f485db026227dc1838f0c81f3041402f8057096243c42d882d70a1a04c40b089f71e1a2afc816828b01f216f40a381c90346437c08890748263041402f81310c0214346eb86e100ae087c17d812103fa15fc1af82f911760bb418285b1096226a420ecf0d1fbe06844f3430596c23e145f242f9871e2c42176c93d1f0a25c20fec1fd18e2356c5f3814f12ea007c5b241fd81ca31ec6cd8bed171e053c472405f80be04c428682310a2e41820bdc5e12095042e7d085170abd017e0828187021614340e385a90c4e0414258860102f6176c281805f060a20220bdc10505ae04c408581130b5212c40fe817b10861144176821500d201347eb42ed9bfe1b720fec2d709620bb408481fd21c612dc42a417b820a0b5c098810b022612c40bd421b9fe22b24109801a842b20f420e41fd9fa60bb40da410b820a061c098810509620b5c085850b0c0a1dcc0618215017a0504087850f03f9030e0618472821704c408285930752086c2c5869905f2042a2c9c1310a1f38743d0421b8a1e14340e385a90262041425882d707520ec410d83b715f216fc832858b052620f40858163036a285c531458b809a34aa287c1310c0a1dcc3a4850f10861b72287c1310b520ea41d8821b158e0f8471f4509875610aa02fc50b0a1217c42d484b11d06017c2c983c887230ec41c8417b820a18243b987230e6a145c405881902f6205220ec5a9159216547f18fc8822712c41d8821b19be044c80e410b8b520ec410d810b107a2b1a1d4c6090ee6145c2c587e0821712c41d8810b091907f608287350e46145c2c581fd1d161d142878fe083fb1fc43f9817b0fdd04c6082818f0cba12c4300850d0262015c2d890f1083a058c0fe8f331c124064145822e83fb063c258805721e2058c2d883a9090a3c340fe82771a9910760c786e10cba1f145cf83fd0afe21345fd80e5151104c6082813108862e841fe885708aa1f7a098c1050c121dcc3b8877b026210723bdc1050c02197416b84b10f2214340e382990afe06ec508441d929e1434118912d1016209420e874485f305a417c827704fe2b222dec019209916862d08cdc8a0f16947dc42a7895a118c283893a820b15ac082411b85a2083472787091ade015487788bf1bda4472082c10511ce145c3da884b017618143b9877b1cce1bfc3f582a701720b44302886102361f0457e85bd10d50a9e15382ab053606cc73245bd816a16f46f948e78c0a239c3da900b1071239e082884a8fcf08347b345a1842622fa278c2130e7904162b58104822b0ff42548fbd08b63b547b184f122b63b2c1e14105820a239c3f386050b421dcc7448c4b0936218443985fb05aa16c46d68afc820b239c2d081150209239e08a887e8fcf145c3f547c98c9e3be4788411b87620f3473f85ef02351e7e1068a151d822afc21544898912124c24b87ce8913239c24d87c8822b04543cf84890f8318143b88ddf0ee61cd443587b510e6193c2d9865305ba3a5c77288388913441430287e10ee504562d486050ee2377c3b986ed07620454244840f207a03d432984bb05ba16cc74b859903ee283c41c44898f3e1f043da88611bae3ff208ac1150a061f9a08ac4a307621e7c2d486050ee2377c82b85ef0a12142c32982dd17de12246448f99059e00cc08a4bef8c0a1dcc3e087e1a15a1faa3cfc5a90c4e18143b984a90f3e38945f785db0fce1f843d587448fc31e7c5f787b50fc2428614c88568fc318b43fa88608f3f18143b9888f0e8a1e7c28187b5092e145c3f087e784361f662d984ba8f3f18143b9888f0e8a1e7c30287730a2e1f9c8508b970fb11e7e32e84a90b52189c1678851132a176c82b879ea283083479285c11ecd44b614e8838a1570a7c4dc500b8ee61dec73386ed0dfe07e2732ca151cca393a7f7c0b90556143c7f7479f8a2e1e7a4dcc50b13710ce62f783389adf14246b74bc9882239c254acbc9152909e631382789b7712c485549c78066402a160cf4b1b7508ae316822a85531274154411b8582271a025c04b023544760469144901315e4404482181ce0c923fac4551ff9157e3fa855f1041041608287d497df17ec5f7511197ae12fa86fc5ab041a) (ReplayFast.packedGroup 6 0x5fe31384b10b5e17e418b818b02fe3c3410386551dba2c42180c1870abd0ae6171805706021be473386ed1eae419c15c430186023dc40b68283216a3f7c07a8768915b41b4588489b8e4e45ca287c5f90a1d11f60fb8bb508f9223e2fc85270c6617d2445c7dd008e31ba434ccff1a8207945c248678a7e09f475146a78d4e298a417caa90c9d207e23383fd07311dfe441805f10f11b6623884b6873b071c0bb8a10828f051c0e24177837605da185c69710ad07fe7e9904882ef06dc40f40018d46215c313862b002e0064433830b0b86263c417911b12a22b0c29e87a500c60b9c7398343111a05dc13988870f52227c1b183b911761c4c0ff800110550c2e43388570c5217a42f0862706160e744878e2f1216156c3d4888706ca1b62185c86710921a7c13488570c4e18ac00c889f0efe018c14482f113c60c2c1eb82e7039a20ac78c819d0b0e39d43dc821f1d551dfe42486290bd21784313839b1c5e242c2ad87a9110e079c36cc3630db21dfc45d486790ae18a4313801700323db47528ec303aa0b9c44f888b0f4a018c036827d1e3e0e6c7178e730d3e242c3d4888702ee0f641dc81531f5e1c4a42ac6011461213e32c8eec909b17f48704843840a08bc588479f9576237c0d9855d0ad10f3627e8e5505a2083451083cd163a22fc877913b0f3e4502344c5fd0d111c8e3918e67189612747f748278e4a26222ddc5bb115907e637f86e90de207e2412c1c30382006a166d0ef059920760d18ae49033206440e8b8303ce2cda40ec1f119f9206669e8b4f03d2335a3e2c7c51a7120564c3881503e207a466a48159696079c59a470584ca3bca1a3c3610d0a1c14778832d0d5a0d1c2958bac8daf18ec36b47ef8e3e1fba409cd2f19ea07945b748098c7e18ec1488f79074a094a1b7c37b136e0dba403c44d2101200e2a184fd217216b4563896514a201ac1fb80f9078600d47ee48019d9a2ba23fcc65d0ff11fee84883548ff317e420147c98ee61dc439a8ddf0f911fce29e8e128fe30f3c3be47ef86c20fca3f0c025007a44a403f8c628fbf442c0d247d19a921f1669d8c388d4f1a9c3e287d103be3e0421d8b068fa32c9c21d8b048f8b32140f581e518511f064058287114d1a9e353843b185630bc58447a19ef609c47b2424384860a423c7c78f196e34c40f58b708f1f1e3c5a581ef19291e3e0f681f116451dee0388ed08ebf18ac178806307361e9440d890a8eb7079c5a9473ba0ca4034125470d951e3d1236ec2711f19100e2d684028d4f3e0464c469997c22bc41b38bde885f10bc1c946898ae2187a2ddc2871039164e4d88f0c84c306741308eaa8b17094c7fc82548ad7005c02b83ad1b75157e2c485bb0abd15864648c4f11922ef45fb43f987f2432a2afcac10036070c29443f996560db41bc8da2822b0ff4254845b1f7a045477a83f9098115365f880048a1f189c2d38dc48a03143c28088de8a1f16247228e3889e7089468544738ff622c2228c4b10b5a2d52224c4b10d4d10de14e849b01f610344038ee50b661cdc39d875f0de213cc79041818b4a060220ec1bb210d0fe62d483ab07f20f021ffc3af0ca9030e16b818701850ea674d864e872324241e443239e9210c218ec4ad063a3b5a0c0c1bf03010bb641e855284f301ac1ff90a684b720f456441318b520ebc74a404780be02ec2d481050962189c300850d008e0bb4221813105b2015c089825b07fa15fc2b58c07099e1b840a1814701461a4c725841c84b7044c12d83b10b520c1c02b82d90962062442790090392050c75981a302c6047c8118a1482630bb4221804700be04143008131018a289420982af01e504c6023813107fa22dc1764131808e041402f80bb05da04c474c88b68263041402f80bb008e0bb4221884f031242ec31f80c304f212c4300850d055e071c0988c35016a0c8c794886711350c8e30287711bbe0c8a098c1310b4243bc5eb801b05ee09ec4dc432380be112441f8652860f12c486142ed80be02ec08282ed05b2011c089850d0312030c0e48eb30b662b4a176c05f020a180428682ed060e4374191430780be0bb402386010a1a0c1c1fe83238afe15ac434430785da011c082805f0176180428683071d32215c2bf837a860f041402f80bb008e0bb40c490bb09d218fc0618279052212c4300850d055e071c2b58d7f195618242bc87730a061c8c1918131060d0c8e0c482f1186a355c41380b5107e3aec3fc42ed808e017c300850d08d215fc2b582ed09a60abc6c142ed820a017c05d85a9008e11a428688570c0215fc17643078b42408c10d4305957a2aac1b3894485db3a54484880084f316a41d884b3096a383c02680731dc217bc349810f207909d64018594808f15ac023411380ae16a4258902d1fbe081c4d883ca808f0414258805f0242180428682af0226087c16c805704ea106c06290dd028a2adc2bf8c4117ce3064703809b12c2011a13acdd7020a044c02b860100be0abc05d850d04f234ac13a427980ae087c2bf82f906be2f9455c8b6084eb017c30081050226015c10f82af17ce2d9455c90f71bc1044e300805f055e041428681c70226375c86e857f037632ba089c50d038e017c30082af017616a408286090ee6223c08990dd0afe32bc40b87450926426420783b114921d6c2a682748227223c1d48113140d))) (q (q (ReplayFast.packedGroup 6 0x135c022803f19da287450f8547050a0f0a124c2490e390a16240915b1b7e38aa130cced143e2874035825f0506218a12fc38d0a8225a2124c1c11e4e372a10ec19d19cd0706671804519d206ae1bc8b328317164415f915b0a6a1732022c075011e2f3c599801f031600f4785804519e202546698b33011e2f3c0c58e0d003e01d401e835f0fe5062e0228cf103162ccc785835f19c61fcc1bf8cee831719e4787804519e22ccc0478bcf012a334c0c6818a833b04840928c51014613820c6cab90052087c1118c81178e333a0c5c09519ce062c67288570716218a0c5c6770e0e0114678809318c2025466983d5217e19942958ce112e633b2054c14f19c2388c6764045808a33ac67684d3220501166768075011e2f3c0498c6119c62ccc00f837d22f619e47878045134a3142022c6791e1e19dc04a8cd304be2ccc0478bcf003e024c6308075031619943888ce1029a30c405480450086088c0908e9d199d062e033806907ae339c242822f1c5505fe55b8c3082bf148c6ec41539326264432641499cea27ac20c411f8d9a403a07bc14503ee41c205fc61b1a7102f62a9855707d619a2058c167137501ee0e38291194101762fe861c809f17a42d785210c6a189c315804b0b5e087c02782e500ba0704119823d13c6446c4e783cb132e0e6c1f7890b110e431444f87130d3e0f64015895500f501762f685e90bc217ac447404f8bd22aec31b86350c5217a42f08627009616bc02e804f04a2273c1e586711c5e0f6c04a869f111a01cc7fa90c505ce09c4424855b0f4a14cc15a88a0809f18a405888ed0162013c02589790b5e18d410f83c1017a057c1cd90c505ce227c449890b1d9e212434f83d1033a0f9c12487a5056a054c3b740bd8c52189c31a85af078238bc1cd804b12f216cc05e8667110e4314173889f0f4a1ea44858ecf056a054c07b40bd8c52189c31a85af078238bc1cd804b12f216cc2f085e90ab618ac862889f1216212405e8f050a663bfa058c11f009625e42d7805d009e087c05880bf0c6a0f041cd814902be227c86282e70f4a224c174890b10920ad41e8879482bf0a1434f41498c52189c31a83c11c5e0e6c44390c505ce1e943d482e912160ad407bc8370e0902fe31486270c6a0f04717897901ee3a043338ebf017e298453389dd1346297450d8533010e3e3a05fce81017e047e3dc882a81ef09fc1a140bf8c52189c31a83c11c5e02f63d48ba9112502c64bc83b900c64314173889f10560a247a3814b010a1a7c333858707ae0984424405d80de02c400b89ff02d20172058c1490b5e18d40e0855d0bd2395402586370c52189c10f8825016225e405e811f017e0c940b4800109da0d7c85c8577188e3c8c5ca87bf1db2376c07b860511f21de46018743098e2ea4536411f829201b42f485eb07720cf4031828905ce227c415834912da05a47a3866d010a0f145db8848817f25e405e863507820e6c19980bf00ba18a425b40bf80da18d431584c309da0bd4485889f0f4a1ea4449882b05d20f443328fa2817b057402e40b180da18dc31a804b0b5e09444e783cb0ce20e6c34f87131216221c86282e707b200ac13288951056137c351404b8bf20b6402b804b01621b8485a80a3031602f45d78bfb08a229140368b7b043a164a05ec0b10dc20b6485a80a30316012c02b8121043e143405e811f205a3c340e18825146e2c447bc877b065616241d68ff5020e1954565855b017602fc781835f0aee0abc48182eb1d4e25647c58f8517bd02fe0258631023e3c34816877b05b202c485a8f7903861b840518b111fea02f451b88250caa015c1d681071596156c2c480bf1fb615f208fc0bd0c6202c437082d9216a028c0c580570bf2047c41283ad0caa0cec16190531589047e05886e105b242d4051818b023e235c51b8682823f3f7c13682d9016242d437080a3017a18c40c5804b0bf204447f58fbe817b178c34180bd01621b8416c90b50146062c02b8825075a19540af9053023d057e05886e105b242d405188250b12182c05e804b0212210c32f40bd8bce02c437082d9216a028c0258057205a3c344128f7916220eb44d886dd023d02c60bf80b1017a062a058c17f061a15ac16c84b102fe057c2fc8791009602c432f415f82fe12c42fc82d90f22189c02580570b5e133c0c68f1b040e28a2058c2d90962015c0a2817f0c4e17e43c884fd02be02a405880af0bea183c0d5417f82fe2c420d5c60d01dd05fe025817f22be015c25882d9104a343472f417f8312012c02b84b105b217e400b8589075a19541ed81ab089205fc81442eb96ce3e145f441ab8c56217c07086a282ff15dc82f8b1082bf012c412915e8097061c18b86e105b242d4051882506022c4432a83db00ae12c42d785f900960ab42bb8a9d0cb60ffc331404b80ae0c5c37082d9216a028c41283ad038607040bf83010caa421458883db0a3a12c42fc85af009642e405f82f9097a06ac1458e4902be03c402e832683571b8416c90b501463c342af85ff0bea0b0c8a3404ba27e195419982d9216a1b840518b1107b612c42be852b07fe3c346db855f1b8a06ac25e8075009606d483282eb116a2e446de8b8d1cee36ba2afc62b20a639ca1ffc28d000206aa18bc2d90b5e061c37090b50146030c8ba417f85b205fc37090b50146062e2a183ff1049) (ReplayFast.packedGroup 6 0x27c01e40e38056038c5e781ab057e30c20d5c043087633aa071c04319d6063401481ab19d20ff401f84a9008633ac671836301c62ccc67383c900ee0f542d486a90a5606b2071c04319d6338c0158b3319da3df407141ab99c60f440198b32831b10ec6184139808633ac1c18dcb0cfe1c7c33e86bd0cf23c3c03b802b0052130c1f883d3079e33b46788ce7204e06346288cd3062201d4630404399c600a409c8043035504e609c8ce882ff11a4484413989a633b2021c469005100ce01484c3058500ae671803319d200ac5e7813918c204d4628814b0052130c090808702e60b0435d403399c600ac5e7813918c204d4628814b027a00a409084c3143a287c599802500fe05cc35d8f27007a0df47e78cea8057338c0158077166500ae014803319d6010c618802b0242130c599899919d2138c63089771259010e16f8033806630c40218b3301c7314401484c306fa372c33e86bd06220354630404382fe00ce014802b0242130c02186870d7a24b40c48c6080530a141af824919c600cc014812107722f3c0158b33014b372c03b8952805300cc12483b916660a145e7824900660f6c014828506be029455c821f13c100a61af8bcf1b9619e4787804519022ae4014821f10ca334c7e983a48067038c01982df81b233aa019c0e30066059c6764033806609242218285072e0f7425f8cec857f028447b403381c62ccc6718ce7065e0924142835f071633941ea8033179e372c33b870119da0e841ef8167137900ce673828504920e2c67283d519c601140718b33004a0d7c0198139026a3184628807f22f6052c33b8ced0e220f7c0b3825700e500ce01980a51faa038e12482851862038c1c7838b19d610ec67240e39862339c07182f519d5038e1248285071233941ea8b3319de338c1af8ced01c6048415f806587be0094672804500fe05348698fbb0d5219dc29680650e22388c12b8ce100e60b7c0b18ae318a1038e1248285071233941ea8ce319de0cbc1af82e90cee1c1c38090bf0a5614b47118ce101c631843328cd313a616041d142f58492110c67683df05d70c7c07842e99666372c4318bbb12f22f3a172c97d19d90926671824919d90b0e894867f0e3e1df2160cb331e4e44a2124c24919d203645998c310582339467191290cee1c0467682e505863142172c3e9097a058c8b28ce6858744a433b8ec912390b060718c6119d22ccc043828506be338c894867f0e3e0fca15fc0e318c10a16671828519d206ae0d58856850b01147008cec849333a40e0c4b708e22ccc89486770e023fdc67383e5063e221425f41ad918a170c678419d92ba33b2052cb33014a33a40ce8ceb038209246728ce3152206b40c5d1290cfe1c7c3f8818a8493067467580a519d20da442b81c1833a33ac0528ce90382338c5488393166644a433f871f035a08763f88ce7208a14f467883d30ef907060ce80a5073106b62628c611c6233b20cec463014a33a467181ab08362ccc01291290cf21c0c7f9834519ca0cbc0c5c90919cd02be894832f1eba19e2052c0af01c6029463040af99d62f2454880af07ee062c6768dfd01e1062e7138cec815f250c672843b186233b40b38dfa814b106c0228b3319c601fc05280af19ee3c2a057c07f014a009401e86790e063fcc1a28ce50656250a052c02506be0e2401e8ce5013f19e43818ff281170e1442b407d81ba30c203ac3d319e237ac676404599da022c0e0804519d201d410e8c61057e338c59987e1004a19dc33c867d00ca3c3c35e80af18a2029403e8ed302e62f3c261808d1c56334c23882fd0206338404f8284814b1bd40ce8bcf043a31840578c510246302404580a519c6062c0e0804516661f8433b8701058233a42388ff719ce0ccc47b81ad152102be67181c1008a087459987e10cee1c04160808b19d2019c0578119204e09220cecce30382011410e8b330fc219dc38082c118c2022c6748067024a06746288ce7015e04642388ff685830484671804519d22ccc4cc804d179d0afe0a7814d19c20a162c28c30833b04ac0ce42618156034a10ecce300d601a471a8cd300ce27bc5e78b330116179c2f981c1008a33a403a8a1d143e08746288999157204a410f8227181232040528037073e24a4195850d1f150876033806900d627bc5e78e3519a62ccc0e0821d157109262388248843b022c2f885e70be601a450e821f04460872124cff719cd08761608cce8117338c1248ceb166608745e7808b18c2011467484c5011a334c67681c103161f8433f871f1e2e1fc46788ce7066624244b7853d07310876671806b19da01a410e8c611c6a334c599824919d607040228ce91b962ae433b867f043e089c11187010e3e32046678925141233c42c085910cf6339a10ecb33003e09246758ced0382011467484c522f619e433f8f0f0e3e07040228ce900ea019c7ec804307e230241e7821c833b0674604424984c22f3c1248ce51666011467483d1038201d456f8dca84c333b41248ce303172ccc67281c100ea0094130803d0cee19fc793871f008a33a40458c61011a334c1e881c100ea287450f903707ea339c26184bd18a2052c332820104b23384678818b199d098602281c104bf0e5442b424999da01ac50e8a1f04be09245e7808d10c5092603581c1008a33a403a826119a62ccc124878919e2)) (q (ReplayFast.packedGroup 6 0x8a435a41f5855a07d210ec2911a51013e318804e842f21643fa88d4840b0b443f341f58cb63aba057c3fd1daa116c05786d7081e3a1476582e083832a448648a70835b13f41db8f931a5506ae60b861b183d06762569170831b2d2430d8b56831706ec143894f03e905e636d885682e710c421c85f3082213c4722405d8ae201720b8c4a9173905768328e7b049905666da83d71b85054611f804f173504ee8ac8b58827314b46c2412b83c232c208ac64d0bbe0b12081c49d1ff903de48b88d3127903b610288ac81c720f479240d58182237a043c409088a3ba475487830f0e440433a814f010e1cbc1e9826b1bee10fa057c45b15220452054c4871bb902965e084ba814317e431582cf0cba100a04fc5f918f1027620587c880b341d402c907b063902165e08e3d100e0fbc1cd8e4080eb12c416c805701ee40b2032c4a920d501165b381e51a5900ce7538b668057326421d8c2a805321e43f580290a2e00a40e38aaf055e011c14885bb215100a614888b3038e05dc1578c92804f2cec3ad8b8e804301a413991368017338c0158ceb00ca0d7c0148c0916660084019800b18c2009c6738a1d143e108c0578ce9071601d433c8dcb05d22f3c022886280eb00a4604802b19d6108c599802719ce0cbc032802106be3d72015c06506be2ccc019802719ce0e24674802b19c501960058c6100ca03b46744065804e339c6718b332252010c33c84c300ca33b2022c3bf027500ce0058c61008a33b40198ce91bfa002c6308159004e3ce455b89e88067339403a8ceb16660dc40198ce280eb002c63080dd008b2ccc6188ce5001631846718f0b19da10ec0ae8ceb09aa00cc4dd8ce88067009c673802ba252020c019401386fa01fc76380e28017002c0b682e4801733b40098075118e33b40158045001501d6676804500ea0f7c0158085080901d60138ce7002633941ea8331010a01d438d8ce9010e40da042cce3004e339c26184d319d2010c59940758b6e009c67386d9074101962db86d91fed00ae1af802719ce004c67283d5005230240228ce300560f7c1c78b3319de01fc3548fbb0a5a19dc054871104ae01cc0b1816718a230c409180648057338c0098ce519d2021c59991290fde19fa009c16d004e339c0228ce3005633a4043801306be2ccc89480338cfe1c7c81b402fa1f212da009c96907d20d5402280290056009c50e8a1f137e027c23785fd0026128c71480e880270f0c1f4835500260f04346863b00b22ec43fd402b87d2134c747402780523024013802b18c200cc5e7812b02e60c6c0198bcf005631840148c090256338c0178b331e160292019cced00ea33940158c61077233a4043802918122424019835f18a22ccc6e084711ed20282019c163006501d60158c61077233a4671808518a2052c04e80d519da01d4022825700e605a4670826b04c609746788cd30b2208dc683821681ab00a40158c61010a31440a58ced00ea0ee467483bb19c60114588814105a6027412b807302d23384135826319e216446f7409d86c20f443a9408580ea33b40b1847480eb0f94676402b80562f3c1dc804500ea1b0c676407d88e20ed203ac02719d201f467283e312120e3406e8c3119c62ccc8948f270106218c036804500ea09c41d28ce10dee333a03ec02700fa0f440138ce3166644a47938083008a33b426a84bd0d86314412b81511ded00ae015835f12123c2a015c029181200ac62881291666338c01780a48057009c0bc8cec804f33b40148c09004e2f3c67583b919d2338c59991290cf21c0c7bb8ce50056070203cc00f0542295402c402799d600a4604803f004e04e46308079025633b40428c5119c6108c04e8c3121ce130c25e409d890a040a042c13918c233b40148c09025605cc67580d502ce021434e809c810b1aec042413999d600a46048b3300ee04e462881291022338a09ccced090a37f46768ceb027233940b981211efa063209ccced166600a409c8c51062605cc0908f7d01dd04e60148c09025205c409c40ed922233b2050c3e906660ed42c08029181224241af84c10142058c0ae81690d721adc35f8c5118c2338475a8f0f0e3e048c35080ed131a0ac46748ccf1ca20fc41e98cf082ff0df442b417399d2338c4cc8b32827300a460480270149040e83191531b3d02760148c0902460274675893519c503b60148c0907723f645e74085808a3b741ed802918121aac350808519a60e94138899a810b00a4604809d02961aac0818471010a05cc26183db097233b206ac16d0052110c07640a1805230240b3815d02c630c46308c51024624b204fc02b19c6130c6748b33008605fc6734043a25222a43f8403387d211d2015cce319d2130c5999129031619fc1cc871f043900a6014802b0086027c6728033186202840ce8ce901aa2ccc09c81aa81ab2a4406a84e902ce0bca0cec09f19ca0f740ce8355013e3394021802b00520cd454d8cc2833b0ff40144033813e339401481ad002e00cc67483fd033900ce59981ad013e33946718a1d143e00cc1e9854b19e106b606681ad008603c20d6cce3008600ac0148045143a287c67684db02ba13642688ce9166604e40198bcf07a63a1467882472036303c19189c6835723dc5e740e3804a45ea04fc04319d6063407180430836338c675836301aa3184599802500fe) (q (ReplayFast.packedGroup 6 0xa36012802314010a2e182828b153e24ca145c36506e624ba0fec02f225d07ce01781578bf217dc461408d8da207ca041c0831fd100be146802f04de17dc2fc86450c8200a43628694805f023413985d70bb63de40ab802f0bf217dc2bc81fd055e411a0abc1571ebe09c42ef86450bee0abc53b8ff91ebe0b1429687dc82af0c644938187061e0c641af86430bf2177c32286390bf6190414589fd2266071c80483212006259c10f8157073e3e1409489c08517065418c802f11a62a141c6838f14f229ec54083d1010607843548897001500be017835305150a762ab910c8517176c320828b15420a4c15a85db0c820a2c5508469005e17e42eb85df0bee44342ab90df1ec241941eb85f70bf6238c416902d053a02e419942b58516151c234802f056a150456d42b5873a2af42ed86411542175c2ef8e4921be0d442ab8f6120ca284452783c706120ad454c430986122a221e3c5f90bee06ec44e43518bee240c0ed84d7146614cc570428b8a8e11a40178351073a0a2c1f683c70b92428a1f6c469073a0a2c017853503b6428c1f68ada8a6b11a401785db0bae155c29a4351805e17e42fb910d21460d441f0839486a300bc2fb85f9221a428c2a3846906a20a2c2e4454788d2152c2ed86410abd11a6234802f0bb619042a382990176157e55082968a8f17e402388f50bf617e4023885b10b20e541f78e3a88d300bc1a9c095072900be2ed8641005e2a84146808d9ef21dec039808d0c8619047eb43338bee229414e85c711e50a362fc85f70efd01d609189d0805f0d7c32186450c7219042ee807506222f045448ad901ce11a407280df13da25145558153136600940a68c0705f63b4c0918adb13a20fa48ab802e80eb0ccc146829900e90a362fc85f706a6151a03ac333051a01d214ec5f70fad01d62fc85f70bf6238c1e38351051601cc42c89010bb6175c2ef86450b92154c73c90651e76229414e8eb7189202d43eb85f70bf621642fc89010c5e1bc403a42b5856a27440b18ada878f17e42fb854686a317e42ed85d70bee3f4c7f38293073a0084886428d8bf217dc0358095011a0a341ce910d06a2190445e43338c821dec2a58095011a0f1c19988bc878f190c32083c68a971dec7bc85f90bb6175c2fb80730042151e88685348a83176c32091348a5b176c320852c873b17e42fb839c8a6b17dc2e18b9515c114c62da88fe8a5b2a8405d4517840e2a843c545078b4a37e21ffc62b07fe072a0c2c0c5030913c62be80d483f307e432b42b985b20ae2274c5a709fa18042be852089730a7c762445588aa12e2271c2310e89138640586fb0f4512ee28e84ba861711bc18544df8c121dcc73383e689b7157446f44d58fa6040c46d40439a2e346c68c8043168d134616884e5129a40c438644358c2e18645c743f585a616820dfc1bf0869009e1fa8026899f0dc442b44c78db6137430344c58fee168c451409f8952013c04f44bd9ea2391a0a3c18f05ae37140a08a45028d12ee2fc90728973115c46a441787da105a1d5c6990db608ec84984b915de21741b383aa89731b6c8498e0b10ba088c687449b9aca41446b64481928e226223ec4970dd61ccc07d847d141d11d60db8a58889f37b420b444d875e200a224c57711be178c311444788ca07d221fc6890c7641a221ac5a50a2502fe05f8d3c881711b40fa4403950629420c6c18d16a50ffe1698756844f088c1138c8c844b0ffc112822714710ffe4fa822313f10fd61fa81e503e234121faccdb1a950fce03680d286d30da442b436386c6215a13bc277159e26aa1f8c6970726215a1f3d12d05490f8e79682aa87b7360c2988d6a87af140c1db43ab84462d0a029c5a912ca014c7c840f98b520eac07c8594879f0f342e143cb8bfa15c459f43c98bfa40e21b0c36110ad0f1602e85ba869711ac0fa40038696000a1e1c05718d62c421ddcf9f04a90ed600d90ef22450eb600790af149a0462095c12b00650e8e0f08cb8874313d42b18506873f260c4c2864c83eb0ab40fa437b833e3ae21b7cb871a0207946a1434597a62bd40f28bdc86870dec42b4335866a257219ec1db00e23e2219dc36f10ad0cd61f4896f0aea1dda195c90912860f0a191c0691f490aa681d81dd1591092628f857a83eb196c19a886108120cac0fa8e0506460b5c16782d50f6a44b43f585d5036e21e412482a8865f111c42b43238cb60cbc19181951dc63b9c4c090ba865f0cd4430865b03ea18842f2832f156621ca19ac65b0c4217947384331944220e2190c2d5064208cc741432f892210c442c432b989a21f2191c1950cb613ac325884083eb07d4191832781721ed2191c8610cb618842f280b5086907d616b81f5030e427a18dc0b90f610c5e3ac885686230c4405d844f21410c4e2f58a9a800300044ff4059895a2f2415d85ad018e2a4402c4311889a21ca180c0b505550be67ab889885eb07ac65342f382de1ed2174cfab16bd0b96317878d0dd244c202fc7e500be1fb2170c5890b7904360868d6f0d2616a445f87850b2d0b7e27a8506858717f4465411f8ac60a1c0dc811e858302e415fc1bb05561b5444d86e6850b1d240dd85d081a318ec2c580d082bf24840af4263a00e1cea12ec495136900362df800c82a3408431b86350c6229140a38f7302a20722124c4470aee215a114c49b044e) (ReplayFast.packedGroup 6 0x107c7e5403d927202241a483d10d5a0e4c77880df01ce0964486814d122500be2fc85f703e207945168a330afe0d7c519852b144644a433b867f0e0e1c7c3568a270a7a1e5c51a4025813200bc2fc805f00ea00c42fb89231472286489c81f314de15fc52d802506be14ac01e86770d82074204cc031005e17e404c81c71f26087c04d8a651246258c07b8a5a813702642fc81c7043e3e4c02f803101360794516895b144603de1bc8ab8813700c404c8f930342276400e85f9038e087c03a805f0bee24e448d8907125e07cc4e489450d160d1c2bf871f12660d7c3cb853d1291026602f8083810602641b28916813307ac2c64083805e248c04c89f880eb017c01785f90bee15e48868945013629ba02fc02f0bf217dc02f8579221a07744a28a6f03fa00bc2fc86450c82067c18c405f8bf2054c07b81c700be445448b405f8bf2054c07b81c700ea017c2958031022a14fc0ab80831561055e0178031227214ac0ab81eb1425055e1e981eb14061aa4500415380ea017c2a2894503d60ccc50840f780ea017c29580310bf217dc07b89450a7e15fc4a4893906be24cc49786ad1de21c743cb40f780ea03dc0f58333140503de02f803101ee14fc08acaf704bd03de29580310bf2176c2eb85f70aa215fc1c9808307a200bc01891390a5603dc3548a7881ef00bc32286390bee1904157815d1041020e017913915a239dc5514075805e00c4295805f124629bc2a28a5f14ca020c52d405f805e17e43228641064200bc03a805f124501d60f8802f0bf2191432081ed0642245a02fc1ef13f100c602f8075127a00bc53481f1006101d603a85f70bf60ff447d407582ae00c202fc0310bf217dc4618075005e1914320838901ee017c832824c80bf0e2407b9065071203dc0a9827d07c216cc22180750c8225fc02f83b902b5017e32186450bb218e432081651bc6017c16e811480bf17e42fb8de300be1f6a0b2c5f71051056e017822512c6255c110895e82a70e24018855d0bf2176c2eb85f70aa2443207bc0310aba17e42ed85d70bee0a72018c28b00620e3c184403180620fdc145403180ea00c41a98a0a806303dc03a8031005e054c1b289f882a700bc0f5809983c22862018c0750516080407b828d060a00c404c81a71d85026613d835f013219dc1a8835f22f600bc321864103d6276c0ad89ef1fad026613d835f0e0e054c04c8a4114860cb4525834f02d20f641fd841714a5054e1af8a0314020cb41a78a0d07b2277c0a98a12813300bc0cd81eb14be296c1968661087602640b289a0851b0a2c1468075061e2842146c52b051903de14583fd00ea03da145c075005e17e42fb82b50afe0a2a15ac5f90bee15fc4a2420184020ad44a2838f225d0ad6100802f056a0c7c1c78370863f0ad4897802f06e10ad610080750bf217dc8ae8a1084030ad42958075005e0c1418f835f040227e448b8a11140600c4500832d06a219dc383834f07b2284c29f836583ca27c21a8c02f22fa27e2100c31f06be0c1415a852b005e0d4c1a88923128a24ac499892f065a077c48d853f12920f641a78ef1128200bc49183650402244c26c88d286cb01d40a7891309b203da1a8c305005e0d941a8437183d629ba1b2c2b5060a0c7c1a9802f072e0d940f58a5a86cb008c1af852b005e0cb40f581e1143214fc53983d9069e1c3c33f917b13b6234c26c8a6a86a700bc49e81eb14d10c7e18280750bf217dc42b831f06a615fc56c435390ae3edc42b802f06e20d460f58a5e863f245c501837114150c1603a83050bf217dc1c5857e860b25145088ad9060a0c3e1fe88d2860b0c1442b42b580ea00bc15a828d8bf217dc2bc4031851a24bc0188916861301d401782b5928a0a2e53781fd83d6284203ac02f0bf21914320832100e907ce01781fc80eb01d401781f303fb07a40f3892283e700bc50c81f11235054e321863904fe05a47ca841680eb07f401786430bf2191431c864105160e2c4a28a6f00ea054c88f809b83ca28ca03ac1fd051607cc017838b07122b6489580b5128a29bc04083dd01361a6c03a80eb15b6136418f407581b62adc03a89ec8137026c15a89b285170a2c184830e866700bc2fc86450c820c860cf90650633436c0e3430f861e0c648038a32863300bc0f28a6e861f176c2eb90a30e32155a184c1fd0bf217dc1c78579061217e40e381f3005e1914320830f0632067c83290da8633033407585db0bae17dc2ad83e1055e3cc40c184bf156a10ec56a430f8bf240240e3802f0bf60c3a184c5f9038e402401785fb06120c3e4f3900303423c32184c5f703e607f41c785fb056a26b44d380eb135e136447d42b58bf2402406d802f0c8a18e42fb82af02ca0c92145c1fd0bf224cc4a2838f201224f421d890d1c3e25020fec857225e0a2c2fc83dd0b7a0d520f9ca79005e17e42fb8a57124e07cc544857f0af20e2c2958a7b03fa079400541fd805e295c04088671cee2a2a0f9c02f03e2295a017c1fd03e600bc2fc85f7118625120f9c5f9005e07cc89785f70bf6215c18282b508de230c18441f3805e07cc48486430c820f020f9c02f10ae17e42fb81f3061e2ac41c2857f15790c3e0f9802f10ae17e42fb836d06e615fc56641f3805e215c2fb85fb225e07cc55e837115b211bc184c4d315b50c161c3837d15550ad6552837f15b1))))) (q (q (q (ReplayFast.packedGroup 6 0x42a0a8c24102a2050a08ac04b022908ae74b820d0b56166455f8508845308a411686b4845318b4115905b0d621acc72686fd055608a418142479eaa21aa112c0b91015051e32c90ba804b00940a3421d804a131a10bc0252165084e01289ca8417009451f4203804a1f7a100c0250ff507f6012845083e7009471041e9804a1e420e9c0251cc507460128dc48383009449441af804a40920d2c025131506160128bb082ef00945ce4173804a23720b8c02510a105ae012854e82d3009487f4165804a2fea0acc0251f85052e012874a823b009479f4105804a28aa080c025062903360128e6e800f00940034099804a06ba042c025034901d6012864c80b300942fa4013802601642308f2b0bca37a432c88c110e1004e02c869100b211840fa8f2b082217942038de9174a2a5425680c7002640443108b990c7e01d40b98f9d100a0c741dc809880eb02d425b82f11ab231bc41a912d0ba9004e02c8de908c207d45d284b71e5610442f985ef0bca12b407080d7002618741278397073218fc1ee82a7010a0bc408e807502d641b40e9802111e102160b9873d1f3a390c05e407580b2118479585e500260a9c6f48399072e0f74208824f01ae03840fa8ba5096e17bc178811d02d641b40e9802111dd004e01280591bd2035c070846103ea2e9425b8f2b082217ac05a8a95095a0d7c2ba861704f2122403a8e2d132a0a9c1c58085043e28ac178811d13ca05ac8368257040604140098ab9200e091c11f8344802717bc20d8f49124240341549083019a33046648cbb18be32f41ea8012819b04040664105971a2c3c21d8b80820301fc88380230cee19e4388870302b20f547f98da6819b319c0f58b18810b016423081f51e5617bc6f48a95038e0b6c7428805055242aa03ac59f0b6244547e5405980ea437475e8e53016a01642cf85ad0b6216a40a587cb0c5e1ba40bb82aa80b3394c05a807502020164042858f17823f1a042c059008e437472980c7019a0c741cd8101095a118c2188407016a3af44358493010a11dc39b8e4d20f1021602c8ebd010a21aa02cc0591d7a437403a87cb1ca6031c066831d073612b42318431080e02d44358177209e11da02cd0dd1ca6031c066831d073604042568463086217bc20380b500ea3af44358059157606cc3eb82ab0dbe1ccc23e8dd31131033625682a7227a118c218840700ea43740808ebd019a053443587cb1102240443d878709ee1ce46f884790cea0acc45240cd80ea3af489e84ad08c610c42f7840721ba082c759899f0b660e6c435814d0f9611dc39c87990c9d01d686e845b1ec60334082913d00e9041608083fd08b6437426184ad08360d7c3d982f1055e222c6aa8d511aae040c22c87310cfa44a45ac4103820a21e2080d0dd1d7a040422d8f6300ea3b547a191610826271a080cebd0202167c2d685a90206052e023831117821f1c4bd41039d7a1f2c08086490b3e21ac25684631ca6031c2188bc9080e1e1c3c087391bbe11e407a90f505ba194a080cebd10d612b408087cb0206118c72980c7054e10c48b08407063a0e6c23b873917fa1e1a081cebd02960b3c256846302e6040a0a5c0251d7a040425684b70296197c515414b855e22cc10e4101804a12b475e804702023cbc05d814b0a862f0430281b30ee6399c86682aa82971f1c3d8886f108a05bc3a04101808e3af408083111782180c3ba81030f8e394c153916104621d9a081c46300b1040631f805f054d03365e48e448133118c2568e2c80b71a8c0ad81b300b635fc04c8b3d016f215c0a68607229605a405d409990ae056c6bf860716c2385c1ee8831080a01a435788d080b7014c430814d00b602ec05b816910ae1b6c06684d301310336300805308dd02de0a68165016d016e029860100b611ba05bc8570a420ef424d84ff09f626da02dc02505f6040c0b2815b0366215c26181950c063a2c83b8771016a02dc39580e9019a2adc080805b162a194419b84dd059e207202dc15b036641dc42b805b0d723ad43508c5516260d9c220410198e231640a5805b213604020b2c5ad0299014e029814d18ee18143b98e6702b606cc180815b029a18042808bc30afa05a428e91171f32110c2f2871480b3459c02c40d587220f748744053829a014c15d815b036602d463b8311218d03063cd848080a7053406a804b02b6180442b8165180213c40d680530ae60304157907f096e0ee41fc40c1829a056c0b28c01018203e406a804b095e215c0d6805310d615cc36d8405077201a40c282d705a6056c42b86db0c0e0fbc20283b90886435403483ab0fc505a62b98c7e82cb05340ad81b310ae3004060804b18ba072c0b2879f1131059680f845712f6124c0e0886a82bf43f43a2415d82061ed20adc8550299055e251886a82a7085c3d7414d808e21e208ac0250956063c19f865d05aa16c404d8bfb00ae42dc6d68511148a07247b7403d8b4e057c01e40f79ada07a45ae40df8682215a057cbc11cb22a5c7e8409b804a05c204ccd6316c60d9c6b5408982de4342041c1b9150d01d60578f6280bf142c00a8213053e12e41db908a807b4194892403186ea215a017c31b11b5009604c80750a56017c01885f90bb617dc2fd8641010606cc012802f1236249c48f81f3128a15fc497803d126614f41c68597127a0c4447189010846) (ReplayFast.packedGroup 6 0x9cc137806109a612ac26187b30576120c70a810f032a000c2f185ff1f5a167408090411cea13e446191150d8e010a001c115052609cc1378fe700c2080406180590ab61674151857d0006040c0d185250476445466640c3822a0a4c13982d70cba0acc06181e90ff20704475857f222a040c66642bb82c6385408842b993aa2e84255818f05ae050479883bf1d26074215ac0b51c210ace11d88c309f6000a157d0b101d50aa610a882e853b00a40c18432853321f42b18878851b08ec1168874851708ec43e428184b235e213ccc85099e298a12fc2150991083e0ab8203041d09761b5885684b70d9c42b425986da215a127c37910ad00e601c8856807700ec42b424d86e6215a11ec38110ad08ee2b38856845b15b442b422986ee215a113c37f10ad088e1c1885684430e1c42b421d869a215a10ac44b10ad08462388418841f12344354207891e21aa101c3b110d507fe243886a83a70ecc43541b588fe21aa0d6c4b310d5069625a886a832b12144354111822221aa0c8c4a510d5060e250886a82e3127c435416189620ae2010c06d0041057e2d5851682bb00dc1d64153888a054a01ec03d0f99021e24c808682b705840ff415389320ea20a6c5ed03a5052605c873e8287117c88441318c5a083a051c0a302622f541108bd88263089c2794083810642b436541239132205c70c4109849e0cea051cc8d1796088c64c40798dde226202ac2d100be015400d8109014601e2087c10f10d504660b782288007000c481410d800640ca081c00317290406001890481f3000c41d40bb8006238a050c003110502760018828808f14c447e4029881e21aa001c14d0052012c050809d0006011c419911510ea15942b440a1814213f426d86050ee6399c2a181b3013a3d4489690d90fed029641f8142813b00a4050809d029a150c05284ab061a08b428785a705a60ff435290fb1f260432052c0a1013a0534300802909fa169c0d2844d01f2085432f842b01860fd204fd06503b22ecc890409d829a000c27480a08053028408184fd005216ac04f854311be004c0d9855d079a0e9c43580a50c0a1dcc7338f511132027444840a58142040c04f8543005213f446f855d1e8608f43ec8f52813f000c300857d0142267408140298006011c04f80290aca21d2014c101036e02ec04f80470c0200a43e980a511b6135414c8fb51d3d040627080bb813e004c052c1c702b5027e5e08003014a06dc05084fd0c0218143da87731cce027c15580b781722182052c0a109fa000c300854310461e8c04f81b31bea089482a409f802615f446f407390460a1c457405b850e212a029c5a9060e04c41fa400d8b56140c1038aa10b820a02001c14d0c0242e442b80530ade000c22a805b0176000c85c88570ade014c22a86090ee6399c05085a7014a06cc00683cd07cd003605085a7014a42e40298627035a00340618f91038a3d4c29d8202801b028400680032172215c2b7805308aa18243b98e670b4e02940d98503013e060c0c8825b00e608441f3409f8142140c2d380a52172215c0298003035a21ac08089e1001a27ac2b784550c121dcc39a803d016e3e4c04f853d14a20e6c08c80f516822ee457381e506f215847348bbf0246153208cc85908f5027e42b8aed0232019c04f41018ade115430480a102a602743e140b7a172014c05085a7014a06b400689eb0006215c2b781b31ea616cc29e809f00ce046442b805308aa137c16782c905ba379204fc601080a0c2a001c0a10b4e029428180b70a1e000c5508979013e271480a4003816e027c05085a7014a42e442b80530ade189c05b81950a1e052425487f9001a06b40b8823b057a1eac03681b510d6189c2608e890c0a04042218002829302842d380a52172014c05b80bb1ea614ec2d385030c4e12a40d6817113d6052410182a300b102ee4ce80a0816f42e442b856f014200f42d385030c020abc0ae80b710c62d9472583831af102de85c88570142169c0ae84430c020abc05280bb016e3d4c29e8606816f215c2b786050ee6399c2218601055e06cc0d08f9302be1d8c05b415f81423ac41f340bb90ae169c148823301761c5c4b2415da172215c2b7860100b70abc02d40bb8c4e0a4411f821c8143093405040af9ed61f0a052cd1d02b502860a680a5009602844308bc102ba114c43940a581422f04302877310b2407c3a240a18176097c0528bc10c0a1dcc733814d0142096474484c5101a02bc78a815f01721e8a12cc0a504be2f0430287731cce053412e886b04b2127413c90a51f66202a13cc1b7101a0aac7d9889084bb18b45e086050ee6399c24a901704b90286050814c84bf053404f80ba84bb1edc05787c2814b04840a6825910d6093412e8ba321720e6c052425d829a012c2d68bc10c0a1dcc73384ab0176056c0b88025036644b477e40a5978218143b98735014a09746ed4259829a18a42d680bb03a21ed2001c7711bbe1dcc39a80031ba2160c32740af9ea206cc057424d8026014a116c2d30f7a24c2084c4ad1eb103b608480ed1e1907a616b84b103d105467a0886a80071dc43958ddf0ee61cd4327800304d6194a001c40d1b4a39840018dd082871f0417f88a68217042c16b818700ae18d431986270c563dbc5228142821718d416b818702a218c40c386350c5218ac16b832500ae)) (q (ReplayFast.packedGroup 6 0xc42580a1003a07842ac86f90aea0aac372874d10fa028401c801b0c2e186c807830302da1fac85d8b1105e621ca01cc039014100760f280a1003a11b41cc83f10aea07ac19e8c86803b0014141801b003a00d60728398803b028400d861b0aee15d41f8911f0b7a25bc1b7400580ee30441138aff000a067c0f28c0a800b02840aa81ab0aee089c57f8077182202040f7821f0392007401a80051db61a147938e8680ef2bfc11381ef048200140aa880f00ee3a1c11381ef0482001410f8f82844f02840aa81ab180a15d41138c1115fe07848068c0a844f30140f58afe83df000c0508155035615dc1488c110b76071c0dd8c0483c7000c0dd85ba835702840aa81ab08ce0e640aa41ab9842000c611815b22060a5c0f18c1082ab02840aa8c230356306c0bf8afe82ab055460d41e383e22bfa0aac22715fd053e05080030789040e75680a081f302842ae9013045902be001844e813b000c8b7403b8b52040a00dc01b007500e62bb88788037028401c8b9900362adc0508039013a35e42bb8c3d0b7a11b46ba8d7712de3cd204ec0a1000600e42ae8761200e002c0f38d251ef21dec140401b814200e45cc801b1af20274803800b015e079c69240af8142000c01c8b9908da006c04e90070016188c2f38d790522410c1198f791af60b2c7bd852f106a355204ec0a10072006c6bc8b99195207b40f180af1a49006e00d803b80760ba4005403b814200e42368d75173207640e981db003230f4038835d1e69006e05080390aee16f480481c700760ed400d81990342067c6898003043e00e462b8b5f217a34947bc82411ef62f8c6aa8077003e3dfc3698e868077028401c846d1aea315c01a803716be357c5f180f9182e01dc408403980060a2400581ef02aa01c40358b5f013a359c48483eb1ae235ec1348ded1aaa053c85e803b007234944f98f07051e1a045028be2813b0d2404e415582aa07a41ad809c82ab07bc2de810a829f09fc0aa814f187a03746364289814207bc13f819f08d607540368071050312fc6bb41ef85d2002c05081ef087e0a048068d24850332a40f58b5e83df32a45af81ef05d235e4005857b0a8a027213fcd7516be05fc6af41838db2060a138c0e1087109ae168862b16e5060e0c18029030210c2115c019041343bc1048f8c83eb332c59784cf197d060623280a082a712b481f412985c6122a064c7c1000702841568002815f4034005400381420d2c43980af01920284205800303ea110c55684090e421cac094887c819309fc43040af84fe02dc06487b480070284064827f174e1d54780855d00060d2c42c88d50f9e23d406f82c080070284001875502a602ba0b1c0df057d054e1f181bb10f102be050827f098621640018f010aba1d5429581f50886236c0c081bb083a202c155855911c21d7436f872d0f26055c39986530c9e37446d2826b0c8d000e0508f010aba1d545d3827f0006216406481f5015e1f0c46d81bb037e144c20e880b0b3e23843ae81570db2058c21b8cad07de22442de822b175609c2057c0a104fe000c42c81f5088602e420487d3037606fc06f87a302a602bc64585b30e521f543748f250979081e6538ca504b62c820c3c5f3040d03260c380c882170d540bc40c98142196c16b810b06523f4c1a581850191042e050865b0216059213fc447014109d605081db000e17bc82c427384e609d4045822916f109d65c382271b5509ce5c98db3049e3732138c27116f22e1c1b08b8084e309c412782591b4509c66d5825b1b71097606690d6845f044477d42059e1202820f4c0a1206a1a220e9c1db03b201b456e41d18cde212a0e6cb0b08762d720e0c1c1039a2dac0bf8d8e839b0d8c12d8b6e8383362c5b484cf1b0d06b65ac8ca303d6347a07bce8d1e2631a2071c00b01ee218c78180e28347158c637419586ba0fc20c7cdb91b8e133c5c34163892608541548a470f0616cc1cd859f13ad057e0ad86c282bb2d846b0825b1ad1056e0368e5c8263080c2d4820f040e17bc13a4129843a10f208acd63049e2d8a087c6310bfa3bbc31a85eb0c3610c2086d0db033e4542071c0e3049a09745af40e385022d9202ac05516b609646ae405586c2093c5ae4049841a16ac168810d0be20a842cd80e30592043c02a80670092433c0e990ee821f17c414f85f305a21c24758815f052e019c0ae81c881c7083408685f102ea3b042d5859b0e4a24dc07180551ef23ac2086c20d0b56081450a8b0300d2105413f8eb10b3201561d780548207055c10183c08203354412d8d5281f32f8c62b8129182d030e00a829f1c6e068479d90ce8177088c58f40a3979a2bac26780a2813b357c5af825b1acd018603084ea80c73f2c21182e480c3233c70a404d802200540654043865e3aa2012c4f502620b7a001c2b500060d2c0864003816a197425589d5031e0b5c08a8141000613b40ad80430c663d2c1dc8063045e09c401281cc808702d4001865d031e12ac4ea84ed077e0742001c0b513aa013405a818f09560b5c0a082b50006010c07a811500c2074408a859f013a19740f4409d813a06b414a80ba813b0404215809d08ea03e2030c6271e9629f434782e70512161c08040438572134c7564003816a0ae42698ead031e0b5c05a84ab0282275415c8115031e197416b83250526058c7f38d1103a2) (ReplayFast.packedGroup 6 0x38545f582150615051e1f8808f012a001409a81b500d20b6c0e0814705e20ba40dc80a3038e425453184cf06c62c92051d0651cf2028a0a3c2db0be606d400a801111d601ac03380690032071c06682bf20ca0c2416691210c7e192c05489cd221e43aa066c06b00d214fc85585c881330d8c0bf8b4e80132d3469984cf1a6d001609a8015048a00e4035806700d2006416d89ff019a0264042835501a6066409280cf016a1a9c1568147000a12fc00441998c7e09fc087818f832a1fa209ac015002223ac1228019050218c412e8245050218fc033863b04d2005400888eb00d601a400c8355097e435c79c87ad05ee41940878195222a1f440fa81f1165900e600c806b06aa00e2072c03104462de201cc09307e100d60c7800980122e041b48b8c8013088c12c8dbc800b006c00280e101ca051c004401d92ba0fc2004c01b000a039400e80050036039400483f1068606642a28035026a00e201acb7519f200d40f282431a6900e601c88d50012006c00280e5068606640da80df10dd00e6004801b000a03941a1813510c2002400d800501ca0d0c2ae8445170a0fc46d4801d03321514434824300710666004834302ab16b42bd401d80120d0c00e8135803609941f88893095a10c40a985f3005215140b986d9063a008e4348dab02fe2e1a00ec009000a0fc400e802300ba2a0c74a8cc306b1008e0048023046604d46d48d8905ce11141854135846604846ca817f16d9048617380df05e100e60bf87fd02a9008e002801b0012224c1a1826507e215ec29b814b0046330c47b832a806b2dd41d18cf88047047400ec009003601fc13f834280130024002801d006a008c586403581ae006a011c239004600d401b83e9170d00d600d81ab006900de25690f306b9008e5c2843b16f900760e88039000a00240118b39056200745a881df165200dc4f385bd2012071c80183b5033206845ba8121026a2d142128af2804700140118009063a06ac26b8b8b032a0c6c0e8832d1d2e06f443f41d180720014004801b16720a440708b1703a20e641198b6d1126006c13281ab063a135c1778b8b0a662df4109835c83a308cc5b68b5105fa066a0aac01b198e05646624039800a002400e801b223e224c594803903a22d440f68b8904ca06ac0aa41d18072007488f826f201a41940e882a88073007401c900d03560914137911f20ca0b5c0e8c63b0c7e065418f82528007000c0e8405b8006016a07bc00301ed038e00180e28347000c0d1410f80061bca050c10f014101260018048828f051c0504073800601ca052c0030149030600180c0869f000c40d434d87fe02821a5c00309a10d1e21a80a0868b0f2c050418d831a02821a0c3c901410cfe21f80a08673112405040bf817e028219ac3350141017602e80a085870b0c05040d18006034219bc0031e250cce59f80a0819f000c067432d80061052032c06501410ca60018808864b207c0504321909e028218fc0030d8901ee001807a8487000c121431d80061dea18dc0031ef10c6642680a0862b000c3af431180063c0a187c00308e5046e001811a8227000c089430d800637b2185c0030f350c260018f66860f000c4a6430580061392181cbc501410c067cb80a085ff000c72542fb80061c2a17bc7ff01410bce001876485e3000c63742ef800620d2174c0030fb50b9e001883e85cb000c82142dfa12e028216ec0031f890b6e001872485af1b8c05042d590e20282169c8cd01410b3e34880a08593309c05042bfa0fa028215ed06b01410aee6d080a08573000c2e242b580063d7a159ca7f01410ab600189b08553246405042a38eee0282150c62501410a5e48a80a0852b000c3b5429380060b6a148c46d01410a3e23580a08513381405042818c3a028213fc617014109a632c80a084cb184c05042578c220282125c60b014109162fe80a08473118405042378006229a11ac0030f7508ce00182f0832f000c0cb422780060a5a10fc00305dd07ee00182f683df000c45841eb800622ba0dac571014106ae2ba80a0833f000c422419b8006212a0cac0030521064e2bb80a082b3186c050413f8c3e028209ec6230141049631080a0814f000c45540818c2a028203fc619014101d622e80a08083000c44440398142007488f8b2916a207b45c4857503c6064c050857503ba092c7ef88f6803b02842bb801c804700d400d401f8006209a004c0090142007623683988013007400280390142000c2ba85770036185c309861b0012035c070815919b233fc6198c630ef60a4403f801f02d23b7c04080231d0e19e47878041002e10ec1ae8cfa8083028403f801b0c2e002402088f7027a04fc12280748083028410f85750036186c5e880410242330c0ca401f80063364148821f00fe002405381250486090411f807517a212b400f90031d0e048456b4125800617cc66c8291043e01fc3bd8f79001202040118e870cee19e43678f0f024a33440cf819b0f424474158870903f63e9c1328d02824b087c11b8239046a2f4403a80410242049462990cf0369067e67985f3043e33447c6819b1efe314c2418d0082b302842ba85770036184c004900d223e077449081591766076c64d8c3718ca351c12b802318e63a1c33b89f31a7e0ce46a14155867a10bc0ac4081990e403464d407780060a440e38c9a8073))) (q (q (ReplayFast.packedGroup 6 0xc440bc404d83b2013404240738022218c3f48257097500be035807300fa00bc42c8861051a02460b18878811f05bc0a4402f80fa01cc2bd8861005e0a3406f8d64810b01ac0ed830501d101f6148801080e70044148801100d601cc0408879045a06ec03e8caf016a03a42de8337060e042a039c24500d604fc2ae81ab00e621e403ec85902c62182039c32710c101ae1478010808735946ae824d16b500ce0808b588023004402180730542064c0e38033071601ac051911501321fa465381d3087630b2039c04300d600cc008807d00e6064c1c581c7222a329c21d8c2d016232b2039c033051204f431f85e7010a0d24047800b00e60f7c05789bb2222059c061407380d6028c00883db00e634a2047c07d010a10ec05180a8810b04f42f382890c7e18ec0518011010a01cc04781db03b22ecc19e89c302b6148c6c881a31ad9023e0358862810b01ac0518d23067a218a035c011032900ce051801b010a00440ca80330542064c0e388790376324c0cd8037850e1faa019c339006600440e3819510f206ec6568c9302b6023c03981db1f9900ce0088195067a00cc1ae8e750fd100ce1f4833d00220654019819310c500ce00881c7222a32b2008c011008600dc019806f063a034c3f4886303264022019c06b006e0044051809100660c6c17280d3002e0d7404b800b1a1204ac1774097814600dc02180330636034c00b835d001e005482382b505ca02440358011048608fc0e48097032602fa019c09100d600dc021801101461fa4062886306ba064c019900907e6172a019c00b027600cc177409180d600dc55b86a30086004416882c70be6179c055813d01a603cc0c9831b02d21fa2035c037156e0c3416d8585046609dc16540378086028c0088037061a007c00588d1018a0d740e681e51e6d00de02180a3012201ac01b835d01960a841c580ef0206330a065c09101464114065831b208e195414a40cb8122028c035835d00860044062c8630fd2064c2de406b8122010c035806f07ba031458880ea818b0fa415d40918022002c04880cb1afa03140e640cb819601bc03580c307ca033436c80eb045e04440c8818681d7065c82340cb8186032c066c2690135032e0488011001601f40e682eb018b079469440918022010c061800b06360c7404883a51f1a179c092826900fa12fc0e6813d03c2064c65682410189024618d8091208d031618e831b074a3e342f3829f024a0ca436481c88187000c61d8d530876355a05fc13905de356204bc15b1c2a09a4190817102f5010e0518085003644640214011817e41940618011048a0c64092837b22a1004605f80c303b22ecc803833d2076074c0088eb30456025c04c80c5035a0bbc2da887e818b10ec62140c386360c747d840bfa0ca098c1228319024a18ec31f86950219010e021815c8147091414b81ab024a09a40514045a27a15ea019c00b008a00cc2998f4c8153076c0ad81d3187d028e05480a300fa446402140a980fa0914092863b0c7a021400d80d50085025e5ae82f51a4501f604b8245052e04940d5863b0c7a02a403e801b01aa057203ec297035601f446885451ad102a604b829703560c44051c0850035026646890071a4d025e6be910302b6089c0478d81012e345405180a91ae602642c3887e8153440c1f2815f17f1028e6be910302b6089c0478d810db207ac2da81ef040602662d48599012f0774468409584d213aa047c15b15190216042803104462d6a042cd61049e2d8203ec36904b22d82033c27b03f5010e0218b5d02fe3572021c363099e2d6a01cc0430072088c1b48b6a80872db46c684cf1b2900e65b782591b1d00d6197821511a90026004809900860632002c08f000a15ec0478005002a004451b803502aa149a01ac005006a023c035801906ae0fc404a851f023a01f416d8019002200d487781a1002a019c5ed910f011e18ac01c82cd139a028c042407d800a023c28f80150022068451b8069012e0014035801906ae0fc4047851f006a025408e80bf21d600e4054807c817f192c06181568153019c051c265208d01f6035801900fa004401a81a121ca07fc16d82cc812b44f40088015146e01ac03380690c7618f431f82690496149c8758e370b96439410d81cb0151023e0028019067500d6002803500d601a41a180951cfa00641ab8067002a034c0ed80cd097e31141a788188087096c05f403580ce01ac00c800506ae033402184bf0069010e05180cd011e02540088015003201ac0338069043e27fc00283570072034c25f80f101d6099413f80b5018a216406581fd02ca12c409b81230262070417382e9069e1f140218287061d048e00a806701a601a40ed801900d6087c4ff8211010a1a9a062d13d0f4e0314149411788020b7a066c2690072100485d40a38af6001600280a3035216a400a801111d601ac0348019022d028e00285b1026a06d40e380050b5216c403480cd043204d416e82db002a004447581b10a8a0fc4034808f01460ba40e040cd826a001416d8649002a0044475806b003243bc16281a7019a0b2208bc5c9059103360da8019002208240e380cc800b01ac00c83550009033e7c38122800b001409a8245007201ac0338069002a00441f88095011e051c1dd863f0c960b6416881251e72045c10f80cf0382032c01482fb00c2) (ReplayFast.packedGroup 6 0x71c0ca802300ed00f6430887901be169428c874d0f6a12743b640358aba1e74430849d004f0894048402381760c02010c007001605640d5800107e2151413f8165032a06d4122806902060614109895d00460394531400d800e002c0ac84ad04e10006003800b035609fc00080a1002200340b28336801b001c00080e113f500060038093001606ac13f8245001a0f740eb802102ee08cc00082008043001c0058e6d035606d40ac8021004e071c88a8c9d02fe2c7a013c0070042002c73681b5038e009c8898c96804f001c00581b50042071c73681bb192d00860648007001606ac13f8159029e037c4888020801b001c070800b035624440da827f02b2003419b84a9004e05dc11981c102420bec17380b91839009e003800b0356244413f81590aba39b4004814f0192037c010c32f1b5d0036003800b0356024c48881b504fe05640c48405030a0c340e08121006a36ba005c00701ce0914140863f04d2002c0068295060e0c1401080490b92009c01e40499d62083484689ee807b0914140826900160064010800d060a0c1c31885c9029a15541a58093073205ca013c2450091008612282810c760814010800d046609141408269052a002c00c88148043001c122828104d200341828307052a0384005863d05f60084013801915f602e443080131479009e122828104d20c2c31d863d15823e6c0e1803d10a6009a010c2450b920084024cac109f62fd2010c24505020bec31e80190aa62bec28280b6801b001c0058245050218fc07080db04d218f4876817d00920c7400f82b5200209b4010800d0be2141427d8f8d10b2013409980d1036620e41338e18809b051402880b28093002c02b8048804f01540134049800e05f412282810c7a036c070863f21da002c31d825120ca012405e8505000e0914140863f0c76002c12a826904a2419431e80e103ee06cc0a289f7009a03b402980c080ab1114173405380a60b9c40a4053888a009a026c007048a0a0431d800b0c7a036c07090ed04d20f0a024c2450a060bb2005c01100920e640248245050209a40b683ef009a0c1485c81c7032a0914140826910b218ec598906504fa002c89280cf0462138c26686f9088a0292026c3ef00920914140826910b218fc31d816d072e3bac836804d20ca152472b908d1592033c11884ca809b0914140863b1dd6071c0ca8b308093091414082690c62012482f832307c20f7413a8554809309141408269032a012402680c910e61114029822901162dda029c00705020d1c1278db0809b0654024886110e611146e481f117090126024804d1a8a08845a8404d844608f45ab404996a635040458d4a8087111421340339602304c0f28c0c805f1434133802f0f6a066c2cf81bb006620e417186730b723a440b6816f03ee03d407d88730406055c107828f022e166409881a5107900ce2868267005e1ed4313819b0b3e0124168820d00be218403290db0e4621cc1418088805f066c02b816110723ac418d801f1d2e041c029402b8fd6099c08d8838803b129c24b8269045a25ac2cf8105025220e200dc0df002a0b0200bc28f04d20074273400580260604002910880230b3c3f5801103361ed40b78f750dfe004c3a3825e8023066c00387eb036e06040ca828710e609a4214883902862f24009862b053e005400b8011068a054c0044011800e09940c084ad032a071c2bd80110a0a016200bca9300f500562ae828b048a0cca008cc9f060242c419a802a801f001c1f881590729002e31f863b224a04340e54007801600441488015009a003c0088291002a005c2bd802f04ae002c18a8007051e3a3479c80d30156016428e87e8802f002c0088291002a0134003828f01c500560038011051e0a441228015002e15542ab850316fe0c5a00bc00b002203641228015027e18f455b80dd0c7e05043188291051e01540358e1f04e50056008800b051e0a4400a8e1f01a63a3408a801a802b1a8c0088007052207a4147800b015602b480481f30109003e008829102f1001e005800704f60ae2003c011051e0a44005806f048a003c29c85450d46001c79c8e8d02f1001e003805900da0982007c06f048a004400580dd01b20a3c1488ab7027e18f431f8141001e387c07b8272801f002c008806f048a04fc31f863103020a4400a800f002e02ac0568ffb02d6016427d8043024200ca037c1d3001501ae00b80ab015a25740f9827280ab002c00880d91286005c07b404d86b20d6c00b806f01a500be008828f063a0c4402a40198c7e18ec832810d04de3d84087400b80fa066c005802f00d60134832807106220c8c78681e903aa39e400c8943222a081a038c04d00e201a45888195222a00dc6494071867e012c87d8f3c809b07a402680691622063a034cb11038d013600883110d461fa40e3886301020592005c011052200bc03580110016061404f80811776038c43182e1063a0d5a005c02f00d6002c0ed81d900d201c400c840506ae05e2005c4b10d460044005816500ae012c2d880811776038c2de91488017002c11980110886065409d84ef10c61fa417481551cea379c02d818d1a46096c690402f8022060401781e9009a01ac017807d062a01cc0748337060e015600d835b00a901ce0088cc306b2038c12b8097029605e428d831100e5025e80180858fd2)) (q (ReplayFast.packedGroup 6 0xb84008887304d20a3c254834505aa233c0bb82a310fa0a2c10e82330006364a009c04b10f1003e002801b002608b400e82d3003202bc14881bb001e08dc05384451991003e00280130036007400c8233056208b416988590a1a003c283886110e600ac043401d8a1a0a6200cc0050036004c11682910a1a003c16182d310b2007c0dd8c951966007400c80c900c6111478e401f8036004c11682d3063a0c6c25f801b001e06ec65a401d992a079c641400f8336006c28682e3001e1694015400f800a004c00d850d05320914199800f10e5006e294887880270074001801304d2026c00d8013032a0ccc122828f16620c9419e8032803b006c0098333048a008c00f801c80470ccc2f18245196e008c0dd8c8f20ca40ec0ba80471b39008e0ca8cb703c634c200ed0c10f1d006e0098269051e16b415940138026066c00d8879200a012c0e587eb225a000c45c401b800a004c42c841d037e21fc08987ea802721cc008c00510c2066c04787b4801b2184002c4ad001a00140bb8010801b004c0c080050072006c256800d098610c42f585f300521b6410a8b8d1b5e093c12d8dc7041636f2006c005001a0c2c2538075006a004c01880b508623004203802905f6171c011805d00220bc400e8040804700341858035004e00ec0028075094e004c0188095005a008c218802900c201b415680c71baa300418981db0d4e092415e8045052500ee006830b00ea001414085e5153500d6009800d061600d40058302806b002c0008011033a15ea018c075094e00c404a400d8026003401a8181000a00e625682810bca10c201ac233002e006c25684310bd617cc10581c080630abc7ff402d80ea001419a84111535003600682330302000400981530071003601388990466106c0c181810062003462d80fb01fa03fc3298d9918ea365c3c98e67056e0be40168c91127d0036256802701ea23640064031804e054414e80f5016a0032013c005213900368448078800b004c0028021001a0d0a002c63b002218f40108269001a03545498bc9000a006420283e10aaa0422012c0070b66009443e819b10f220e412281bb0b7240bc339842903ee00dc893887f04ce28bc70c80f9024e216416787b4804b001c2d9887d10f200040dd8025045a009c018887f210e3e8424887510dd20aac05a8035007621840c0826b004228f201dc495093a091c3da403590f206ec0ca81c700221fac430885900b610841478c9c806321e411681bb048a3c942818195038e00443f5855310c2016c0df830101be10847e04027a0ca009c5ff887e804f073c0dd808d0cd6016c14d87eb1606019c7c64025848a21e414881ab050218ec01290650032449400887eb069a218482e87b4804b06ac1228291050218f416988730682140c2828267001f021c43040078062001c0c988790b6a21fc0cd800f0b6606ec0048839004a1fac0ca81c700b63d3c08f40259d6616ac168820d004e3a5a004c1bb11d210a40178036800f003c0048031002e16d429585b3004a066c43f8bc309fa169c0038279003e065417f8e970cde00e2012c94b0061003e2958031004a16cc2da800f0af500962d9852b0b6a00c4007855d071621fc43c81bb00761fac0088195038e016c1d0802510c210841804009806215742da852b0b6600240078035071621fc43c819b0376062c3f5803b9d660a9c430803b005e125428940358b6614ac2da80310012252c007c193080621fa004c00f036616d4004854310fd002600785b5007a003c0d9852b0b6600d40cf91151d6600240ec8233108e010a01ac1bb001f00c401f8035032621e427a85b510fe005c2ae85b3001e012425684311f52375475981c68093066c1fe885901061fac0178e1a806b16cc29585b50062001e00b855d033615ec43f851d1ea607dc04e81a1006a001c0e18036807f00c42ae85b50a5616cc0248193033621fc43c818b0fd63acc0ec803e809314ac2bd887f178600fa021cb6b0a662cd201fcb1b0a662c9a01ec1bb10ed00ce0e3911503e900c60188033047600f4430887901be06ec7f28e5b100202e43a7875110721ed439386e9035e0a9413485d310b2010c439403d8b6a00f2019c5b5006600f64ce887e806b06cc0e285b9066100ce43c8563064a00c442c83a10fd600bc4b54031802216d443f85b31d6606048844027803e436a004ce4f1d2e2884106832d0be22c0a003c009000d008e06b8006804309fc003401b84ca001a00bc159000d003603f8006801703840034001800e000400581ab02b2003445d88930062221a006c00b001a008401a8027095200040d5824502da006c2d883c1042e005a00dc007036a21840d5827f02b2157488a801b029e008a00dc0df097a1b94373874d0e4e145428c85cf0c5a10b400d886d0ce608d2013c007004200d40068001001605b414a830701c20bcc0138861000e0564122803d088a0fc42a28813006602e417d403d8b62216444c87cf1c6602e409686e702ae1acc1e0812f042e080c01f88bc806b003400581ab036a157401a8859052a0c1c182802705a20124430803d0fa640ac4b5403d81720242013c00b10b206ac0da855d007a218401387a2807b002c000800710b206d40d5827f02b2157443091150046053c06f8e02806b001c00581ab001a06d413f855d0136445401e80348047) (q (ReplayFast.packedGroup 3 0x2c61240118022004c3da4011800a1fac0db886101720042009c19b006e001c0cd8f5b0012004c837866e801321e4004800c802700840004009802602e43da80010042066c00481af1071004e0dd80118ab21e4c003864e801f06ac000c00510c2004c0078011000214342de8873051e0ccc12283250675004e0088001005e021a008c005001e071c0ca819b10c21fac14380110f6a278405c849d182a046443991690029004600781c70b5a06cc0cd87eb050e10a441c899d069900060cd8005002621e40278ac110c216c400781b3002205b4000800b0ce607643da883901720b4457d8065052900460098879001e) (ReplayFast.packedGroup 2 0x2003c0014001800a00040da8003800621f2002c879001a00042ae80df050a1e4c012864e8007066c00880030012012c3da4003800a000400b8861017200442958009000e000c1e7800b019a21ca001c007000607e441c400b800a21840b7844518fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31490 : (runProg 6 (evenMask 217) (s31490,get4 s31490 0) p31490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h47 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u26 := (R (R (R (R (R Z5324 u27 27) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31490 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5256,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1049 u5 5),(R Z6370 u98 98),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u102 Z2071 102),Z7077,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3071⟩,⟨⟨(R u7 Z340 7),(R (R Z5504 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R Z6550 u28 28),Z1177,Z1177⟩,⟨Z2332,(R Z7491 u28 28),Z2332,Z2332⟩,Z3372⟩,⟨⟨(R Z620 u5 5),(R (R Z5860 u56 56) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6744 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7624 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨Z788,Z6128,Z788,Z788⟩,⟨Z1835,(R (R Z6866 u47 47) u68 68),Z1835,Z1835⟩,⟨Z2719,(R Z7765 u28 28),Z2719,Z2719⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5303,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z6416,Z1077,Z1077⟩,⟨Z2149,(R Z7164 u47 47),Z2149,Z2149⟩,Z3120⟩,⟨⟨(R u65 Z415 65),(R (R Z5578 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z6604 u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2380 126),Z7520,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨Z652,(R Z5984 u68 68),Z652,Z652⟩,⟨Z1654,(R (R Z6796 u28 28) u68 68),Z1654,Z1654⟩,⟨(R Z2607 u98 98),(R (R Z7689 u28 28) u98 98),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3707⟩,⟨⟨(R u65 Z843 65),Z6190,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6890,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R u62 Z2777 62),(R Z7799 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4929⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5435 u27 27) u91 91),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1114,(R Z6462 u98 98),Z1114,Z1114⟩,⟨(R (R u43 Z2213 43) u59 59),(R Z7255 u28 28),(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,(R u126 Z3204 126)⟩,⟨⟨Z473,Z5691,Z473,Z473⟩,⟨Z1487,Z6652,Z1487,Z1487⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7554 u47 47),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3498⟩,⟨⟨Z701,(R (R Z6018 u47 47) u68 68),Z701,Z701⟩,⟨Z1726,(R Z6818 u68 68),Z1726,Z1726⟩,⟨Z2647,Z7723,Z2647,Z2647⟩,Z3760⟩,⟨⟨Z897,(R Z6254 u28 28),Z897,Z897⟩,⟨(R u102 (R Z1971 u98 98) 102),Z6935,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨Z2864,Z7829,Z2864,Z2864⟩,Z5014⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z6508,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2282,(R Z7413 u28 28),Z2282,Z2282⟩,Z3317⟩,⟨⟨(R u76 Z584 76),(R (R Z5783 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1556,Z6710,Z1556,Z1556⟩,⟨Z2497,(R Z7588 u28 28),Z2497,Z2497⟩,Z3564⟩,⟨⟨(R u71 Z745 71),Z6056,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R (R Z6844 u28 28) u68 68),Z1819,Z1819⟩,⟨Z2669,(R (R Z7744 u28 28) u98 98),Z2669,Z2669⟩,Z3824⟩,⟨⟨(R u20 Z973 20),Z6316,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2013 71),(R Z6994 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2954 121),(R (R Z5214 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5272,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,Z6384,Z1054,Z1054⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7097 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z5518 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z6562 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2342,Z7497,Z2342,Z2342⟩,Z3378⟩,⟨⟨Z628,(R Z5956 u68 68),Z628,Z628⟩,⟨Z1637,(R Z6753 u68 68),Z1637,Z1637⟩,⟨(R u121 Z2550 121),(R Z7630 u47 47),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩,⟨⟨(R u76 Z797 76),Z6144,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1849,(R Z6876 u68 68),Z1849,Z1849⟩,⟨Z2738,(R Z7771 u98 98),Z2738,Z2738⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5310 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1089,Z6424,Z1089,Z1089⟩,⟨(R Z2159 u58 58),Z7202,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5629 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z6620 u47 47) u98 98),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7526 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3443⟩,⟨⟨Z657,(R (R Z5992 u28 28) u68 68),Z657,Z657⟩,⟨Z1658,(R Z6801 u68 68),Z1658,Z1658⟩,⟨(R Z2612 u98 98),(R (R Z7694 u28 28) u47 47),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3715⟩,⟨⟨(R u65 Z851 65),Z6208,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1899 102),Z6894,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7808 u98 98),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R (R Z4954 u27 27) u91 91)⟩⟩,⟨⟨⟨Z285,(R (R Z5439 u27 27) u91 91),Z285,Z285⟩,⟨Z1121,Z6476,Z1121,Z1121⟩,⟨(R u43 Z2245 43),Z7296,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3208 126)⟩,⟨⟨Z484,(R (R Z5705 u56 56) u120 120),Z484,Z484⟩,⟨Z1497,Z6672,Z1497,Z1497⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7561 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3505⟩,⟨⟨Z705,(R Z6026 u68 68),Z705,Z705⟩,⟨Z1765,(R (R Z6829 u28 28) u68 68),Z1765,Z1765⟩,⟨Z2655,(R Z7727 u47 47),Z2655,Z2655⟩,Z3776⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6268,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6941,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7844,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5484 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z6518,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2286 76),(R (R Z7445 u28 28) u98 98),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3321⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5821,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1574 u27 27),(R Z6716 u68 68),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2502,(R Z7592 u28 28),Z2502,Z2502⟩,Z3570⟩,⟨⟨(R u71 Z751 71),Z6068,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R (R Z6848 u68 68) u98 98),Z1823,Z1823⟩,⟨Z2680,(R Z7750 u28 28),Z2680,Z2680⟩,Z3835⟩,⟨⟨(R u20 Z980 20),Z6332,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2021 71),(R Z7000 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2958 121),(R (R Z5218 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5286,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,Z6394,Z1064,Z1064⟩,⟨(R u121 Z2117 121),Z7123,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3105⟩,⟨⟨(R u71 Z368 71),(R (R Z5548 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6580,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2348,(R Z7509 u47 47),Z2348,Z2348⟩,Z3385⟩,⟨⟨Z635,(R Z5968 u68 68),Z635,Z635⟩,⟨Z1641,(R Z6764 u68 68),Z1641,Z1641⟩,⟨(R Z2581 u58 58),(R Z7645 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3661⟩,⟨⟨(R u76 Z801 76),Z6162,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1865 u98 98),(R Z6880 u68 68),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2761,(R Z7779 u47 47),Z2761,Z2761⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5424 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R Z6440 u47 47),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2183 u98 98),(R Z7217 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5647 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6634,Z1447,Z1447⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7530 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3454⟩,⟨⟨Z679,(R (R Z6000 u68 68) u98 98),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z6807 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z7703,Z2623,Z2623⟩,Z3729⟩,⟨⟨Z859,(R Z6224 u47 47),Z859,Z859⟩,⟨(R u102 Z1905 102),(R Z6898 u47 47),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7813 u98 98),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R Z4960 u27 27) u91 91)⟩⟩,⟨⟨⟨Z290,(R (R Z5446 u27 27) u91 91),Z290,Z290⟩,⟨Z1126,Z6488,Z1126,Z1126⟩,⟨Z2253,(R Z7322 u28 28),Z2253,Z2253⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5766,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u126 Z1535 126),Z6686,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2484,Z7573,Z2484,Z2484⟩,Z3519⟩,⟨⟨(R u7 Z716 7),Z6036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R Z6834 u68 68),Z1794,Z1794⟩,⟨Z2660,(R (R Z7733 u28 28) u98 98),Z2660,Z2660⟩,Z3783⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6286,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1984 7),Z6966,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2946 57),Z5040⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5490 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z6528,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,(R Z7451 u28 28),Z2295,Z2295⟩,Z3328⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5832 u56 56) u120 120),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z6721 u28 28) u68 68),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2506,(R Z7596 u28 28),Z2506,Z2506⟩,Z3596⟩,⟨⟨(R Z779 u12 12),Z6086,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1827,(R Z6854 u68 68),Z1827,Z1827⟩,⟨Z2694,(R Z7754 u28 28),Z2694,Z2694⟩,Z3858⟩,⟨⟨(R u20 Z989 20),Z6350,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2052 u38 38),Z7057,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2962 121),Z5227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5295 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u69 69),Z6406,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2131 u107 107),(R Z7135 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3116⟩,⟨⟨Z387,(R (R Z5569 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1234 u84 84) u120 120),Z6594,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2360 62),Z7515,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3412⟩,⟨⟨(R Z647 u69 69),(R Z5976 u68 68),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1649,(R (R Z6790 u47 47) u68 68),Z1649,Z1649⟩,⟨(R Z2586 u58 58),Z7676,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3689⟩,⟨⟨Z811,Z6176,Z811,Z811⟩,⟨(R (R Z1870 u68 68) u98 98),Z6886,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2769,(R Z7791 u47 47),Z2769,Z2769⟩,Z3885⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1106,Z6450,Z1106,Z1106⟩,⟨(R Z2188 u98 98),(R Z7245 u47 47),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u26 Z459 26),Z5670,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6642 u47 47),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R Z7541 u98 98),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3470⟩,⟨⟨Z689,(R Z6010 u68 68),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z6813 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z7714,Z2643,Z2643⟩,Z3739⟩,⟨⟨(R u20 Z877 20),Z6240,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1954 102),(R Z6924 u98 98),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2839 63),(R Z7824 u47 47),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4987⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5465 u27 27) u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1132 7),Z6500,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2268 u12 12),(R Z7360 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z576 76),Z5774,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),Z6694,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2489,Z7583,Z2489,Z2489⟩,Z3531⟩,⟨⟨(R u71 Z736 71),Z6048,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z6839 u28 28) u68 68),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2664,(R (R Z7738 u28 28) u47 47),Z2664,Z2664⟩,Z3806⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6304,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1996 7),Z6985,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2950 121),(R (R Z5208 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z6538 u28 28) u98 98),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z7483 u47 47),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3352⟩,⟨⟨Z606,(R (R Z5844 u56 56) u120 120),Z606,Z606⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6733 u68 68),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),(R Z7607 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R Z783 u12 12),Z6108,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1831,(R (R (R Z6860 u47 47) u68 68) u98 98),Z1831,Z1831⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7761 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3863⟩,⟨⟨Z1032,Z6358,Z1032,Z1032⟩,⟨(R u102 Z2058 102),Z7069,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u126 (R u121 Z2996 121) 126),Z5239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5269,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1050,Z6374,Z1050,Z1050⟩,⟨Z2074,(R Z7079 u47 47),Z2074,Z2074⟩,(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z6552 u28 28),Z1182,Z1182⟩,⟨Z2334,Z7492,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R Z621 u5 5),(R (R Z5866 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6746 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z7626,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3633⟩,⟨⟨(R u76 Z790 76),(R Z6130 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1836,(R Z6867 u68 68),Z1836,Z1836⟩,⟨Z2722,(R (R Z7766 u28 28) u47 47),Z2722,Z2722⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5304 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z6418 u98 98),Z1079,Z1079⟩,⟨Z2151,Z7165,Z2151,Z2151⟩,Z3121⟩,⟨⟨(R u65 Z418 65),(R (R Z5581 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6610 u98 98),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7522 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3427⟩,⟨⟨Z653,(R Z5986 u68 68),Z653,Z653⟩,⟨Z1655,(R Z6797 u68 68),Z1655,Z1655⟩,⟨Z2608,(R Z7690 u28 28),Z2608,Z2608⟩,Z3708⟩,⟨⟨(R u65 Z845 65),Z6192,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z6891 u28 28),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨(R u62 Z2781 62),(R (R Z7800 u47 47) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5436 u27 27) u91 91),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1115,Z6466,Z1115,Z1115⟩,⟨Z2242,(R Z7256 u28 28),Z2242,Z2242⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z477 76),(R (R Z5695 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1490,Z6656,Z1490,Z1490⟩,⟨Z2454,Z7555,Z2454,Z2454⟩,Z3500⟩,⟨⟨Z702,(R (R Z6020 u47 47) u68 68),Z702,Z702⟩,⟨Z1732,(R (R Z6819 u28 28) u68 68),Z1732,Z1732⟩,⟨Z2648,(R Z7724 u47 47),Z2648,Z2648⟩,Z3762⟩,⟨⟨Z909,(R Z6256 u28 28),Z909,Z909⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z6936 u28 28),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7831 u47 47),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5471 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z6512,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2283 76),Z7418,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3318⟩,⟨⟨(R u76 Z585 76),(R (R Z5786 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 Z1557 63),Z6712,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2498,(R (R Z7589 u28 28) u98 98),Z2498,Z2498⟩,Z3566⟩,⟨⟨(R u71 Z746 71),Z6058,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,(R (R (R Z6845 u28 28) u47 47) u68 68),Z1820,Z1820⟩,⟨(R u20 Z2670 20),(R (R (R Z7745 u28 28) u47 47) u98 98),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3825⟩,⟨⟨(R u20 Z974 20),(R Z6320 u98 98),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2016 71),(R Z6996 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2955 121),(R (R Z5215 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5274 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,Z6386,Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z7102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3102⟩,⟨⟨(R u71 Z362 71),Z5527,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z6566 u28 28),Z1210,Z1210⟩,⟨Z2344,Z7499,Z2344,Z2344⟩,Z3380⟩,⟨⟨Z629,(R Z5960 u68 68),Z629,Z629⟩,⟨Z1638,(R (R Z6754 u28 28) u68 68),Z1638,Z1638⟩,⟨(R u121 Z2551 121),Z7636,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩,⟨⟨Z798,Z6148,Z798,Z798⟩,⟨Z1850,(R Z6877 u68 68),Z1850,Z1850⟩,⟨(R Z2740 u61 61),(R Z7772 u98 98),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5418 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1092,Z6428,Z1092,Z1092⟩,⟨(R Z2160 u58 58),Z7204,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5635 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6622 u98 98),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),(R Z7527 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩,⟨⟨Z663,(R Z5994 u68 68),Z663,Z663⟩,⟨Z1659,(R Z6802 u68 68),Z1659,Z1659⟩,⟨Z2613,(R Z7695 u28 28),Z2613,Z2613⟩,Z3716⟩,⟨⟨(R u65 Z853 65),Z6212,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1900 102),Z6895,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2807 126),(R (R Z7809 u47 47) u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4956 u27 27) u91 91)⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120),Z287,Z287⟩,⟨Z1123,(R Z6482 u47 47),Z1123,Z1123⟩,⟨(R u43 Z2247 43),(R Z7299 u98 98),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z491 u90 90),Z5761,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1498,(R Z6680 u47 47),Z1498,Z1498⟩,⟨(R (R Z2478 u47 47) u64 64),Z7562,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3509⟩,⟨⟨(R u7 Z707 7),(R Z6028 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u43 Z1767 43),(R Z6830 u68 68),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2656,Z7728,Z2656,Z2656⟩,Z3778⟩,⟨⟨(R Z915 u90 90),Z6272,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6952,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7845,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z5034⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z6522 u47 47),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),(R Z7446 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3324⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5824,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1581,(R Z6717 u68 68),Z1581,Z1581⟩,⟨Z2503,(R Z7593 u28 28),Z2503,Z2503⟩,Z3589⟩,⟨⟨Z754,Z6076,Z754,Z754⟩,⟨Z1824,(R Z6849 u68 68),Z1824,Z1824⟩,⟨(R u20 Z2681 20),(R (R Z7751 u28 28) u47 47),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3837⟩,⟨⟨(R u20 Z982 20),(R Z6340 u47 47),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2022 71),(R Z7031 u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2959 121),(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5287,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,Z6398,Z1067,Z1067⟩,⟨(R u121 Z2119 121),Z7124,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3106⟩,⟨⟨(R u71 Z369 71),Z5561,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6584,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),(R Z7512 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3386⟩,⟨⟨Z641,(R Z5970 u68 68),Z641,Z641⟩,⟨Z1643,(R (R Z6769 u28 28) u68 68),Z1643,Z1643⟩,⟨(R Z2582 u58 58),(R Z7647 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3663⟩,⟨⟨(R u76 Z802 76),Z6164,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z6881 u47 47) u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2764,Z7780,Z2764,Z2764⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5425 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z6442,Z1103,Z1103⟩,⟨Z2185,Z7222,Z2185,Z2185⟩,(R u126 Z3197 126)⟩,⟨⟨Z436,(R (R Z5650 u56 56) u120 120),Z436,Z436⟩,⟨Z1459,Z6636,Z1459,Z1459⟩,⟨Z2429,Z7535,Z2429,Z2429⟩,Z3456⟩,⟨⟨Z680,(R Z6002 u68 68),Z680,Z680⟩,⟨(R u65 Z1698 65),(R (R Z6808 u28 28) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z7705 u98 98),Z2632,Z2632⟩,Z3733⟩,⟨⟨Z864,Z6226,Z864,Z864⟩,⟨Z1914,Z6899,Z1914,Z1914⟩,⟨Z2825,(R (R Z7815 u47 47) u98 98),Z2825,Z2825⟩,(R (R Z4962 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5447 u27 27) u91 91),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1127,Z6490,Z1127,Z1127⟩,⟨Z2254,Z7327,Z2254,Z2254⟩,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z5768,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1536 126),Z6688,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2485,(R Z7578 u28 28),Z2485,Z2485⟩,Z3521⟩,⟨⟨(R u7 Z719 7),Z6040,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R Z6835 u68 68),Z1797,Z1797⟩,⟨Z2661,(R Z7734 u28 28),Z2661,Z2661⟩,Z3801⟩,⟨⟨Z956,Z6292,Z956,Z956⟩,⟨(R u7 Z1987 7),(R Z6968 u47 47),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2947 57),(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1165 71),Z6530,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2304,Z7456,Z2304,Z2304⟩,Z3333⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5835 u56 56) u120 120),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6726 u68 68),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2507,Z7600,Z2507,Z2507⟩,Z3609⟩,⟨⟨(R Z780 u12 12),(R Z6092 u47 47),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1828,(R (R Z6856 u68 68) u98 98),Z1828,Z1828⟩,⟨Z2695,(R Z7755 u28 28),Z2695,Z2695⟩,Z3859⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6352,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7060 u98 98),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z2963 121),Z5228⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5296,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1074 u69 69),Z6408,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2136,(R Z7147 u98 98),Z2136,Z2136⟩,Z3117⟩,⟨⟨(R u1 Z389 1),(R (R Z5574 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z6596,Z1235,Z1235⟩,⟨(R u62 Z2364 62),Z7517,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3413⟩,⟨⟨(R Z649 u69 69),(R Z5978 u68 68),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1650,(R Z6793 u68 68),Z1650,Z1650⟩,⟨Z2587,Z7680,Z2587,Z2587⟩,Z3690⟩,⟨⟨(R u1 Z817 1),Z6180,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,⟨Z2770,Z7792,Z2770,Z2770⟩,Z3886⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5429 u27 27) u91 91),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1107,Z6452,Z1107,Z1107⟩,⟨(R u43 Z2198 43),(R Z7248 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z462 u12 12),Z5683,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6644 u47 47),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z7543 u47 47) u98 98),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3471⟩,⟨⟨Z693,(R Z6012 u68 68),Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z6814 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z7715 u47 47),Z2644,Z2644⟩,Z3741⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6244,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u102 Z1959 102),Z6925,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2842 63),Z7825,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5466 u27 27) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z6502 u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2279,(R Z7367 u47 47),Z2279,Z2279⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z578 76),(R (R Z5776 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1547 u90 90),(R Z6702 u47 47),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2490,Z7584,Z2490,Z2490⟩,Z3534⟩,⟨⟨(R u71 Z739 71),Z6050,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R (R Z6840 u28 28) u68 68) u98 98),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2665,(R Z7739 u28 28),Z2665,Z2665⟩,Z3809⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6306,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2007 71),Z6988,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2951 121),(R (R Z5209 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5497 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z6542 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2319 u47 47) u61 61),Z7484,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,Z3353⟩,⟨⟨Z609,(R (R Z5850 u56 56) u120 120),Z609,Z609⟩,⟨Z1606,(R Z6735 u68 68),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z7613,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨(R Z784 u12 12),Z6112,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1832,(R (R Z6861 u68 68) u98 98),Z1832,Z1832⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7762 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3864⟩,⟨⟨(R Z1044 u5 5),Z6360,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2061,Z7071,Z2061,Z2061⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5244 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5270,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1051,Z6376,Z1051,Z1051⟩,⟨(R Z2081 u120 120),Z7090,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z342 7),Z5513,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),(R Z6554 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2336,Z7494,Z2336,Z2336⟩,Z3375⟩,⟨⟨(R Z623 u5 5),(R (R Z5869 u56 56) u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1633,(R Z6750 u68 68),Z1633,Z1633⟩,⟨(R u121 Z2547 121),Z7628,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨(R u76 Z795 76),(R Z6132 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1837,(R Z6874 u68 68),Z1837,Z1837⟩,⟨Z2731,(R Z7768 u28 28),Z2731,Z2731⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5307 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R Z6420 u98 98),Z1082,Z1082⟩,⟨Z2154,Z7169,Z2154,Z2154⟩,Z3123⟩,⟨⟨(R u65 Z421 65),(R (R Z5584 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6614 u98 98),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R (R Z7523 u28 28) u98 98),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩,⟨⟨Z654,(R Z5988 u68 68),Z654,Z654⟩,⟨Z1656,(R (R Z6798 u68 68) u98 98),Z1656,Z1656⟩,⟨(R Z2610 u98 98),(R Z7692 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3710⟩,⟨⟨(R u65 Z847 65),Z6200,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1895 u5 5) u38 38),Z6892,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨(R u62 Z2790 62),(R Z7801 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4952 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5437 u27 27) u91 91),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1118,Z6468,Z1118,Z1118⟩,⟨(R u43 Z2243 43),(R Z7262 u47 47),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z479 76),(R (R Z5699 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1495,Z6660,Z1495,Z1495⟩,⟨Z2472,Z7557,Z2472,Z2472⟩,Z3501⟩,⟨⟨Z703,(R Z6022 u68 68),Z703,Z703⟩,⟨(R Z1734 u38 38),(R Z6824 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2649,Z7725,Z2649,Z2649⟩,Z3763⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6260,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 (R Z1973 u98 98) 102),(R Z6938 u98 98),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7839,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z5029⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5481 u27 27) u91 91),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1145 7),Z6514,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2284 76),Z7439,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3319⟩,⟨⟨(R u76 Z588 76),Z5817,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 Z1568 63),(R Z6713 u68 68),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2500,(R Z7590 u28 28),Z2500,Z2500⟩,Z3568⟩,⟨⟨(R u71 Z748 71),Z6060,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R (R Z6846 u28 28) u68 68),Z1821,Z1821⟩,⟨(R u20 Z2675 20),(R (R Z7746 u28 28) u98 98),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3830⟩,⟨⟨(R u20 Z976 20),Z6324,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2018 71),(R Z6997 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121),(R (R Z5216 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5275,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1058,(R Z6390 u47 47),Z1058,Z1058⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7103,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3103⟩,⟨⟨(R u71 Z363 71),(R (R Z5529 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z6572 u98 98),Z1222,Z1222⟩,⟨Z2345,Z7505,Z2345,Z2345⟩,Z3382⟩,⟨⟨Z631,(R Z5962 u68 68),Z631,Z631⟩,⟨Z1639,(R Z6759 u68 68),Z1639,Z1639⟩,⟨Z2560,Z7639,Z2560,Z2560⟩,Z3647⟩,⟨⟨Z799,Z6152,Z799,Z799⟩,⟨Z1852,(R (R Z6878 u47 47) u68 68),Z1852,Z1852⟩,⟨(R Z2741 u61 61),Z7777,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5419 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z6430,Z1095,Z1095⟩,⟨(R Z2161 u58 58),(R Z7205 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z5640 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),(R Z6628 u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z7528 u28 28) u47 47),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3446⟩,⟨⟨(R Z675 u30 30),(R Z5996 u68 68),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1663 1),(R (R Z6803 u47 47) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R Z7696 u28 28),Z2619,Z2619⟩,Z3718⟩,⟨⟨(R u65 Z854 65),Z6218,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),Z6896,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7810 u98 98),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R (R Z4958 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5441 u27 27) u91 91),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1124,(R Z6484 u47 47),Z1124,Z1124⟩,⟨(R u43 Z2248 43),Z7300,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3210 126)⟩,⟨⟨Z493,Z5762,Z493,Z493⟩,⟨Z1499,Z6682,Z1499,Z1499⟩,⟨(R Z2480 u64 64),Z7566,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3515⟩,⟨⟨(R u7 Z710 7),Z6030,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u43 Z1773 43),(R (R Z6831 u68 68) u98 98),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2658,Z7729,Z2658,Z2658⟩,Z3780⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6276,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z6955,Z1977,Z1977⟩,⟨(R Z2877 u127 127),(R Z7846 u47 47),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z5036⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5486 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z6524 u47 47),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2288 76),(R Z7448 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3325⟩,⟨⟨(R u76 Z595 76),Z5828,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1582,(R Z6719 u68 68),Z1582,Z1582⟩,⟨Z2504,(R (R Z7594 u28 28) u47 47),Z2504,Z2504⟩,Z3591⟩,⟨⟨Z758,Z6080,Z758,Z758⟩,⟨Z1825,(R Z6851 u68 68),Z1825,Z1825⟩,⟨(R u20 Z2682 20),(R Z7752 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3841⟩,⟨⟨(R u20 Z983 20),Z6342,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2023 71),Z7032,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2960 121),(R (R Z5220 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5289 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u69 69),Z6400,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2126 121),Z7126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3114⟩,⟨⟨(R u71 Z370 71),Z5562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1232 u120 120),Z6588,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2354 62),Z7513,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3388⟩,⟨⟨Z644,(R Z5972 u68 68),Z644,Z644⟩,⟨Z1644,(R (R Z6783 u28 28) u68 68),Z1644,Z1644⟩,⟨(R Z2584 u58 58),(R Z7648 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3665⟩,⟨⟨(R u76 Z803 76),Z6168,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1867 u68 68) u98 98),Z6884,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2766,Z7787,Z2766,Z2766⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5426 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,Z6446,Z1104,Z1104⟩,⟨(R Z2186 u98 98),(R Z7238 u28 28),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u126 Z3198 126)⟩,⟨⟨Z440,Z5665,Z440,Z440⟩,⟨Z1461,Z6638,Z1461,Z1461⟩,⟨Z2431,(R Z7536 u47 47),Z2431,Z2431⟩,Z3458⟩,⟨⟨Z683,(R Z6004 u68 68),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z6809 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,(R Z7707 u98 98),Z2640,Z2640⟩,Z3735⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6232,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1923 u69 69),Z6900,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z2836 63),(R Z7820 u47 47),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5450 u27 27) u91 91),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1128,Z6492,Z1128,Z1128⟩,⟨Z2256,(R (R Z7354 u28 28) u98 98),Z2256,Z2256⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z573 76),(R (R Z5771 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1541 126),(R Z6690 u47 47),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2487,Z7579,Z2487,Z2487⟩,Z3522⟩,⟨⟨(R u7 Z722 7),Z6044,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z6836 u47 47) u68 68),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2662,(R Z7736 u28 28),Z2662,Z2662⟩,Z3803⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6296,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z6975,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z5051 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,(R (R Z5494 u27 27) u91 91),Z334,Z334⟩,⟨(R u71 Z1167 71),Z6532,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,(R Z7458 u47 47),Z2313,Z2313⟩,Z3341⟩,⟨⟨Z599,(R (R Z5840 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1603 u127 127),(R (R Z6728 u47 47) u68 68),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z7601,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩,⟨⟨(R Z781 u12 12),Z6100,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1829,(R (R Z6858 u68 68) u98 98),Z1829,Z1829⟩,⟨Z2700,(R Z7759 u28 28),Z2700,Z2700⟩,Z3860⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6354,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z2055 u56 56),Z7061,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2964 121),Z5231⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5300 u56 56) u120 120),Z35,Z35⟩,⟨(R Z1075 u69 69),(R Z6410 u28 28),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2141,(R (R Z7149 u47 47) u98 98),Z2141,Z2141⟩,Z3118⟩,⟨⟨(R u1 Z392 1),Z5575,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6600,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u62 Z2367 62),Z7518,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3415⟩,⟨⟨(R Z650 u69 69),(R Z5980 u68 68),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1652,(R Z6794 u68 68),Z1652,Z1652⟩,⟨Z2590,(R Z7686 u47 47),Z2590,Z2590⟩,Z3691⟩,⟨⟨(R u1 Z823 1),Z6184,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6888,Z1885,Z1885⟩,⟨Z2771,Z7796,Z2771,Z2771⟩,(R (R Z4922 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5431 u27 27) u91 91),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1108,(R Z6456 u28 28),Z1108,Z1108⟩,⟨(R (R (R u43 Z2210 43) u47 47) u59 59),(R Z7252 u28 28),(R (R (R u43 Z2210 43) u47 47) u59 59),(R (R (R u43 Z2210 43) u47 47) u59 59)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z467 76),(R (R Z5684 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1475,Z6646,Z1475,Z1475⟩,⟨(R Z2451 u127 127),(R Z7549 u47 47),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3472⟩,⟨⟨Z695,(R Z6014 u68 68),Z695,Z695⟩,⟨(R Z1706 u98 98),(R (R Z6815 u47 47) u68 68),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2645,Z7716,Z2645,Z2645⟩,Z3756⟩,⟨⟨(R u26 Z881 26),Z6248,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u102 Z1960 102),Z6927,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2848 u56 56),(R Z7827 u47 47),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4994⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5467 u27 27) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z6504 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,(R Z7392 u47 47),Z2280,Z2280⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z579 76),Z5777,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1553,(R Z6704 u47 47),Z1553,Z1553⟩,⟨Z2491,(R Z7585 u47 47),Z2491,Z2491⟩,Z3550⟩,⟨⟨(R u71 Z740 71),Z6052,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z6841 u28 28) u68 68),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2666,(R (R Z7741 u28 28) u98 98),Z2666,Z2666⟩,Z3821⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6308,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u71 Z2010 71),(R Z6989 u47 47),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2952 121),(R (R Z5210 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z6544 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2320 u61 61),Z7485,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3355⟩,⟨⟨Z615,(R (R Z5854 u56 56) u120 120),Z615,Z615⟩,⟨Z1614,(R Z6737 u68 68),Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z7616,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3618⟩,⟨⟨(R u76 Z785 76),Z6120,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1833,(R Z6864 u68 68),Z1833,Z1833⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7763 u28 28) u47 47),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3866⟩,⟨⟨(R Z1046 u5 5),(R Z6362 u28 28),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u102 Z2067 102),(R Z7074 u98 98),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z3046 121),Z5248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1053,Z6380,Z1053,Z1053⟩,⟨Z2083,Z7096,Z2083,Z2083⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z343 7),Z5517,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1193 20),(R (R Z6560 u28 28) u47 47),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2339,Z7496,Z2339,Z2339⟩,Z3376⟩,⟨⟨(R Z625 u5 5),(R Z5954 u68 68),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1634,(R Z6751 u68 68),Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z7629,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨(R u76 Z796 76),Z6136,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1838,(R (R Z6875 u47 47) u68 68),Z1838,Z1838⟩,⟨Z2735,(R Z7769 u98 98),Z2735,Z2735⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5308,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z6422,Z1088,Z1088⟩,⟨(R Z2157 u58 58),(R Z7185 u47 47),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5614 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6616 u98 98),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),(R Z7524 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩,⟨⟨Z656,(R (R Z5990 u28 28) u68 68),Z656,Z656⟩,⟨Z1657,(R Z6799 u68 68),Z1657,Z1657⟩,⟨(R Z2611 u98 98),(R Z7693 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),Z6206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u5 5),(R Z6893 u98 98),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u126 Z2803 126),(R (R Z7805 u47 47) u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4953 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z5438 u27 27) u91 91),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1119,Z6472,Z1119,Z1119⟩,⟨(R u43 Z2244 43),Z7294,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z481 76),(R (R Z5702 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1496,(R Z6664 u47 47),Z1496,Z1496⟩,⟨(R (R Z2475 u47 47) u64 64),Z7559,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3503⟩,⟨⟨Z704,(R Z6024 u68 68),Z704,Z704⟩,⟨(R Z1735 u38 38),(R Z6827 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2651,Z7726,Z2651,Z2651⟩,Z3764⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6264 u98 98),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1974 102),Z6939,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2874 u120 120),(R Z7843 u47 47),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z5030⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5482 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z6516,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,(R Z7441 u47 47),Z2285,Z2285⟩,Z3320⟩,⟨⟨(R u76 Z591 76),(R (R Z5820 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u63 Z1569 63),(R Z6715 u68 68),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2501,(R Z7591 u28 28),Z2501,Z2501⟩,Z3569⟩,⟨⟨(R u71 Z749 71),(R Z6062 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R (R Z6847 u28 28) u68 68),Z1822,Z1822⟩,⟨(R u20 Z2676 20),(R Z7749 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3833⟩,⟨⟨(R u20 Z977 20),Z6328,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2019 71),(R Z6999 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121),(R (R Z5217 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5285,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1060,(R Z6392 u47 47),Z1060,Z1060⟩,⟨(R u121 Z2115 121),Z7105,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3104⟩,⟨⟨(R u71 Z364 71),Z5544,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z6576,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2346,Z7508,Z2346,Z2346⟩,Z3384⟩,⟨⟨Z632,(R Z5964 u68 68),Z632,Z632⟩,⟨Z1640,(R (R Z6761 u47 47) u68 68),Z1640,Z1640⟩,⟨Z2579,(R (R Z7644 u28 28) u98 98),Z2579,Z2579⟩,Z3651⟩,⟨⟨Z800,(R Z6160 u47 47),Z800,Z800⟩,⟨Z1861,(R Z6879 u68 68),Z1861,Z1861⟩,⟨(R Z2744 u61 61),Z7778,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5423 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),Z6432,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2166,Z7216,Z2166,Z2166⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5644 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6632,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2393 126),(R Z7529 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3447⟩,⟨⟨(R Z678 u30 30),(R (R Z5998 u68 68) u98 98),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1666 1),(R Z6804 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z7701,Z2620,Z2620⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R Z6222 u47 47),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z6897,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2816 126),(R (R Z7812 u47 47) u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4959 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5444 u27 27) u91 91),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,Z6486,Z1125,Z1125⟩,⟨(R u43 Z2250 43),Z7302,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u43 Z506 43),(R (R Z5765 u56 56) u120 120),(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R u126 Z1530 126),Z6684,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2482,(R Z7568 u28 28),Z2482,Z2482⟩,Z3517⟩,⟨⟨(R u7 Z713 7),Z6032,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u3 3),(R Z6832 u68 68),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2659,(R Z7730 u47 47),Z2659,Z2659⟩,Z3782⟩,⟨⟨Z917,(R Z6284 u47 47),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z6961 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2945 57),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5488 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z6526,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2289 u107 107),(R Z7449 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3326⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5829 u56 56) u120 120),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1600 u91 91),(R Z6720 u68 68),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2505,(R Z7595 u28 28),Z2505,Z2505⟩,Z3593⟩,⟨⟨Z774,Z6084,Z774,Z774⟩,⟨Z1826,(R Z6852 u68 68),Z1826,Z1826⟩,⟨(R u20 Z2686 20),(R Z7753 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3854⟩,⟨⟨(R u20 Z986 20),Z6348,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2030,Z7055,Z2030,Z2030⟩,(R u121 Z2961 121),Z5225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u69 69),Z6404,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2128 121),(R Z7132 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3115⟩,⟨⟨(R Z386 u68 68),(R (R Z5563 u56 56) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6592 u47 47),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),(R Z7514 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3390⟩,⟨⟨(R Z646 u69 69),(R Z5974 u68 68),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1646,(R Z6788 u68 68),Z1646,Z1646⟩,⟨(R Z2585 u58 58),(R Z7665 u98 98),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3668⟩,⟨⟨Z808,Z6172,Z808,Z808⟩,⟨(R (R Z1868 u68 68) u98 98),Z6885,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2767,(R Z7788 u47 47),Z2767,Z2767⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5427 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6448,Z1105,Z1105⟩,⟨(R Z2187 u98 98),Z7243,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u26 Z450 26),(R (R Z5669 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6640,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7537,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3469⟩,⟨⟨Z684,(R Z6008 u68 68),Z684,Z684⟩,⟨(R u65 Z1701 65),(R Z6811 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,(R Z7708 u98 98),Z2642,Z2642⟩,Z3737⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6236,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u102 Z1953 102),Z6919,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2837,Z7823,Z2837,Z2837⟩,(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1129,(R Z6494 u28 28),Z1129,Z1129⟩,⟨Z2259,(R Z7357 u28 28),Z2259,Z2259⟩,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨(R u76 Z575 76),Z5772,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),(R Z6692 u47 47),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2488,Z7581,Z2488,Z2488⟩,Z3524⟩,⟨⟨(R u71 Z733 71),Z6046,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u67 67),(R Z6837 u68 68),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2663,(R Z7737 u28 28),Z2663,Z2663⟩,Z3805⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6300,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z6978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2949 121),(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5495 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z6534 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z7465 u47 47) u98 98),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,Z3351⟩,⟨⟨Z605,Z5841,Z605,Z605⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6732 u68 68),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),Z7603,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨Z782,Z6104,Z782,Z782⟩,⟨Z1830,(R (R Z6859 u68 68) u98 98),Z1830,Z1830⟩,⟨Z2706,(R (R Z7760 u28 28) u47 47),Z2706,Z2706⟩,Z3861⟩,⟨⟨Z1023,Z6356,Z1023,Z1023⟩,⟨(R u102 Z2057 102),Z7063,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5232 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5301,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z6412 u28 28),Z1076,Z1076⟩,⟨Z2147,Z7163,Z2147,Z2147⟩,Z3119⟩,⟨⟨(R u1 Z398 1),Z5577,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z6602 u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2377 126),(R Z7519 u47 47),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩,⟨⟨(R Z651 u69 69),(R Z5982 u68 68),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1653,(R Z6795 u68 68),Z1653,Z1653⟩,⟨Z2599,(R Z7688 u28 28),Z2599,Z2599⟩,Z3696⟩,⟨⟨(R u65 Z840 65),Z6188,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6889,Z1888,Z1888⟩,⟨Z2772,(R Z7798 u98 98),Z2772,Z2772⟩,Z4927⟩⟩,⟨⟨⟨Z247,(R (R Z5433 u27 27) u91 91),Z247,Z247⟩,⟨Z1113,Z6460,Z1113,Z1113⟩,⟨(R (R (R u43 Z2212 43) u47 47) u59 59),(R (R Z7254 u28 28) u47 47),(R (R (R u43 Z2212 43) u47 47) u59 59),(R (R (R u43 Z2212 43) u47 47) u59 59)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z470 76),(R (R Z5690 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1484,Z6648,Z1484,Z1484⟩,⟨(R (R Z2452 u107 107) u127 127),Z7550,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3475⟩,⟨⟨Z696,(R Z6016 u68 68),Z696,Z696⟩,⟨Z1720,(R Z6816 u68 68),Z1720,Z1720⟩,⟨Z2646,Z7718,Z2646,Z2646⟩,Z3759⟩,⟨⟨(R u26 Z882 26),Z6252,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1966 102),Z6933,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2863,Z7828,Z2863,Z2863⟩,Z5013⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5469 u27 27) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z6506,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2281 76),(R Z7408 u47 47),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u76 Z582 76),(R (R Z5780 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1555,(R Z6708 u47 47),Z1555,Z1555⟩,⟨Z2495,Z7586,Z2495,Z2495⟩,Z3563⟩,⟨⟨(R u71 Z742 71),Z6054,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R (R Z6843 u28 28) u68 68),Z1818,Z1818⟩,⟨Z2668,(R (R Z7743 u28 28) u98 98),Z2668,Z2668⟩,Z3823⟩,⟨⟨(R u20 Z971 20),(R Z6312 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2012 71),(R (R Z6993 u28 28) u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2953 121),(R (R Z5212 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z6548 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2328,Z7490,Z2328,Z2328⟩,Z3359⟩,⟨⟨Z618,(R (R Z5857 u56 56) u120 120),Z618,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6743 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7623,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨Z787,Z6124,Z787,Z787⟩,⟨Z1834,(R Z6865 u68 68),Z1834,Z1834⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7764 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3868⟩,⟨⟨(R Z1047 u5 5),Z6368,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u102 Z2069 102),Z7075,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),Z5251⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31490 ok31490)
