import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1138788) (lf 57349) (lf 57349)) (node (lf 10994466657705893576714) (lf 1008918473428697164) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8117504253868195217548) (lf 1044953870738718740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 991349)) (node (node (lf 112711552868493) (lf 6711590936) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995960976) (lf 134704671227936) (lf 105564995960976) (lf 105564995960976)) (node (lf 16644833497) (lf 828755800662294560) (lf 16644833497) (lf 16644833497)) (lf 17249018081)) (node (node (lf 10256524826167014998022) (lf 9150566939844758159404) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114341567) (lf 8559955859918876213260) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005191840) (lf 828759099868315690) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277119)) (node (node (lf 14966595743) (lf 15435874404) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 8191246158425383026700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040878251) (lf 3539301))) (node (node (node (lf 1597579) (lf 1008918473160097803) (lf 1597579) (lf 1597579)) (node (lf 90673421184014633310388236) (lf 139646433263702) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448523) (lf 936849887629803542) (lf 14027448523) (lf 14027448523)) (lf 2023655)) (node (node (lf 1433745) (lf 119857237147676) (lf 1433745) (lf 1433745)) (node (lf 12819259559) (lf 936845487771353136) (lf 12819259559) (lf 12819259559)) (node (lf 122610245001371) (lf 1044953871544025120) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 120407194837147) (lf 112163071557696) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 972862191302819852) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 8560181059691454447664) (lf 61029942616135) (lf 61029942616135)) (lf 3260743)) (node (node (lf 87046201075363972919787536) (lf 1008908577824047162) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119310502125765) (lf 6051225691885624573972) (lf 119310502125765) (lf 119310502125765)) (lf 1941677) (lf 3359091))) (node (node (node (lf 11074117765) (lf 85767678558232) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1144040757645852772) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 7231844337501482516506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007725)) (node (node (lf 1187981) (lf 85768618557468) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 118760544362566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 936849888569327652) (lf 69825498701911) (lf 69825498701911)) (lf 3195163)) (node (node (lf 15944730714125) (lf 136352864600136) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595480224) (lf 8560027917512914272268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394310) (lf 999913478834339920) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673)) (node (node (lf 2886000675) (lf 9371954901322555981888) (lf 2886000675) (lf 2886000675)) (node (lf 14564335817) (lf 8560009907512451268628) (lf 14564335817) (lf 14564335817)) (lf 7449944145) (lf 3506557))) (node (node (node (lf 221195) (lf 819224) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 936830094608564244) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 909828290133966874) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529086)) (node (node (lf 12013707411) (lf 864785692227010604) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 1103512766159634536) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530023070) (lf 8781695104366632828964) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227943)) (node (node (lf 8117414157133615939724) (lf 17046683732) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 828759097855049740) (lf 1613893) (lf 1613893)) (node (lf 860261) (lf 999917878491463760) (lf 860261) (lf 860261)) (lf 3162463)) (node (node (lf 11074289796) (lf 109957874368584) (lf 11074289796) (lf 11074289796)) (node (lf 1679437) (lf 1044936278552674324) (lf 1679437) (lf 1679437)) (lf 1007715) (lf 85767678558219)))) (node (node (node (node (lf 286731) (lf 17046683659) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 9150621000632472748108) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 6125039690877872898070) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023543)) (node (node (lf 112711552966797) (lf 136347495727128) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 792723702625468452) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 972874287273082912) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 10671546515) (lf 105565599039546) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 7453160222693544607756) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 999900283755282474) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (node (lf 113263121064130) (lf 8191264172823892541452) (lf 113263121064130) (lf 113263121064130)) (lf 130857723248810) (lf 3457383))) (node (node (node (lf 873787397950750852) (lf 1144026463994478603) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292621) (lf 8486511200076538052698) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 7305793441184017317910) (lf 13893198023) (lf 13893198023)) (lf 206716307161204)) (node (node (lf 1695883) (lf 136349911810076) (lf 1695883) (lf 1695883)) (node (lf 16577454231) (lf 134703463465030) (lf 16577454231) (lf 16577454231)) (node (lf 999920078253801626) (lf 828755800930730020) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326223)) (node (node (lf 102815008776339) (lf 123158187999296) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 6125039685380314759180) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 1044953872617766960) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162443)) (node (node (lf 123705863938193) (lf 8265042170506912530496) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107132035271) (lf 7674539170375017906196) (lf 128107132035271) (lf 128107132035271)) (lf 8523735119) (lf 3424633))) (node (node (node (lf 13221798021) (lf 864785690750451736) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 666609718919331852) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 6125057707475405668378) (lf 123709085556937) (lf 123709085556937)) (lf 2105565)) (node (node (lf 1319057) (lf 105564659515436) (lf 1319057) (lf 1319057)) (node (lf 105016045559963) (lf 999910175803162698) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195727) (lf 7305793448880598712356) (lf 123710025195727) (lf 123710025195727)) (lf 3326235)) (node (node (lf 1279038238836817932) (lf 119860458373196) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 7453232280287582666764) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 127557845844072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749)) (node (node (lf 11476967587) (lf 918844280918343752) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 7674584206371291693076) (lf 1663051) (lf 1663051)) (lf 7315726385) (lf 3408255))) (node (node (node (lf 1269899) (lf 900825483422728216) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1103509461987557396) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304900) (lf 7453376403172240179226) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 141304358887615)) (node (node (lf 14161207443) (lf 8486367059599694495788) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 6051198665889813790732) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818464) (lf 855785095410728998) (lf 193520556818464) (lf 193520556818464)) (lf 3457321)) (node (node (lf 2214846491) (lf 15435874390) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 909828289194442764) (lf 55531042086981) (lf 55531042086981)) (node (lf 860233) (lf 1044957173837004894) (lf 860233) (lf 860233)) (lf 3318163)) (node (node (lf 11745419427) (lf 981894676641169480) (lf 11745419427) (lf 11745419427)) (node (lf 59928820162629) (lf 7674728321559367811092) (lf 59928820162629) (lf 59928820162629)) (lf 111830139851395718072385586) (lf 1008900880973791243)))) (node (node (node (node (lf 548899) (lf 102261292744715) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 1144050653250650196) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 6493992586751244533782) (lf 6376005711) (lf 6376005711)) (lf 8523800679)) (node (node (lf 7527046286980976582794) (lf 8264916049926136627228) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819308723) (lf 134704671260708) (lf 12819308723) (lf 12819308723)) (node (lf 12765696389844702937114) (lf 936849888300892192) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3514795)) (node (node (lf 153933775577108) (lf 12482953274) (lf 153933775577108) (lf 153933775577108)) (node (lf 17114325167) (lf 6125012663782550487052) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 118759605272624) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 53328528793629) (lf 8486403096093294919738) (lf 53328528793629) (lf 53328528793629)) (node (lf 126457663250626) (lf 8191291194421656813580) (lf 126457663250626) (lf 126457663250626)) (lf 1941613) (lf 3309935))) (node (node (node (lf 4630618117) (lf 139646433148939) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 1144034160576069722) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 8560181045397803286550) (lf 16040714439) (lf 16040714439)) (lf 136904835801273)) (node (node (lf 927837191354318986) (lf 8486367050803601473564) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1107986675349635222) (lf 134705745166440) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832853197) (lf 7305703376888051138596) (lf 14832853197) (lf 14832853197)) (lf 3162391)) (node (node (lf 6862900449933387776138) (lf 139650862661696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 7453205258689818394636) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 999906881764573252) (lf 135805726957799) (lf 135805726957799)) (lf 3375437)) (node (node (lf 1008894837821505680) (lf 105558888316992) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638012103) (lf 6272613642368306118676) (lf 15638012103) (lf 15638012103)) (lf 16040911055) (lf 3539321))) (node (node (node (lf 13490069637) (lf 12482723864) (lf 13490069637) (lf 13490069637)) (node (lf 7449468967) (lf 1103472078591655956) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 828753601236353050) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007229)) (node (node (lf 14027071633) (lf 11543429164) (lf 14027071633) (lf 14027071633)) (node (lf 855787295844221098) (lf 999913474338046032) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862815) (lf 7674737337554715590692) (lf 140202833862815) (lf 140202833862815)) (lf 3490077)) (node (node (lf 86322065875085) (lf 136353133035596) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 7010528436916257636364) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 8560172060188781084734) (lf 66527500755045) (lf 66527500755045)) (lf 3408215)) (node (node (lf 12013854883) (lf 9150503904843137646664) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 6494019607249497178132) (lf 120410416455883) (lf 120410416455883)) (lf 1657385143260479536) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 981890277923356696) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 936831193717538838) (lf 4362477613) (lf 4362477613)) (node (lf 47834326425623) (lf 6125057710773940551712) (lf 47834326425623) (lf 47834326425623)) (lf 1153061708850118878)) (node (node (lf 1220629) (lf 900814489246040108) (lf 1220629) (lf 1220629)) (node (lf 11732417495893935505438) (lf 828743704692031500) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212113) (lf 936849888703545382) (lf 123710025212113) (lf 123710025212113)) (lf 3391789)) (node (node (lf 2080595991) (lf 14630551642) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 8191210129628363997196) (lf 918844288368394372) (lf 918844288368394372)) (lf 15638249672) (lf 3490145)) (node (node (lf 7046750245) (lf 8486511190180933402696) (lf 7046750245) (lf 7046750245)) (node (lf 12249124496039062568972) (lf 8560181044298291658772) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2007219) (lf 13422362631)))) (node (node (node (node (lf 1335429) (lf 105558888153099) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 123152013983830) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 972874286601994262) (lf 7449731147) (lf 7449731147)) (lf 16712130791)) (node (node (lf 647215) (lf 109961632350236) (lf 647215) (lf 647215)) (node (lf 12819308695) (lf 1103512761596231716) (lf 12819308695) (lf 12819308695)) (node (lf 121510733439131) (lf 972881983854592032) (lf 121510733439131) (lf 121510733439131)) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 126456320278586) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 7231817308207136849932) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280644) (lf 7674728336952530599984) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973)) (node (node (lf 53330676293661) (lf 102261292957754) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874311) (lf 5903633724897170210836) (lf 57729796874311) (lf 57729796874311)) (lf 7315693645) (lf 3457393))) (node (node (node (lf 1220741) (lf 1144037459110920203) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486540) (lf 1144037459110953056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223439) (lf 6051252716781923729434) (lf 6510223439) (lf 6510223439)) (lf 9187586568371679461560)) (node (node (lf 5435957261) (lf 8265042150715703230492) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 118760410144836) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 8560081973902582349860) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 8043618172539877081226) (lf 119860189937736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695649) (lf 6493992581253686394892) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 1071965575314260038) (lf 128108608413863) (lf 128108608413863)) (lf 3178833)) (node (node (lf 1008911880453062800) (lf 981890277923536960) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107668906181) (lf 7231844334202947633172) (lf 128107668906181) (lf 128107668906181)) (lf 140203773452463) (lf 3391869))) (node (node (node (lf 1638532) (lf 688152) (lf 1638532) (lf 1638532)) (node (lf 12819243183) (lf 1103486372243030036) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 7305676349792728727578) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1153055660864929980)) (node (node (lf 1812111379) (lf 126455380754476) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 127557845344360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 972891879727824932) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244321)) (node (node (lf 103914386137229) (lf 15033172052) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 972870987395973132) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 8560226106682844512324) (lf 7047274569) (lf 7047274569)) (lf 3359067)) (node (node (lf 1351717) (lf 1035937872303784008) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 8560081965106489327636) (lf 14698520779) (lf 14698520779)) (lf 958515) (lf 10469212171))) (node (node (node (lf 81000834017453136398098442) (lf 112156897542168) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 1103509462390210586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 8560027928508030550048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1148553160883421374)) (node (node (lf 10000416900) (lf 9150503889449974857772) (lf 10000416900) (lf 10000416900)) (node (lf 106115691405487) (lf 7453151215494289850380) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 1071957877524906022) (lf 141302345490641) (lf 141302345490641)) (lf 3359035)) (node (node (lf 6375596055) (lf 15033204832) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 8191237151226128269324) (lf 1630279) (lf 1630279)) (lf 16040960171) (lf 3391845)) (node (node (lf 162734700625958) (lf 112156897607756) (lf 162734700625958) (lf 162734700625958)) (node (lf 112713566560397) (lf 8191291198819703324692) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 14630469643))))) (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 155653) (lf 155653)) (node (lf 10994520702000933650442) (lf 1035940071327170636) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707800064226900869260) (lf 5903651740395191353366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958565)) (node (node (lf 95118293049477) (lf 1035951066443415576) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 999887086058979360) (lf 105564995944592) (lf 105564995944592)) (node (lf 16644776136) (lf 972870988738150432) (lf 16644776136) (lf 16644776136)) (lf 17249018049)) (node (node (lf 84023517438318590189256710) (lf 1008900881242652716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117039) (lf 8781316788803793485836) (lf 140200686117039) (lf 140200686117039)) (node (lf 9445746397716005126304) (lf 8560081977201117233194) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309887)) (node (node (lf 10671579287) (lf 16643981412) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 8560181039900245147660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16040681643) (lf 3359079))) (node (node (node (lf 1335443) (lf 112156897542155) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292748) (lf 1144040757645852758) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 999900282413105174) (lf 14027448519) (lf 14027448519)) (lf 2039929)) (node (node (lf 1695889) (lf 123155772080156) (lf 1695889) (lf 1695889)) (node (lf 12819259543) (lf 134704671359024) (lf 12819259543) (lf 12819259543)) (node (lf 120410684874907) (lf 8560289137286418513952) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 102814874558611) (lf 12885590080) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926222913568) (lf 8191048000041778364428) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 972891880533131312) (lf 61029942616103) (lf 61029942616103)) (lf 3293511)) (node (node (lf 106113677910173) (lf 7527172407557188288576) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595147973) (lf 6125012668180596998164) (lf 128106595147973) (lf 128106595147973)) (lf 15906480301) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1035913683047514136) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1144050653250650212) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 7305631313796454940698) (lf 114912858317001) (lf 114912858317001)) (lf 208915397509228)) (node (node (lf 10805715085) (lf 8486511165991677591580) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 999907976779907142) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 118759605174308) (lf 69825364451415) (lf 69825364451415)) (lf 3244315)) (node (node (lf 18143888187405) (lf 139651399532616) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933327044768) (lf 6272640659568023879692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394278) (lf 1044949475108126800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375445)) (node (node (lf 3422871587) (lf 1035933474257403968) (lf 3422871587) (lf 3422871587)) (node (lf 15638077641) (lf 6272631656766815633428) (lf 15638077641) (lf 15638077641)) (lf 7449944113) (lf 3539325))) (node (node (node (lf 352267) (lf 15435874328) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 134704671129620) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 936849887898239002) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902398014)) (node (node (lf 14161191059) (lf 8043645201829859950636) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 5534689831825006821388) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 828755801064947750) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 8117414155484147122316) (lf 14630469718) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 7453277316283856453644) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032805) (lf 1044953874765250640) (lf 8121032805) (lf 8121032805)) (lf 3211615)) (node (node (lf 11544076420) (lf 1035937872303800392) (lf 11544076420) (lf 11544076420)) (node (lf 44535388921925) (lf 1071957876316946452) (lf 44535388921925) (lf 44535388921925)) (lf 1007699) (lf 85768618082315)))) (node (node (node (node (lf 548875) (lf 918836583665713163) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 9372062994310682837068) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 7010483406417541988374) (lf 1695823) (lf 1695823)) (lf 8523817079)) (node (node (lf 6346382602072256233604) (lf 94568469331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 1103486373316771876) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 8560081971703559094304) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 10604437650) (lf 109963645616186) (lf 10604437650) (lf 10604437650)) (node (lf 17114325179) (lf 8191029985643268849676) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 1044953872215113770) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 14966579351) (lf 139654620758136) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278210) (lf 8560199054298754662412) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 130857723052202) (lf 3244399))) (node (node (node (lf 1089541) (lf 5772050443) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 9150593986731289870426) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7674728322658879438870) (lf 14966972619) (lf 14966972619)) (lf 206716307144808)) (node (node (lf 1433759) (lf 139648446742556) (lf 1433759) (lf 1433759)) (node (lf 855785096216887446) (lf 134704134553680) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 990912328639266970) (lf 8560054952304818077732) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178773)) (node (node (lf 120407194820755) (lf 12885721152) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389089) (lf 6272613637970259607564) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798886) (lf 1071975470382039088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211)) (node (node (lf 123708011454621) (lf 900825485301841984) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399367) (lf 972862191839690772) (lf 14027399367) (lf 14027399367)) (lf 8523735087) (lf 3449251))) (node (node (node (lf 188423) (lf 1008900880973791256) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1103472078054785036) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 6493992588950267789338) (lf 114912724066449) (lf 114912724066449)) (lf 2105533)) (node (node (lf 1450129) (lf 109962706092076) (lf 1450129) (lf 1450129)) (node (lf 105015911276699) (lf 1103509465611436106) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862875) (lf 7674728330355460833316) (lf 140202833862875) (lf 140202833862875)) (lf 3375389)) (node (node (lf 88521223397525) (lf 123158993305676) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 8560036924712169029644) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 130856380727406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133)) (node (node (lf 12013838499) (lf 8043699260418551283784) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8560027921910960783380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315529777) (lf 3441023))) (node (node (node (lf 1400971) (lf 918839882200645656) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 1044916485665652756) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531287650685304852) (lf 972888580521803802) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 140204310388959)) (node (node (lf 12013756563) (lf 9150449846254446313516) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956079) (lf 6124985642184786214924) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457250336) (lf 882806693175001126) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162411)) (node (node (lf 2214846487) (lf 16643981398) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 936849886958714892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 1071984269159415912) (lf 136904835915977) (lf 136904835915977)) (lf 3375457)) (node (node (lf 15503515811) (lf 8486484168583169130568) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 8560172037099036901396) (lf 44535388872717) (lf 44535388872717)) (lf 2023669) (lf 94564711235595)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144016568389681163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 119853479051350) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 828752501456273430) (lf 7449747535) (lf 7449747535)) (lf 8523800663)) (node (node (lf 385041) (lf 9150359765465805717532) (lf 385041) (lf 385041)) (node (lf 12416606375) (lf 1103503965503078436) (lf 12416606375) (lf 12416606375)) (node (lf 12765696388194831515674) (lf 1044936279357980704) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3383707)) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 6272586616372495335436) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 999900284157935664) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 35736342732825) (lf 9150485882748046737466) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 8560226075896518934540) (lf 1646665) (lf 1646665)) (lf 893029) (lf 3375473))) (node (node (node (lf 4630683653) (lf 1144034160575987723) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 9371981937213971415130) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 972891878788300822) (lf 16040845519) (lf 16040845519)) (lf 9445854497302812360920)) (node (node (lf 1187857) (lf 9371810766343270563868) (lf 1187857) (lf 1187857)) (node (lf 1107989974287171734) (lf 134706147819630) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832853149) (lf 7674638258362913259556) (lf 14832853149) (lf 14832853149)) (lf 3211543)) (node (node (lf 8043492070650799079562) (lf 112163608428616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171361) (lf 7674566187574735667212) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 1071964475802632260) (lf 131407277777095) (lf 131407277777095)) (lf 3391821)) (node (node (lf 1008911880453079196) (lf 981890277923520576) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119311039013061) (lf 6493974571253223391252) (lf 119311039013061) (lf 119311039013061)) (lf 16040911023) (lf 3187075))) (node (node (node (lf 1179780) (lf 12885426200) (lf 1179780) (lf 1179780)) (node (lf 7449600047) (lf 1103478675661520916) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 7453232287984164061210) (lf 941365585509941392) (lf 941365585509941392)) (lf 1941725)) (node (node (lf 14027202705) (lf 119858310889516) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221082) (lf 1103509466014089296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612367) (lf 972886382169604132) (lf 140202699612367) (lf 140202699612367)) (lf 3522845)) (node (node (lf 103914386186389) (lf 139651667968076) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 7305676342096147333132) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 1044953873557291070) (lf 57731273498697) (lf 57731273498697)) (lf 3424599)) (node (node (lf 15235080355) (lf 981894675970031688) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 828759098391920660) (lf 13893214411) (lf 13893214411)) (lf 1657385143260282928) (lf 94560952975371))) (node (node (node (lf 80999653353768227677749252) (lf 1035933474257109016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 532529) (lf 134704671146006) (lf 532529) (lf 532529)) (node (lf 52232641372183) (lf 6493992592248802672672) (lf 52232641372183) (lf 52232641372183)) (lf 1153061708850118846)) (node (node (lf 46731190542357) (lf 8265042159511796252716) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732696719620923834398) (lf 7010429357724455305228) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025179345) (lf 118759605190694) (lf 123710025179345) (lf 123710025179345)) (lf 3440941)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (node (lf 109964384813188) (lf 7305793435686459179020) (lf 109964384813188) (lf 109964384813188)) (lf 136355080093896) (lf 3514795)) (node (node (lf 7046832167) (lf 1035937872303915080) (lf 7046832167) (lf 7046832167)) (node (lf 114912724082885) (lf 7674755343157132083220) (lf 114912724082885) (lf 114912724082885)) (lf 2023651) (lf 13690830859)))) (node (node (node (node (lf 1597573) (lf 981890277923356683) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1035951066443415638) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8560081966206000955414) (lf 6375989319) (lf 6375989319)) (lf 2040055)) (node (node (lf 81605370723245044590002182) (lf 112160655638556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508055) (lf 134702523793446) (lf 12416508055) (lf 12416508055)) (node (lf 121510733373595) (lf 972891879459389472) (lf 121510733373595) (lf 121510733373595)) (lf 3260685)) (node (node (lf 85232590957989897410068490) (lf 136351925076026) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 7305604284502109274124) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280612) (lf 8560172052492199690288) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439)) (node (node (lf 53330676293657) (lf 1144016568389894202) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 7305586274501646270484) (lf 57729796874309) (lf 57729796874309)) (lf 7315693613) (lf 3482023))) (node (node (node (lf 1351813) (lf 774704900767711256) (lf 1351813) (lf 1351813)) (node (lf 8707709974640019669132) (lf 9371981940512506298464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 6125039693076896153626) (lf 5436448841) (lf 5436448841)) (lf 1040507)) (node (node (lf 3288604689) (lf 900805694092541980) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 1103509465208782916) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8781442902787499622436) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (node (lf 7121298999747529801888) (lf 828752500785184780) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 936859785516154954) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)) (node (node (lf 1335331) (lf 981890278594658368) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 7305631310497920057364) (lf 14564270277) (lf 14564270277)) (lf 1144045712428351662) (lf 3416479))) (node (node (node (lf 1638544) (lf 704536) (lf 1638544) (lf 1638544)) (node (lf 16040468655) (lf 1103492969312894996) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 7453250302382673575962) (lf 1728595) (lf 1728595)) (lf 2089087)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 134706148081774) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621479582) (lf 8560226089090658467876) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3277089)) (node (node (lf 6936696433977169445004) (lf 819284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 8191120057635816423436) (lf 14161633475) (lf 14161633475)) (node (lf 860263) (lf 1044953873959944260) (lf 860263) (lf 860263)) (lf 3391835)) (node (node (lf 6778363941) (lf 1117002666804412488) (lf 6778363941) (lf 6778363941)) (node (lf 14698537163) (lf 882806691967041556) (lf 14698537163) (lf 14698537163)) (lf 1007735) (lf 837755296490422283))) (node (node (node (lf 112709673787525) (lf 1035940071326973976) (lf 112709673787525) (lf 112709673787525)) (node (lf 105564995961004) (lf 792721503602212896) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930377) (lf 6494001599448057430048) (lf 136904298930377) (lf 136904298930377)) (lf 17249067257)) (node (node (lf 85771907383428) (lf 981879282807242796) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 7674512144379207122956) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 8560172046994641551398) (lf 123709622460577) (lf 123709622460577)) (lf 3391803)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 8560172032700990390284) (lf 56630687899719) (lf 56630687899719)) (lf 15906660523) (lf 3424613)) (node (node (lf 162734700625956) (lf 1117004865827668044) (lf 162734700625956) (lf 162734700625956)) (node (lf 121509793849485) (lf 8560226080294565445652) (lf 121509793849485) (lf 121509793849485)) (lf 1859763) (lf 14630871130))))) (node (node (node (node (node (lf 548871) (lf 16643981323) (lf 548871) (lf 548871)) (node (lf 102816082665643) (lf 1117004865827799116) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 6125012669280108625942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958549)) (node (node (lf 112710479093893) (lf 1144037459110920216) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1103509462792863776) (lf 1466419) (lf 1466419)) (node (lf 136354476007624) (lf 828759099197227040) (lf 136354476007624) (lf 136354476007624)) (lf 17248821441)) (node (node (lf 10256777027746147745798) (lf 9150593961442522431532) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200686117023) (lf 6272568601973985820684) (lf 140200686117023) (lf 140200686117023)) (node (lf 9445746397715736690848) (lf 909828291207708714) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3350935)) (node (node (lf 12819095707) (lf 17046683748) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 8781541968785162420236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15235375275) (lf 3408231))) (node (node (node (lf 1597587) (lf 112159514984524) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786243596) (lf 1144050653250650198) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966989007) (lf 1044936278686892054) (lf 14966989007) (lf 14966989007)) (lf 1693419988264583272)) (node (node (lf 1302667) (lf 10469802012) (lf 1302667) (lf 1302667)) (node (lf 12819161239) (lf 1103509463866605616) (lf 12819161239) (lf 12819161239)) (node (lf 999920078253867210) (lf 828753601907441700) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260687)) (node (node (lf 120407060603027) (lf 12885606464) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 8781343810401557757964) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273252903) (lf 8191291214212866113584) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 123705863954589) (lf 900825484228100160) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512069) (lf 7231817312605183361044) (lf 13490512069) (lf 13490512069)) (lf 1957999) (lf 3375481))) (node (node (node (lf 11074183301) (lf 1144000075715018776) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 666609718516678668) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 7674566195271317061658) (lf 123709085573325) (lf 123709085573325)) (lf 2105589)) (node (node (lf 11879456909) (lf 9371954881531346681884) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 1103509465343000646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105784551419033653416149022) (lf 1044936279626416164) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 1279039888305635348) (lf 13690896460) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602263833815416992) (lf 828753600296828940) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8781695141208057757862) (lf 1071971072872398928) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391829)) (node (node (lf 6644097059) (lf 1144019866924908608) (lf 6644097059) (lf 6644097059)) (node (lf 15638143177) (lf 6493992585651732906004) (lf 15638143177) (lf 15638143177)) (lf 7449747505) (lf 3359103))) (node (node (node (lf 614411) (lf 16643981336) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 118757188919316) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1044936278955327514) (lf 14698569875) (lf 14698569875)) (lf 14093884496544365527102)) (node (node (lf 10403111059) (lf 8265006130714777223212) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 5682263784414951669772) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 828759099599880230) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)) (node (node (lf 8117414157133615890572) (lf 15033172054) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55530505183301) (lf 8560081960708442816524) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032777) (lf 1071975472529522768) (lf 8121032777) (lf 8121032777)) (lf 3244383)) (node (node (lf 1368103) (lf 1117002666804428872) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 972881983049285652) (lf 44535388921869) (lf 44535388921869)) (lf 811091) (lf 11543085067)))) (node (node (node (node (lf 286739) (lf 102260353220619) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 1035947767908483156) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 8560009908611962896406) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 7526974222789667537028) (lf 7084324429206577840156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 1103489671851704356) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 882806692772347936) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3350935)) (node (node (lf 18143619768341) (lf 112162668904506) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866543) (lf 8781325796003048243212) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 882806693846089776) (lf 1892579) (lf 1892579)) (lf 3473729)) (node (node (lf 14966841503) (lf 7527172404258653405242) (lf 14966841503) (lf 14966841503)) (node (lf 126457260597442) (lf 8781559983183671934988) (lf 126457260597442) (lf 126457260597442)) (lf 129757540335786) (lf 3260783))) (node (node (node (lf 1409392645) (lf 119852807929867) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1035947767908565082) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 8560172038198548529174) (lf 16040714443) (lf 16040714443)) (lf 141303956185273)) (node (node (lf 1695903) (lf 7379562406379015110684) (lf 1695903) (lf 1695903)) (node (lf 1107989974287270054) (lf 16443441336) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 999919527894007962) (lf 828759099465662500) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195157)) (node (node (lf 120409073901723) (lf 126456722931776) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 7231844329804901122060) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 8560289146082511536176) (lf 131407277777123) (lf 131407277777123)) (lf 3244363)) (node (node (lf 123708011454609) (lf 918839883811356736) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668906183) (lf 6051252713483388846100) (lf 128107668906183) (lf 128107668906183)) (lf 13503584176538181550126) (lf 3473785))) (node (node (node (lf 319495) (lf 94564711235608) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 792710508485935116) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 7453223280784909303834) (lf 123709085556881) (lf 123709085556881)) (lf 2007277)) (node (node (lf 1712273) (lf 112161729380396) (lf 1712273) (lf 1712273)) (node (lf 105015911211163) (lf 134704671621200) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 972885282657959972) (lf 123710025195679) (lf 123710025195679)) (lf 3440925)) (node (node (lf 88521223397517) (lf 13691027532) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 8781397853597086302220) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1044957171689521246) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 15235063971) (lf 918844281857867848) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 828753600833699860) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7047094321) (lf 3473791))) (node (node (node (lf 1663115) (lf 105558753935384) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 1103512760522489876) (lf 4362477613) (lf 4362477613)) (node (lf 12544308434414017740820) (lf 8560199061995336056858) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204310388927)) (node (node (lf 14161240211) (lf 9371810775139363586092) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 6272559594774731063308) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556703776) (lf 891813892429758502) (lf 193520556703776) (lf 193520556703776)) (lf 3195179)) (node (node (lf 4228128799) (lf 17046683734) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 7305766414088694906892) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080093896) (lf 8781695136252470034526) (lf 136355080093896) (lf 136355080093896)) (lf 3408225)) (node (node (lf 126455515504802) (lf 9150566955237920948296) (lf 126455515504802) (lf 126455515504802)) (node (lf 12249124497688531386436) (lf 7674737328758622568468) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2007267) (lf 12482723851)))) (node (node (node (node (lf 1138821) (lf 918839882200645639) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1035947767908483158) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8560027923010472411158) (lf 5302214727) (lf 5302214727)) (lf 7986798679)) (node (node (lf 647185) (lf 102265050841116) (lf 647185) (lf 647185)) (node (lf 12416606359) (lf 1103509463061299236) (lf 12416606359) (lf 12416606359)) (node (lf 122610379350227) (lf 1071957877122252832) (lf 122610379350227) (lf 122610379350227)) (lf 3178765)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751483038) (lf 828747003226963980) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859747) (lf 1044936280431722544) (lf 1859747) (lf 1859747)) (lf 3178821)) (node (node (lf 53328528777241) (lf 918836585276473402) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453701) (lf 1044953870201847820) (lf 44535120453701) (lf 44535120453701)) (lf 893005) (lf 3408241))) (node (node (node (lf 4630814725) (lf 123152013983755) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 9372063002007264231514) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 8560226081394077073430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445854497302812360888)) (node (node (lf 2214731789) (lf 900805693018800156) (lf 2214731789) (lf 2214731789)) (node (lf 1107989973884518550) (lf 118760007491646) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101305037) (lf 972874287541518372) (lf 15101305037) (lf 15101305037)) (lf 3227927)) (node (node (lf 8043618172539944263818) (lf 13422461000) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115288670369) (lf 972865489837752332) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 118760544862278) (lf 131407277777063) (lf 131407277777063)) (lf 3457357)) (node (node (lf 8265006124671624773776) (lf 1035933474257272896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107132035269) (lf 828750302298767380) (lf 128107132035269) (lf 128107132035269)) (lf 17114718415) (lf 3219847))) (node (node (node (lf 13422952580) (lf 13422362648) (lf 13422952580) (lf 13422952580)) (node (lf 11879702699) (lf 792714906532446228) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 6494019610548032061466) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1941693)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 134705074339934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699612319) (lf 8560181053094384680996) (lf 140202699612319) (lf 140202699612319)) (lf 3178785)) (node (node (lf 103914386186381) (lf 704596) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624729795) (lf 7453250294686092181516) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 972886384317087812) (lf 7047274597) (lf 7047274597)) (lf 3473751)) (node (node (lf 12013887651) (lf 1008916274136907848) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 7674638249566820237332) (lf 120410282221763) (lf 120410282221763)) (lf 1657385142991847472) (lf 1138712))) (node (node (node (lf 81000833945388945089052676) (lf 1144019866924613656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 1103509462121775126) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 828752502127362080) (lf 65426780905495) (lf 65426780905495)) (lf 1153061708849987774)) (node (node (lf 10182728842672787832836) (lf 900814490185564204) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11732696719070832476190) (lf 7231790286609372577804) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 141302345490649) (lf 999900283486847014) (lf 141302345490649) (lf 141302345490649)) (lf 3457325)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (node (lf 112163408068740) (lf 7453367388276404027404) (lf 112163408068740) (lf 112163408068740)) (lf 16644907208) (lf 3539297)) (node (node (lf 7046832165) (lf 1117002666804543560) (lf 7046832165) (lf 7046832165)) (node (lf 121510062301387) (lf 972888580119150612) (lf 121510062301387) (lf 121510062301387)) (lf 2023635) (lf 688139)))) (node (node (node (node (lf 1204363) (lf 1008911876090232843) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1117015860944044118) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 882806692101259286) (lf 7449731143) (lf 7449731143)) (lf 17114783975)) (node (node (lf 1187979) (lf 10469670940) (lf 1187979) (lf 1187979)) (node (lf 16577405095) (lf 1103509463195516966) (lf 16577405095) (lf 16577405095)) (node (lf 122610245066955) (lf 8191291205416773091360) (lf 122610245066955) (lf 122610245066955)) (lf 3326221)) (node (node (lf 87421711769747) (lf 139650460008506) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028256) (lf 7453178237092054122508) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304034852) (lf 7674737344151785357360) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211591)) (node (node (lf 87046200935750735069642768) (lf 102261292974138) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1477237857751474244) (lf 7674521155976508391444) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 7315497005) (lf 3506545))) (node (node (node (lf 1613957) (lf 10469212184) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488437388) (lf 9372063005305799114848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 6272613645666841002010) (lf 6510223437) (lf 6510223437)) (lf 1007707)) (node (node (lf 5436088337) (lf 8486403079600620503068) (lf 5436088337) (lf 5436088337)) (node (lf 34638576050203) (lf 936857581996605510) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 882806693040783396) (lf 53332690034775) (lf 53332690034775)) (lf 3522841)) (node (node (lf 18143888236565) (lf 13422592072) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545776) (lf 7453223273088327909388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941351) (lf 999910180299456586) (lf 135805726941351) (lf 135805726941351)) (lf 3244369)) (node (node (lf 2617548835) (lf 8486484164185122619456) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 7674566191972782178324) (lf 15638012101) (lf 15638012101)) (lf 7449976937) (lf 3441021))) (node (node (node (lf 1138699) (lf 14630469656) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 936830094205911060) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 8781415875692177211418) (lf 5839167571) (lf 5839167571)) (lf 69826438225983)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 130856380227694) (lf 12685107373) (lf 12685107373)) (node (lf 9371954918371161129118) (lf 1044953871812460580) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326241)) (node (node (lf 8117288054694580748428) (lf 15435874388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 8560054939110678544396) (lf 15235375299) (lf 15235375299)) (node (lf 8121032805) (lf 972891882009526342) (lf 8121032805) (lf 8121032805)) (lf 3440987)) (node (node (lf 94569074278532) (lf 981894675970048072) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 891813891221798932) (lf 14698504387) (lf 14698504387)) (lf 974947) (lf 864776894657298443))) (node (node (node (lf 95118293082253) (lf 123151745450008) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 936836691275677728) (lf 97318457409680) (lf 97318457409680)) (node (lf 136354476007624) (lf 828753601639006240) (lf 136354476007624) (lf 136354476007624)) (lf 17249067233)) (node (node (lf 10470203524) (lf 1116987273641623596) (lf 10470203524) (lf 10470203524)) (node (lf 140200686117051) (lf 972858892767887372) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397716005191888) (lf 8560226090190170095654) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3506491)) (node (node (lf 10805829783) (lf 136354475212896) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 7453376395475658784780) (lf 56630687883331) (lf 56630687883331)) (lf 15906463915) (lf 3457381)) (node (node (lf 1400875) (lf 1008918473160179788) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 8781587009179482718228) (lf 130305886871693) (lf 130305886871693)) (lf 1728691) (lf 15033524320))))) (node (node (node (node (node (lf 155659) (lf 16644137080) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 1144026463994675276) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 7010456384819777716246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2040053)) (node (node (lf 112711552835717) (lf 126450683117592) (lf 112711552835717) (lf 112711552835717)) (node (lf 1532083) (lf 1044923082735419424) (lf 1532083) (lf 1532083)) (node (lf 136354476007624) (lf 7674638256163890004000) (lf 136354476007624) (lf 136354476007624)) (lf 1157564758855778496)) (node (node (lf 10256777031044682629126) (lf 1116987273641754668) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819325103) (lf 7010438364923710062604) (lf 12819325103) (lf 12819325103)) (node (lf 9445746396616225063072) (lf 936849888971980842) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375425)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 972888579582279692) (lf 127007486189767) (lf 127007486189767)) (lf 130857723248842) (lf 3424615))) (node (node (node (lf 1597603) (lf 1117004865827602443) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 1008926170010091610) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 8560145016600784257046) (lf 16040730831) (lf 16040730831)) (lf 1693419988264583272)) (node (node (lf 1433739) (lf 126454307012636) (lf 1433739) (lf 1433739)) (node (lf 16577454247) (lf 134703329247300) (lf 16577454247) (lf 16577454247)) (node (lf 999920078253867162) (lf 7674593222366639472676) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293455)) (node (node (lf 120409073885339) (lf 119859653066816) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421857) (lf 6051252709085342334988) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 8560226095687728234544) (lf 61029808136231) (lf 61029808136231)) (lf 3408201)) (node (node (lf 106113677893777) (lf 900825484362317888) (lf 106113677893777) (lf 106113677893777)) (node (lf 119311039013063) (lf 7305604288900155785236) (lf 119311039013063) (lf 119311039013063)) (lf 8523735143) (lf 3408249))) (node (node (node (lf 13221666949) (lf 11543085080) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1103463281961631756) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 972865490777276442) (lf 123709085573321) (lf 123709085573321)) (lf 2105581)) (node (node (lf 14026940557) (lf 102266124582956) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559979) (lf 936859781019861066) (lf 105016045559979) (lf 105016045559979)) (node (lf 105785658228184424664121374) (lf 1071957877390688292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293467)) (node (node (lf 1279039888305635340) (lf 13690912844) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 7305658327697637818380) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 122060287705182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424597)) (node (node (lf 11208532131) (lf 918844280784126024) (lf 11208532131) (lf 11208532131)) (node (lf 8560262142083443769540) (lf 828752501322055700) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315726417) (lf 3383707))) (node (node (node (lf 1155211) (lf 17046683672) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1103503964429336596) (lf 16040583343) (lf 16040583343)) (node (lf 119860928987282) (lf 8560172040397571784730) (lf 119860928987282) (lf 119860928987282)) (lf 141304358887647)) (node (node (lf 12013723795) (lf 864785693166534700) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 5903624713299868942348) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 7674638259462424887334) (lf 193520556818512) (lf 193520556818512)) (lf 3375401)) (node (node (lf 1302559) (lf 819286) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 882806691430170636) (lf 55531042054213) (lf 55531042054213)) (node (lf 991337) (lf 8560289163674697580624) (lf 991337) (lf 991337)) (lf 3277151)) (node (node (lf 10847144907794593103878) (lf 8265123239698251857992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 7453367392674450538516) (lf 42336231399437) (lf 42336231399437)) (lf 679987) (lf 864785690750451723)))) (node (node (node (node (lf 548883) (lf 981886979388424203) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 126450683117652) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 6125057705276382412822) (lf 5436465223) (lf 5436465223)) (lf 8121147479)) (node (node (lf 7527046280383705464964) (lf 7527046286976412385308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 1103496268921569316) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 891813892027105312) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3482023)) (node (node (lf 1261025489527685140) (lf 12482936890) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200551866527) (lf 6051225687487578062860) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007363) (lf 936849889374634032) (lf 15504007363) (lf 15504007363)) (lf 3506497)) (node (node (lf 1318945) (lf 900822185827434554) (lf 1318945) (lf 1318945)) (node (lf 126457663258823) (lf 972891878117212172) (lf 126457663258823) (lf 126457663258823)) (lf 130857051963562) (lf 3285391))) (node (node (node (lf 2483134469) (lf 123151745466379) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 1117012562409193562) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 7674737329858134196246) (lf 14966972615) (lf 14966972615)) (lf 141303956054201)) (node (node (lf 1695919) (lf 864776896133988380) (lf 1695919) (lf 1695919)) (node (lf 1107989974287270038) (lf 134705074077790) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101305051) (lf 7231916400593078714404) (lf 15101305051) (lf 15101305051)) (lf 3227925)) (node (node (lf 120409073868947) (lf 136352327729216) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744817) (lf 7305631306099873546252) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 936856486981271620) (lf 128108608643239) (lf 128108608643239)) (lf 3342667)) (node (node (lf 864779649745649808) (lf 9371864829330008408128) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270279) (lf 6125039689778361270292) (lf 14564270279) (lf 14564270279)) (lf 17114718439) (lf 3506553))) (node (node (node (lf 581639) (lf 1116987273641295896) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 999876090942701580) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 6272640667264605274138) (lf 123709085524113) (lf 123709085524113)) (lf 2007261)) (node (node (lf 11879587985) (lf 11543412780) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 118761215451216) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 8560172045895129923620) (lf 140202833862863) (lf 140202833862863)) (lf 3473693)) (node (node (lf 121506840682651) (lf 126457528238156) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 828755799320117260) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 1071978769453793374) (lf 7047274597) (lf 7047274597)) (lf 3359063)) (node (node (lf 11476983971) (lf 8486421118188385828936) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 7674593213570546450452) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1657385143260479568) (lf 3506559))) (node (node (node (lf 1155085) (lf 105558888153112) (lf 1155085) (lf 1155085)) (node (lf 401453) (lf 134702523662358) (lf 401453) (lf 401453)) (node (lf 1531287650685190164) (lf 1044953871141371930) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 140203773386943)) (node (node (lf 7748434236364146507923) (lf 7527172396562072010796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 6493920523659648335884) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025212121) (lf 909828290939273254) (lf 123710025212121) (lf 123710025212121)) (lf 3260715)) (node (node (lf 6375612447) (lf 123159932829786) (lf 6375612447) (lf 6375612447)) (node (lf 112163609419970) (lf 7453340366678639755276) (lf 112163609419970) (lf 112163609419970)) (lf 16644907238) (lf 3440993)) (node (node (lf 3288653861) (lf 1008916274405441608) (lf 3288653861) (lf 3288653861)) (node (lf 12249124497688531386380) (lf 972886381095862292) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007251) (lf 12885426187)))) (node (node (node (node (lf 1204357) (lf 918839882200645643) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1117012562409111638) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 828753600967917590) (lf 6375989323) (lf 6375989323)) (lf 17114800375)) (node (node (lf 385031) (lf 105563585773596) (lf 385031) (lf 385031)) (node (lf 12819308711) (lf 1044925281758674980) (lf 12819308711) (lf 12819308711)) (node (lf 122610379350171) (lf 7674701306558673305632) (lf 122610379350171) (lf 122610379350171)) (lf 3195149)) (node (node (lf 85231410240267290920763402) (lf 12483067962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 7010456379322219577356) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 7305793455477668479024) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 53328528777233) (lf 9371864826031473524794) (lf 53328528777233) (lf 53328528777233)) (node (lf 57729259987013) (lf 8781695091172493295628) (lf 57729259987013) (lf 57729259987013)) (lf 892973) (lf 3441009))) (node (node (node (lf 1155205) (lf 1117015860944044039) (lf 1155205) (lf 1155205)) (node (lf 8707655931444491223180) (lf 1117015860944076896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1044953870872936470) (lf 1712209) (lf 1712209)) (lf 9445854497302812229816)) (node (node (lf 3288473613) (lf 900805693153017884) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 1103509464806129726) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 8191147092427720228900) (lf 15101304989) (lf 15101304989)) (lf 3277079)) (node (node (lf 8043618171440365453450) (lf 13422477384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197695665) (lf 6272631652368769122316) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288199) (lf 999907981276201030) (lf 135805324288199) (lf 135805324288199)) (lf 3490125)) (node (node (lf 1008911880453079184) (lf 1144019866924777536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027399365) (lf 7010483405318030360596) (lf 14027399365) (lf 14027399365)) (lf 17114718383) (lf 3375485))) (node (node (node (lf 13422952580) (lf 13690830872) (lf 13422952580) (lf 13422952580)) (node (lf 11879702695) (lf 101165002874900) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 7010528444612839030810) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1810621)) (node (node (lf 1543675923) (lf 11543543852) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 134705745428584) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621479630) (lf 8560199067492894195748) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211553)) (node (node (lf 121506572230797) (lf 14630469716) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 7674611223571009454092) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 972891881875308612) (lf 8121032807) (lf 8121032807)) (lf 3490135)) (node (node (lf 15235113123) (lf 109957874352200) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 972874286467776532) (lf 13758980291) (lf 13758980291)) (lf 1657384043480219696) (lf 5637341195))) (node (node (node (lf 81000834017446539126980612) (lf 109956934729752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 936833392740794394) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672326) (lf 8191093047033168429088) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1153061708313116862)) (node (node (lf 10470203538) (lf 918828888695078956) (lf 10470203538) (lf 10470203538)) (node (lf 12953575611) (lf 7305577262904345001996) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179297) (lf 1044936279760633894) (lf 123710025179297) (lf 123710025179297)) (lf 3522861)) (node (node (lf 4228112407) (lf 139652607492186) (lf 4228112407) (lf 4228112407)) (node (lf 112163609419908) (lf 7674728317161321299980) (lf 112163609419908) (lf 112163609419908)) (lf 16040960227) (lf 3375461)) (node (node (lf 1333122667527847972) (lf 9150620998433449492552) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912724082829) (lf 972891878654083092) (lf 114912724082829) (lf 114912724082829)) (lf 2023603) (lf 704523)))) (node (node (node (node (lf 1335435) (lf 981896874993221643) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 136347495727190) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 891813891356016662) (lf 7449862223) (lf 7449862223)) (lf 2089207)) (node (node (lf 1302673) (lf 10469687324) (lf 1302673) (lf 1302673)) (node (lf 16577405079) (lf 134702523875376) (lf 16577405079) (lf 16577405079)) (node (lf 122610245066907) (lf 8560226086891635212320) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 102815008792731) (lf 109964048269376) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187619047604256) (lf 7674539165976971395084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 972886382974910512) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 87046201075363972919820304) (lf 981886980059775034) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455614661) (lf 5903651739295679725588) (lf 114912455614661) (lf 114912455614661)) (lf 1941709) (lf 3539313))) (node (node (node (lf 10000375941) (lf 85767544340504) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1117019159478976612) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 7010483408616565243930) (lf 6510223433) (lf 6510223433)) (lf 1007675)) (node (node (lf 5436219409) (lf 918820092602056732) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 134704671539270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 891813892295540772) (lf 69825498701915) (lf 69825498701915)) (lf 3162395)) (node (node (lf 18143888236557) (lf 126457259802696) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545760) (lf 972867688861040652) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 118761215950928) (lf 131407143297191) (lf 131407143297191)) (lf 3260753)) (node (node (lf 2885984291) (lf 8486511185782886891584) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 972865490374623252) (lf 128107668971721) (lf 128107668971721)) (lf 7449976913) (lf 3473789))) (node (node (node (lf 106507) (lf 15033171992) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 1103496267847827476) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 7453277323980437848090) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529118)) (node (node (lf 10403094675) (lf 9150422824656682041388) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 1103509466953613406) (lf 12685107357) (lf 12685107357)) (node (lf 1144037465621381278) (lf 8560289139485441769508) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211559)) (node (node (lf 8117414157133615939732) (lf 16643981396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8338874188302428700867) (lf 8781415867995595816972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258185) (lf 1044953874094161990) (lf 7047258185) (lf 7047258185)) (lf 3490139)) (node (node (lf 11544076450) (lf 1008916274136924232) (lf 11544076450) (lf 11544076450)) (node (lf 8043708269824413548682) (lf 936849887495585812) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974931) (lf 918820090991050763))) (node (node (node (lf 112710479126669) (lf 6711574552) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 936836691678330912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15034163400) (lf 8560036935707285307424) (lf 15034163400) (lf 15034163400)) (lf 17249067201)) (node (node (lf 1237015) (lf 981879283478380588) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 8191020978444014092300) (lf 12953575583) (lf 12953575583)) (node (lf 8302034753247350751392) (lf 8560289140584953397286) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522875)) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 7674737324360576057356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040878283) (lf 3506533)) (node (node (lf 90067113590792198824411146) (lf 8265123241897275113548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 999917874464931860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1108019663920054450) (lf 819211))))))
set_option maxRecDepth 524288 in
private def p26484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc36847838f361e2239ac79b0e691df63cd877c8bd31f1c2f447418f8e1e0a382c7050e811da63b487908ecf1e3c3b346db8f1e1b6a38bc7b50e2d190e3e186428f7b1f0432147b98f72190a3d0c7bf0c851a263de86428bd31e842f440138d12004a759c2bd02e6092c1784e698c7a39a2331c63b0cc537660358dd89b9b181c6e64da58c0e36921efc06d07bd023e033808e842701ac1094d8180d63602319c6070c650236033808c8117019c045409180ce024231ac6070c6918e630386388c6f181c31b4d7380d235ca099c069026504c60348130826f01a409b4db186aa36c26ccc03b1b31367e0668d9e80ab00f402a4eb18cfa1962757c2671c7d1bd6289802882bb1e6c37a415b82ba195c0ad4ead8b460ffa755c0370182014a101c06104053aa60c084f703611b1627b81b28407046c36282029d4f13dc381c18109bd1bbe6dd84de8d8b1bbc36243438ed21c0a19dc3430c960cea397c7050e5d3a9601d8dc68d7f1ecc35f410181ae04340804ea384763a8606282809d3f01a40c38e969d3b05f405846ed813e028c27046a58dda080a04dc6a501353a6e01d8da09d33034c21180b09d2f034c74ac425016138b671680769d27042c00b8da09d23096c1404e5b8f3e1c4c38883228343396c0d04e8f86960f3a746c0d31d113a2e38e872b8f6a1caa744c06b04aa02c270ec09b1c3a040a743c25701613a1605180af04f93a0e05182808d531aa404d4e81813e02ac13e470181361a943c7870105e11a7e34f809a85eb0af417a4e7f8d6a1b0a73ec259055939ee0858189055939e606e8e778316042a195c32b057139d6079890e9cdf05cc0308e6e8e331e8c38c4e7383c239c60e482388e4b1c143924e6f85e2045c363c7030ed21b1a716ce2d013507760e481dc8d431a8404d4e17857a026c70b81169cdb0cd415c4e6b818a09e20ffc2bd03fd39a623084bd091d399e25e8a389ccb0614731c259062939660558e589c9318047244e6181be059272fc26d06453976174831a8df71eec37d4e5b8d6a1b62377c78f0ddd396604f82809caf033c140469d8e821c1434e4e55808a03e2729c257050139463d4870a9c9f08ac13e46278c4e393632187a70f761ee2374c79b0dd1392e04f8e228c53180422f86289c93182c3134e478f921d6e3dd875a9c8b09cc18d47a98f561ea2353c6a70135390e3ab87730f9d1d163dd87448cc7184c26086629c8315446bf4e3f884e02c2715c43309b938560608e2a8ddb026c70a86ec8dd71ecc3754dc58076371271ec1c10a4e079a370c7a30dc138ee02581009c73012c04d8e1d020d1be63e386f89c6f034427d81b68d2f1ed434b4e358d26198a3bbcd770eed38ce3da86ec9c6306ac1a24e2f82d204fc04d80751c5b1a7c3d986949c57019c01b808a8d1b1c9404d868d0d511a8e351809a9c53026c1c086a30e3f1e8c38f4e27869611cc1c24e2581b6386a6cfc03b1b3d388e01c80529c4301b470fc4210161386e70d809a8d6b1e8c35a4e1d8d6a1e8c3514e1b8d4a36dc08046b18f661ac270cc78f0d891b063da86c08e371ecc38d4e178d8238563da86a08dcb0cb418a413580d204d2371c09f04f11ade35b878f0dc51ab63da86ac8d171a2c37241e3806e014a0efc1df0032078a09cc06901ca04e2709c2631c23071c0f647998ba21a3e34787989c1f35e431243b7807a0eda3e2c6610d271f1434987b78f6e190a706c069027137760e881d30bfd1a4617184b91bb918a6235874b0c521a443d74e0b832a13a2704c07f0811051608a81449c0f09a418d4e058c0a11742354e03831a0c54700c0af09bd37a632184eb1bd21ee26ffc61b0c0e1a0c15b86369bfb13a46fdc7710d221c3c18e4df9839600a26fbc19b09d137d62748df38c0a11743b7874708d537c60cd831c9bdf09cc6c74ded89ce37ae3a28de98f761db26f3c63b0cc5379630086289bc710fc2734de18d9a1d1e3d587469bbf185c33946fd8ebe1dcc37e47438e861d663e387588e9f11dc3a187c70e9d37760d3807f02c136262f68d889bb70b8c32c4dd984be084a6ebc59f1bab12c41ec83fe9ba718ec32f85cf1ba31f143e387929b9f139c22cc7a90f561dba228c451014611626e6c67b0c69372e302845d08d1372617e82d29b8f032c0294dc5878a0162278c35509e1370e16e82d69b83027c05184d89b7f19fc6dec2e10cb136ee05180ad036136e63908db78f1e1ada6dac0a9005136ce2c986030a3a0736321877b0f561ef20e5c1cb039a17fa6d8c429071136be30b84d69b5b10cc0584dab81c6119a6d4c4b50809369e0c084d89b4b186431c4da3804a03ea6d0c0c900a5015606483bb00a91d863d98760837312d420441b38372027c0d94d9f8786015a6cec6070c2e18da6cdc42508ad366606580569b2f0ef402b4d95819e0cd41404d938c2e18742b644f984b616ea278c06d08520f7a26dc4f909e2196226bc4db015a135a6c8c42307560e2a1dbc0cd076e01526c7c64306361ee43dd87089b1b168c2f78d8b89720b9432c4d8985c6361e25c86589b0b12346c1c6430eb21f1c3db4d81839e084a6bfc6010c4e146c6bec7a70ef31eec3bc4d7b843e113e32186f50f361efa223c447089e02c26bcc7a51aef1f1c3e24d758c02183c3144d7381da04ca6b8c63d097a11842464d6f8b2a0fb2312c6010c49) (q (ReplayFast.packedGroup 6 0x19c7f783bf077210027f7c0a9013a01b40338021002a115c1b984009fdb3e242744feb8892141a7f2c06d00ce008400a859f1fc93fa6033801d002a01a407c81629fcf12e42024fdf895e3f7a7f2c407080a11241b94fe380ce01ac7e682329fbb0b8c03380691fb93f865d6813f15d13f7e0368069099612a27eec4b7035605827edc45f08d53f66033801d002a01a407c815a9faf19fc33a452d8a5a17fa7eac7a10d1e173a7e9c2e100ce0054035801f1fa3078411d47998f321e827e7c7a10efa14627e6c015003e07827e5c7a10d1e174a412c5950b2620927e4c63f0e653f1e2ca87bc9f8b12fc2474fc3828604f458f4fc1814e027413e4fbf8d1e1e82799cf330d113ef67a884689f77180431287a71f731de439985e10a352cd60a08b349f6f09740e781ec9f6b095c7084fb383aa075c2ff4fb18eb61db42744faf89be027c22a4e8b9d160f3a7d6c0d308a93eae03284170d3d3ea60628229011d3e9e30886609f4b05fc0584fa3819e3e860c080b09f3f10c41c74f9d84aa09f27cdc255044e07241094f998b263da27cbc45f091d3e561f283e315e93e4e1388d8e9f2317447c7c68f0f59391e723848e9f1b122c1e54f8b82e2036c08b4f898ee21ef27c3c06b04be02c27c2c59f0b113e0e0758e0c9c3b012c70e4f81809200a27bfc67d0ce13df628786210bfd3dee12081bf042e08027bcc41d0a420e027bbc2cd1bb13dd61178283818a023a13dc283014209ea7b9c2f7050e0b427b8c4b9011205927b7c5670ac2260a7b6c5a70ab617427b5cd770cbd3da6285851a9ecf142c2f44f6589823d8e33184e91ec31dc43e740fd8d06196207bc0fd002e03da7afc5930f6d3d761748f5b8c861bfc1614f59841a2c4a7abc4330b750dde2d0865886df0dbc00d83769eab1e8434785d69ea7031c0474371869e0dc27a8c74b0f793d3e25f84e89e9b18ec3994f4b8e8a1de428c85e508d13d261b483f09e8f11743a284689e8b0d846eb4f4385d20b0a7a0c20d1b853cde79b846a9e7f06ac19f4f3d85ce0b4a791c4b11e453cee3b684e69e73170432f4491897e124279bc74b0f5e379279ac06100ca3c4c22f875d1e671d1c2354f318bce0b12797c60b1bc93cb612f83149e57066c27643ef887a16541f74f2988d611a4078836102ca10240c7843709d93c9e2fa84a49ca30b7432c41a99ca20c720d2c1a9034a02c2792c27104453c8e1ec84a49e430b9c18e4f1f841a162278ec6430bb6379278dc20d05a13c667268de49e2f018402f8f158332051a789c45f09253c4603380c301613c3e25c869105c602c403381609e1b195432b83fe9e1712c42554f09869a0e841c44e958d2e1c726dcc18101a23a523c4c04b08e61e246dc810680e700b402580b500e60404783c6b10d2901ce0a180729e0b14342c34701848a0c643804f03896e0592780cb8d0a4e2df277fc03701193bf60c180e502613bee2d184069d6b127c6b945058146143475a44ff8a0a192427f4ef984b209f26cbc03d1b2d3bde05c803107d601da77ac131026a03b42524ef384fa02bc2294ef1807e03e2777c3c100b51bd628a86f49ddb122426c4359884a137a14ac295053e0d5e1ac83570bfd385e031824b1c2d1a96031824b057a1a9227dc4fb08a13bae21283c108ad3ba60be810a9dcf034c1404ee588221a7a198c3310cb13b8e2cf858c9dc316d43384edf8196388a76ec01700a53b5e18a82df1dad09e612d82789db70cb412c8e569db30af40b981169daf0a1c16b42fb85f602c276ac259031a3a5a769c18d1b593b462dd8ecf8a1a1632766c34706fd3abe0c48eae8daf067403a86970dad3b2e1a883729d8b10cc7624ec9885e0e426d6c2671b593b1e217838e9d8b19bc75a4ec3804603e2760c3eb00e93afe1dd80589d7b2df42928b8a9d77108c1c44eb98c62120a75bc473020d3ad613385ba9d1f00ec0294e4b8a4a38f61a38380846f1c443214233846e19541194e358b261cca717c739088138b62cf86589c4f008c07d4d9d869a0dca6b7c5a104711f1e2c983538c861c4418e435186a60d442ff47c382ea1a7a3e0c67b1b391a4e349865e8f7f032471147bb8f7a1ee63b884e68f6b392c08547b38e6e1ef22b9c0dd02150ace318857285570aac2fb82b28f57017c71647a38c7638d23cdc0b51c5d07fe03181fe8f230194747478f809e38f23c4c4171c4d04060b5810083c7032c0f144918c7a1242246c63d0919045e030811680ef017c03b420180c6080208cc0610231046e030811a8703013c1c0407380be01ca1e6c06507990dfe027837e870b013c1c24383809e0e0a0f3c04d03cd041e02581068207012c0814105809604121e5c065079501d602f807480f3017c03c4787887a35ba237c60508dd11b6302846c88d7181423543cf80ca0f3a32fc63b0cbd0afe31f82be892718f4249448f8c7a123a162c63f05890b0e31f82c2858318fc160462b8c0218aa234c60508d1198631d86608ccb18ec332451d8c06147228cc6030a31146e301851a8ef71eac3c347538f561d4a35dc7ab0d751dce3d5877a8e671eec3dc47298f761cca378c7bb0de11abe3d186ae8d3f1ecc34f47138f661ca2388c7130e211bfe38986fe8def1c4c37b46d38e261b4a35ec7130d791dc63b987708ebf1dcc3af47578ee61d5a3a5c7730e951cde3b987368da3) (ReplayFast.packedGroup 6 0x219a8a5c5eb0bda1502859c2fd216545260f78aeaa26f44dc3bf47a58982197a3a0c7410f493906285860d1c81381e1738e06a28f1c4472f5145894617fa7dec6051f79450e0c78322a28306640c9885ea27f185c338502786b6409a89ec5ef0cb144ee16d828705ee0b4a89cc45b08d5403e2a8900ea26f1d2c23751358b32404a899c30b0c3e19d26fac4c11be944c62608feca25f00f41e350b3a16619d2896c28706120b42895c60b0c2228fa894c1cd0a35449e2108456a24b18642a5448d89861232509c4c11425448e17080fca243066488fc43f09d9447633d90cca237097c88cc1850629445e83783229e771d6c79d50fb8b2643ea88ac025003603e2889cf290c5544460118e0ca21f112c058510d8c0e1a0432c510986164422794c4b90f4e1ebc3a287711e51442e33f8670a213187c33c51078e961dfa882c61d0a95440e15791018306039409950ff81a2115a33bc2fd0ced43f62ae85d0a1f7157472650f98f4e18aa87bc50b0a9e164c7e750498c22412287acf990ba243ce0f7852aa1e318642a050ef97c617145ef4d0f9a1e32142728d128e87117c789874308d1286e2618a1aa1db1d643b550eb80360782874c5eb0cb1439e0bd83409e6f117479b50e584ee08f233bc67f0ced03f630380fc846f08dc18f50e3815606da22cc4590c553d8e26082e903323d8a870c3671b95437e2a585430ad60e2286ec44908f613f27b3c6151ecd3cde3078f36a1b7012420450d9889629b61b6840894cf407c7024a5994ce296432e8a6ca1af1804302895e9f4f169c7d350d58c761ccc3d38e48a1a709cc7aa50d184aa0a02867c7a70c4920f60cd883c8cef160c33b50cd8c2e19d278cc63b0c163c62726ce4d0c55432e2608e0ea193183c78c4a819502139456a501b896e406a70bc1731c2d1a960b986a4a027154480946d7816a1b5a7e8c64d1fa1417e308905ea18f032402d4faf884a3eba3c4c1790f110bd612582f49b5b019c6d650878b42421a03bc02f00ed40ae0ba902aa00b12c48024ec181723b020ffc24b03fd431620a87908f1f09343c750bb896642ea849c40d212542360c3908ca187061c8385063805a418a82bc4b920ad3f9625a8fe4a183039481b4f998a9e3e62080c04b0201372616d8dc8a14f19fc853449f830e127a621c67b188542fe0c38eb49bbf19ec6ef4d8184ba360285ec5e5092542ee09384a8a17310cc13080b0a16f10f427350b58c7e1e82859c5f705a142c61348340a15f1ea431250ad8356402a855c44f04451bce0c782690689088611085a104de1f92110c5910b42167c11087e50ffe1fcc37981db0ac21dcc855851c8443164402f8063044142ae1b487f4844316843f287ff03b60882854c2fd0ce5429e180902ea14b15540ed859b1ed1428e011801703c142862c98518a13f031c04850238866063433784dc966b07048114b218cfa19d22b2cb21166a311a2acc55f0ab2159451f509d81960a0284dc5690ace27d24fbc54f0abe15744fb509993ea155c4f950978f2e174224fc0ed093d36b60608daca12b0f048104eff81823bfa0eec22703b9383e3058e0f0cbd424e1a483e3079540d62999034a12303b42518e0ca11f032481e508d8856128426e508b8b3e144c1eb8586a113222c0ed88a4a10f083411a508584ae07b2841c04301154206065903ca0ff016c02c80a320fb006c1c4507b8b321462809c60d0a16404c31250798972059283bc623090541d622f84689af3197c6bc8de48daf00b436b4f899f1213b2839c4f31dd941c625081329643050c09e8b20a0df1dc4387506d8bea17f415a506b86960f32834c17908e6040a833c5930c8541962588404a0c7050c05a80748daf050c36b4077843a01da830c72b07990cc619b8330a0bf169c294505d833213b2621c6170c6517a62d78672838b049c14382d2838707140e185e88e431c8438f8db70d46001c081479b80c21e6a2a4c72b0dbd15162a485f30a892cbe0b58c3a96372c6c6218141165d2c6e0a1813d1635416e305865ea0b30f642c350578b460224204505585be0c52829c34b0795373630b8dcca0870b7c8214ff38b363fca828c5931fd93fee30d82b71ff5413e1398322820f079c35b8106a09b34dc2938d4e9ed73dac3b5504b8f72379a824c5a70cbd1ee63dc87cea08f0c6c822c7110fa13dc61728f70a08712cc093815ea08312cc32c503fa00e3cea7e8c6511fa140f61e2805aa077160c2c28540a0730a1c16e82d2a06f060c0855021806e408275fc03d1d7d1c6638c872ca06b10c41c550338b6214342a05031869e0f7a817c61f0ce5127e24f8e0ca05b022c0478d8785be361a815c48b023540a60b880db020d409e1ae85fea04b02741a780470051408e12481e6a043030402b41a9835218aa80fc7470e1540760d6844d0a05406e17281611e06406606f8e0ca02f044c1604f7385b63dca80ac861114a03cc4ad50138f4e1de428c501185b61962807c60d0c4936f63428dbca01b00e402c500b896e140a7ebc61f06023f5a804c17f1f0d401e2c9855f06ce3d2a802c3d9080d1ece3d98786a0070b942d18089047108962cd81db04da0892767c06d00d63b3a800c33d1fff09a42e847978ee61e5a7fec6191ff71a0c31a4ff981e638127fbc2e70ce53fd610e8b4e9fe7076c28e4ff18876173a7f7c4b900da))) (q (q (ReplayFast.packedGroup 6 0x4a7e20a834b06fd075e10981d70b0d3ade0bc8eb69e0f418c7838100a53b10f46f451b585ce46d294dc50d1e3d1ece2ca87b2a533411492852979bca1ec494ac711209d4a4e16f82d2a5230f242c3528f8c023f22946c1151cd119de33b84a4a1eb117423b42bf8df60afa0e6c1cd20f53e3e7c786249e370b7478d477b8a16164c3e487cb0f9a1de43bd868f21e94a2e78f820d22cd3c7e2d08f1ea1bb12d486e42f582e60bd2081c10d0205466633f91989df7022477d4feb896a3faa90ec4b3243942b634290ac9b5b06346d6508785ba421a03bc0b700ed40162cf9004a19b19ec8665229896648a2828c0dd1dd1386e30190508e43012c70d470182da1c02201c04b0e41100620186530801040e0b581029bf300ec6fc515b8c06456a7dcc6031f714a2613b8275016149fe33e84af24fd4a1e1738e44a19b185c3388267219916e630e85b90ce54a162688502a44f034471f431f84e20c7a6f0c557244d051622f80f308d637840a25283867a4a0612d8fa286070c1418180b0a4ff132c281519985b6466293ec19909d1439603e90e4a4f700f402c527980ce01b4203527780d201b425552758bea17dc07751af85be01a403580a5014e3b5c8d752738182023a938c2e9121514f629e85fea4df0b8c0d58f02a4db18842a3526b9e5a05fc0c28160a4d30284871526782f63832932c16502c2037c72a52638052048c8d0526189821eea14fc29f0bfd497e0c3815aa4bb18fc48e525b82fe49240db519380d201ac16b4ff58c960592680c2e9232532a66808ff5195144468888212a1ab01b486a44dd89ba423492cc18d05a548a60929228a4af095412d85888dc702ac3714ec180623b0292ac1851c1943561a780289cf7180486a410381ae040a1adc35b07bd28ae73d82b0942f45a450b84c11455494e13181ec8d8f036476c86c705e94946174831ca49f188492385fea49b0ac4925c0e90bfd4926050809f0629491e14492469ad335ac6a9865d1ad1491e1458028a48b09940f652439a16354c15e8c6e9af3182c6bc5241824a12aa91fc189062948f60448fe6a4770ba415f5239808e03e291bc61b245d48d625b910ca467038407185fea463028c05681b6a45f0a2c156522d82fe0c5277dc4b91df548ae25984a49a5f18c469746a583821a9280dc07d02c106960d280b100fa406a914c465094d489e2ca8626a367189472491b2a44b10fc21e89ca85f708347b942f985f20bea911c5a1096e36f2910c2e500fa09dc11c521f84b619ca897d12f00a5487609384aaa437344469f85c51a9548660ed88f8a42f183c313521588be11744dc52138efa14728e3d1c70f6d197e3098e430cbd484630c868108f6483e2b586329c8f184c26184611c8e197a7f5c68108f63faa906c2df061e047c169520b86d20d9c4e55191861a46441684445889a111405850c98c024322904c12705a5390e7218478a40f049c89d469d8d3a1102902c4bb0b4a19e2901c60321f548068c380b0a3ff0de42a051d18f021de43888795063647442e851fd821a11e28fdc67b219a478c26c51f9810a41e28fbc7731f3147d621e8f88a3e709cc2b085d0a3e31c2472f4f6b9ed613a272dce5b0bad47be35e8774a3db09c47c991eb8e6645be173879522de377a81fc43f207d47a60648164a3cf09846ef51e584e6322a8f1c67b1bbe10cc8664ec380323b0a8f0c42b09b1443e221910e909b066c42651df887a3d528eec4bd09d1476e1b4907523b3441c28e51d788760fb2778c15f1de205828bcc2df22f13eb6347870c84ff3eb406980af04fd47562d284bb21653f2e1388fcaa3a718743394fcb9f96363c8e8c5a505ce377a8e7c10d09d13c663008f18a39b066c8a3d1470c85472e13785d0a39309c43cc4fcb84e23f2a8e3c759091d471626090488f3b1dc43ce51c385ce447247dc27111f5470614b82d0a37f09c42e851bd8046009c23351bb84de09cc47251b98146137a332c7330f9219928dbc7ad0f0614aa8dac4bb0ce9373e6e78de49b07360c7cb4fc588be3f1210fc26f043d46ce3068988a36311747de51af80d24682146c28d05a146b608582aaa35710f421f8932a35339a425e8f3aa34f10ac21690b2a34b46944bb84bd12d9469626084bf12c5468e16f919705a605fc0af4e4d8c0239328d0c2d305aa01ac146519f80d201ac16a519d8866369a146c28d051e00a28cdce850681466617e833ea32f057c0b180c3036d3c763d88f1ca32b101c0638456a32709c418d519184c219ca8c7c6470ce54636168918b8b0217fa8c4c67f05fa19d2712c04b1c49416e26087b920b5461e0d38340a30b169c6e95183a08e19828afc2f7050e457a8c0cf911c9145fe2188388a2fb044c249448d88c212328bdc6130cc145e60939177850e0c2c1695175850e0c2c16851738c7a454a8b8c7330e120c8a8b7c5a50ba145b62608e0aa27f19ec89950b38cf644fa33bc2db0cee19fc859516b8ebe16643de4a13897e284a288c5110bfd45a626184bf1439189e3008626a2cf17ec1684f1580e23c528b2c287060e0b4279ec1131e79458e303828722c3186c2ff515f82160ad28aecdcf1c910b6614382d8a28709a48a1515b8b361cca704c4b91c111d0e1b48742a2b3181439951578b320da47de515586ce11a28a9c45f1f7945461b48f4aa29f130c50c514d81e6) (ReplayFast.packedGroup 6 0x3e02961d35f15e13de61c08f790a3e14945818aeb248a452600c80528e5b173458045399b2a02f40c7834b009e103403288b315de365c29c872d0d46059c0b6816f02d605a45798aff15c62b9420685c516060f3c24491010272408c781c2df1e0522ce8408afc8a7310341a5871f0702147c94f80bd009e01946cb853915fe05bc27284730d3e026c57187390ece22cc86085c50142028c5728b030b76122c32d84c68a7314e40b5816915c6430457245399b2e013c032840d017a1a84395869f15fa0f146e28ae90a722bdc96184e31d7e016c57a809f01463bb484945399d8e14e48a452c3881a1ce475f8af51f2a0e542204d97847e0904121824715da2bac9618b029b2b0e5457a803d07260162459c40f0882365c7ca41ff8b8a2bba0e8c1cf038e08cc57d840f009e08545808d9515ce02f445982e10476191c329816503a20ca457841d1839e2bb403181d10376008c57982d1067e4d8412581310d4207fc57248b3839e071c4598232a6e32ba40fa8aeea6df423c57e536d8786016a9b5c5c516054da62e28afa9d2705f474953679b2a4d962e68aee9b2b2bc49b1825b1b294d8e2e08b02a6c305dc9afc29b15c54d7614d8af0a6b70a5c5784d9f83e607bc5808ae90b8a367c57d4f8b8b9a2bea73fcea515d10b1e16382e51bb114c68148e7f1f1514b6298852c99030e8c81a4a8f85ca01f40b24a8d89ca3202525ca8f151a0fac5254dc385ba370a9acc847111603cc467535789720ffa5f4cf9517d12fce9ab8bf307ce2bea9abc3eb07c62be29aac3471ef11c8606b872083ff38cc0ff5353807e03ea1bac043069e0dd29a8c43107214d3e70e8403001f003c1bf4dc39b860614168534d830e125c09a514da29a22aa9a5c0eb02614d262cc8732a68f066c88b84e885930b249245345807a015a6aec39b1ab94d0e065805aa68300640138372a67f0ba497e4bab887a13b22b2c56517554cf630587c4a67712ec7eb4f519c0a18147a8533988ce458a99bc21b04322f1299ac2db2325362e2d18d8aa66717dc2fd85409fc3165c7c94c3985023f8a5d0cfe117412c9e5938c3902822eb2998ced10b154cbe230848ea65b18fc0cc9170974f01ac03482871b852ca60a08b2896372c6c5d3532b95d2145c57a5329813a005402953278152029426f532580d601a4991c2db05a94bb630e850d25d94c8614082328a231874288531f804a118c78592b709494c7616e822904b20b5c0c280b0a4030b94900531b87a21324252408d841a0b74843823b018a023298cc3eb1e0d43f62c990fca62b4c544af531789763c8a6becd7d1f314c561b48950a62712846d353119d0e150a082c0d702094c3e21584330b0d4c364bc81db11a94c2e3038574a613076c4675201a51248021fcc71b0e290dd61fc8374a60f164c2858fce9b3b00f46ce53058c9e17bc054927709b14c0e2d0850d0b114c067eb9281214d4a0e17e91e3223a377c16d867f25054bfe16790bf23194a0e9419198a5fb18fc6c752fb8626042a97cd23300514bde15682b10312493408552f585fa0cf27fbc31b0b4a3fda697cd2f1aad433e7a590cea5e717fc150854aa5e316947ea52ef8b4a173a976c5af0a814bae2d790a6a5d318f434452e7819206c2940c43325014b962d790b2a1770f6485d52e3886610ac7825259830e4962970c61d0b5e150a96fc4e5033d0a3e16f82d7051e03e296ec6530caa058296dc027003e006416f828c9dab42cc76a8dde9c87117430986630982390a96cc4af096e04ca38cc6530cae08e21a4c349079a1c641b55273806e49ca696c56f259634b23a7cdcb08ba1d3a8a2d14505ad4b5e2d0820d05aa0b442fd80eb2186163296ac60510b14b4e0358261244d2c460a1813d16214b46211838ea59f4b3c6628d1503de33da967d2cf03ea07c467252cf995a07cc6524c418cfe0c0c33a4b2d86ca41ea58ccb19028204f45964b199632050c6204ba7974e2bda5d1cba315d52eee75d8bb98036015a5d5cafd175604fc5df4ba5974a04fc5dc4ba7977604fc5d34ba3974604fc5d752cb8ace4b2a966c1db13053e3e7c785d6a59715842ad8a3e853b07b414e8ddca5930b8c0b052c79f66084a962c185059a3bd2961c1cf0a6a07b2960cfb31bb14afe3118574980f05b460352bd869610541c052bb8b2e164c47a52b9813e02b422952b7830e04c271dc06300c22c4a0d0c16b256a068471d52b5821a2bc2777c0cd1ddd230e01d81e091630b942d092349087230c421819b1161411e42f885b0982219a729c0c902fa06da4e0c0cd0786115c81084510842101a462c6810a0d22ce0658e52915f465c0be815e910b00e407c4875819206da1aac42906aa0e42437cfa704e6411a420c86f03360664420486f90de06544574845908a270443a81951165211642288c503262212422c19b03322112959c25b1d0613e220fc41f0b594ac61ec8f0aa55f12bc26584a6a55b186c31a48f78b2623da955c5931f77180c7dd85dd0bb644a2954c6bd0e991d8e26281190d821d8a953c59f01f9400617387952001470e310850d0a851f363c187cc8eef3e9c3bb8f989e731db43e48f3909cd387e340847b0c650c763998fed0e1212ec8e1831c9b0f167c6c3403582f601a40688e1e80270d2401a80128dcb05fc37252a582a204ca951c0c90a0d4a86035825d0161)) (q (ReplayFast.packedGroup 6 0x45e0f58af7012a2b8c030817101aa026471c8afd08e62bfc02586a706861a84360870105e2045c573831702761b12083c1eb15ee0254571806102e2035404c8e3915fa11cc57f804b0d4e0d0c35086c11db20af4759813b0e020c5c3628ae6801b09740068aed15f6041c17a409b95e6044c0f58af7012a0074004854d0752099404d840b081e0684058409b812a07ac089854d075209940ee853b0a3e2b8c0b8806115ee012c04c80d5004a005c00e8009148e1a9c354809b06861c946db8eb715fe10cc05881a107320e041a58af91c96196c75d84e0875349d499985410bf203ba1d1c0a3071107ae01283a3084610c457d8b0315fa07ac1c683ad26f107ae1d1842315f62bf42188b03070e2bc42e081ea8747009475c838885531adc59a4095812a039e00b80a100a5025604a937515e502569ae8aeb009a03945728061013205cc04a81dd01ce102c2188433085a1aa457b8aff15f21cbc245879081cf02549ae8aeb01d2039c00e8a47055214b4580800903e64e1a154c09503ba0394572935d15d603a4073802505520e8c1e38af88747009404a83a326a22bdc0ee80e515ca018404c817326ba2bac02680e701d20aa4354872f069601340048a47079e122420c85ff0b020ea220cc66b09c10e8e04a81dd01ca2b94030809902e64d74575804d004a039c07482a90d521cbc57f841915f2122c1e7834b0745106657283c7809a160c1d4c6a515d90aa61548aff08360e8e9a88af68553291c9a88af70552105457c42a98b7615fc33585fe83bb007400480b325a202c42138afa812b0394572817326ba2bac04c80d5003a002458181dd01664b440588afb0846109457b8aff0a4e197404a878d083d02569688afb084a2bfc2108af90916025470c87670232131c09d84e3032e36ec57341dd96060aa40728ae500c202640b9935d15d601341e386a90e5e1a9c3b4802503ba2bfc20c85270a462bdc5808355071a0ea457c83a315f6122c8498af48833197404c841e83bb0f1c0128ec915ee4d745758527009a03945728061013205cc353868b002e2cd40f38aed037a367c57481dd15dd0f1e20e841926ed0aa631080e901ce291c28685fe8343033457d409985522c0c29e8af70342026406a801d0012291c14586e50a3e14d42d785b104922c04074846515c6138457f8eb70f121ae457c87250b064dfc5768399078e2bea372c1a1047e1b2601181ec8553094c1548af28a7b068499581a1004a094c9b18b0285534d6c0d0425183da092629d853c83432bac1218aef0012007411f937315d63a3457d824915da090c577824f15e609445818093047e03540048a4708662bfc8c586c90dca0c541458ae7062e0ca42c084e5249a0aa40d08ae28d930944581842d15f210c457b834b08662bfc1248aed049e2bcc04c80d505760b34572848b20561b249cbc72f079d462e12885b516053a361288b030012109c74643c7878e0924575466d8cda462a9cac6710be6161a75dc465249d0ea61d48ebaa0530944239852720514e4e12d80b1050210cc7eb53918826094c351538f8012042a14fc28b01d20a7a9c6c4310012096c99493728567147c2928b01078a0aca71fc25b1c7d080612682008807100c1bf5389801208fc1239387a6e62bba9bec1f103e62ba46cc8aeea0fb0ebc6d8400980122bdc83e8afca5a302f49614eb9875e2bf2725c58326f907ae75c8b00801300249684167872a3b32004d37b15f6103c0048ae303062b94030816703d62bac026817d15ce02f40c48af3049e1a8c38f838315f900269bd8afb081e07ac575804d02ce2bf49b38ae7017a00242398aff031a061c5798ae5049e0184351871f25a20e0e1c983c507762c047258af480134dec57d936715ce02f420781eb15d601340b3809f00122bcc0c28ae500c24e1c9c486a30e3e0e0c9c5c39300b54e269c3937b15f64d9c573800915e6063457f84e5081e02f457e81eb15d60944124824316062bb4577934307260eec1c18af50e3e1cf4220858317e54e1e57e81eb15d6027c9c34009a6f62bec9b38ae7081e02f457e81eb15d6027c1278009270f149481e8b00a5a3027c02d43a7874e4b429c2c0bb25874d9c573514995de2bf47778f8aa0fb02b404f83af20fa015a0f5d2c32292027c0f5938500b507ae0f580ff160200ac57781f511862ba28a4c09f015645240f65385878a2bf29c1c27d15dd4e061d38db0a6ff11cc1c1537d85ea2bb21c2c00b15da0e1428f8fb6844f089c13e53638a7e4d42995d35b15e53de60e7935d00550f1e120824d15de2c0c06984271d0d00ae065825703da014c3108ae326ce2b9c1528b01005600ec01e932b15e20a5c579937b15ea2c0457d839b26ce2b9c05e804b0196016c1e383af15ee103c1a38f790e3a1c7c38b935f06d62bb481d8bf2878f2bec58083c70a7e4d8a74ec0cf1d394dee7778afc9b230eac5dc8d90a6df170457d536b8b862bba9b3cafd26de2c04777936715f5041e05780ab0cb6197457f936109bd003612b8aef04ca4daa004c1770096001c3518e390dc200340f34007800e0024083502983ce1adc81442a582d60a929b2d36515f5492e073924a854b2b8c0b682a515e54de62e08b00a6ef2be41aa8af6a6eb0a645785373819602c29b0c4f315f94d7e031824b0d453a36121824915de3a345764f8186a2) (ReplayFast.packedGroup 6 0x2c04994800904ca49140e080b1084e2bec0e885cd270507060058b01037b032c0669364809b002c580800716064e34577804d019a3e2a026c00716064e34577843100162c049948009016209940f98aea800f002c58080070a3e148457b936f019a3642003c1bd15f6013457b841d00162c041db8af5072e0d1c1c087230d16001c57580cd00162c0459a81f303e22bb45778ae904aa089a003c0071006013457b841d00162c040de8afb076e2bd41cb834707021c94027936715ce3edc576824d054a1aa49c28aef1f6a0702003c04d0016169499480070a8a077401d81c70052143c310854083bb1694005804d0a8a2c040e08f7926d507060058b01037a2bec1db8ae9009a2bdc20e8af5072e0d1c1c0871d1c6603345769371037e095c13e821504010136026842315f606f60059378809b002c580804d2291046e0e388c2809b002c580932927124d9c573800901963a249b98e8715da0964575806303822bcc026937d02da0eac57d81e725a21b849c8400b82362c0c0058af70762039e81a809580360162005c11b160622cc5778d9726f62bec968936715ce0254571816b0096103c57e83c500164ad493d8dc515ea2ba40de86a30e3e039c07782b315d506f60318aed03de2bac29a8fb68017046c581937b15f64d9c573853915f210b404a8ae3000e0024005847315fe06f40308ae52186128426c8f031c1906f69b38ae7012a2b8c9bd8afb25a222cc5778d9715fa0f14207816b00961a8c38f80e71b8a2bac0f78ae880174d9c573809515c64dec57d92d111662bbc6cb8afd078a103c0b5800b037a4d3a005c8b315de365c04a8ae326f62bec207936715ce05ac9688afd078a002c20181bd872a49ec57a411b91662bbc9bd9368820f10b412d937281df103c1ca8e3c81cf103c02d8ebf00b2028457a8019072a0d1c0f6851f070102661a68c80812b001c9c7402b8b4208f2008c16f1f5500360698e3e800f291c0f58af7001a2b9407580ed000e107420d8415081e2c0c57f8af915f615fc2ff866b26c24232003c02b15d6001c57f81eb15ee002457e801125a24e140838afb15de02bc279825b04aa13645818aed0a4e2cd42a481dc80230254571801102d64b0a008c09515c62bf4025809901ce2c0c00886a30e3e00ac57581eb15ee005c07740e781ce00ac57581eb15ee0254571804b0132149c08d86a30dc2367c0f38aef037a39fa08dc1eb15ee00ac57585270b4a001c57f800d15ca0074004806300ca200c5768af90856128405886ed0b0a4412015c00715fe00ac12e8aed00c6026412b8aef270a0254571804b04c62bcc0bb86a90e5e07743538343015e002408d8ae7063205dc270865b05e507760068ae503d62bdc24484a1218a2be208dc02b04ba2bb4031809904ae2bbc9c2809515c6012c1318af302ee1aa439780af000e2bfc0068ae503d62bdc57e84f70386369c57c8489218900ae08d81dd00562c0a0eec00d15ca03b40758023148e0942015c00d15ca03b404a8025002e00740118a4703da493c297802b03fd070e21593128237001c57f801d00122bec21281a0820f007400480b325a202c42128afa800f001c575811b04c60254571817903d62bdc239800d15ca03b4075809901aa291c0838e3900c601945768af90b0a0a9c2ff41078046041a08dc00715d6008c08d938515de095c083c1070a3e07b208dcaf3023607ac57b80d5012a2b8c0bc8473001a2b9407580991c72004458182af0c3e1974418411b83d62bdc06a809515c63adc35c87250d6a001c575817908e6012c04c811b1c724d7c1c2411b801a2b940768a47270a2bbc12b829d0a3e041a003c11b15de07ac57b81c31606149c0ee809515c605e4239809901aa041c0038e3883bb07ac57b809515c6035412a8aed05523ada0e1c11b15de0254571817903d62bdc239809901aa096c0ee80111c71046e04a8ae302f207ac57b804b0132005c9c28d9f16060044354872515fa03be1c180588023018c0328aed0b062be2006c00d15d6004457781ef15d207cc57e8dc5160100460088b03003a002412d81dd26e60044581809515c605c403081eb15ee012c04c840b085a10cc21386a915f22bfc57d8725069611cc6ca837e802303bc5779385002103be07780af03d62bdc0068aeb012a2b8c0b880d50012095412c8aed15e6070415e90290f1e004457f8afd0dbe4b443608afb20e6046a008c1eb15ee107404a8ae302e20264030804b0d521c94353868b001a2bac29381e71b3e00440de8aef07022ba41c98d9881df07ac57b841d001a2bac293809502262b8c0b880610096026406a801d00122914524828b01de116c08386a70d5238e4345872508e611d46cf81e715fe2bbc00881bd03863a5c1c086e715f60e640fd410783d62bdc04a8ae301aa007400480b325a202c457d842508422bfc3c48af8801b008c0068107270a4214577410785e20bd412e826304ae2bb4579810715dd0bd600686c885e307ac57b801d0012102c20e840f16062bec13281a1819a02c2006d35b0019045e33786ec801b0034968809ba6f62bea006c09b16022bf4006908115dd003604a8ae30a3e2bcc04d8b010a6a2c0c02581eb15ee10740b8809900c21a9c1a180d51c72003457e847315fe1da4011810715da045c15d82130b424b8c2d680090cb6171426f84f315f5)))) (q (q (q (ReplayFast.packedGroup 6 0x301c60150b985ba08346b74e2f82ce3a5477b47c380d642e2206c0610f85004620680bd002238ba89bc18505964d2a884c09f015a115a882c97f09862592872d14f1471437e17e82db05a1437673b82b4a1b300e497c50cf83b62372862d337000d35966b285c31a45426625784c90951425e069845696a7018c02f8b528d6f0da489b86b6a107101484183fe8b3b425c502859d120d425e2cd859911f1421617288a8a0f716543db50738aa6142c596505f8c3e132c5904de78976184c6f3505987b2041a2dcc3110b7105160ca8144a0ab18f431f8912a0a7180c2c98fc8a097061c09a46fd8dfa124281ac5af1e0927061db89c0a057330c68881ef19e540a621683dea047063c1a9501d80ce08ca808c26706293ffe0f68fb704ae08ca7fed14d12c13fd62d98f049ed33da44c34fb18a72217273ace7510a13eae066936c9f4b030c0d74fa190ca22a4079895e98273094609851718393e760cc92509f2b181449142638bf6098a7c8d24505693e3677784089f1725e4452819912553de62c285fe849f093c1258ce2826f04dc2554f7788c2130c23b4f6b942e28d24ffc43f087627fa79fc597237d2d062868b409e6f16648a84d7f81a235fa3e6c54f0f991b1614586c48f4b184c3d243d587aa4c7a799c2dd25ad3c7617191869e0710548294ee581a632020b3c40f02cd09e606982789c6f05f471b4ed9895e4c6a76bc50d25c13aee05293048043008475d4eb9896a3ae23c7c68121b9052e0a5878e9c77017c71d4139830604e226ec42b09b93b4e16f92629da3180478e47018c32437a05dc0bb0e011b1e0b986c69d9716648ed4ebb802a46ba75cc68520393ade03d90d88e33077c0f081c90e31107e250841e865f06147c34325864a0cbc32c4d03872e4d522a8c50b0aa2340a705c369219d116622c8e0a9d6710dc1e493569bc318346f04e8d8a160e042a791070d6d3a1e260904a9cff03cc5df4e4b84e64d1a71fc27322e138f62d38fd4867b19fc19e4e398aa2166c3134e33897e412a681cd031b9537462b58ffc8ddf060437746e18b2a1b822ead0490b4e37442ea4e2b856e4a0a1e7c2b7079d389e2d3877b2091386630982e91cba41146f34db7896a3ac26cfc115238d365e7c886249b2b0b940449265047914ee302853a9b23168c7284d838b2e1a226bfc42704b9340e883851899af03cc79b45298a16154c2944cab899642ca10fc597043d320621384568cf3135464084a9094a06142fa867897372e6c640c6530c924e525cdc4a922123bd25b2c4d30b6a442a373c26f0dcd2d062d78f050b1e16846c042ad8c3e0ab497d82b093af180c30289d6966b167439947cd8a1641243e6905e960716342c38b0184c216ea57fc04706e52bf606781b684c70abc158826300112bee28586b695f318147994af7827a3fb219ec33d0ce92bd617e833d23112bce33f82db25e92bc617985f925611a36027868c95df0ba43314505979631e45a08c1519ae336c1f28f0681f314143268aef04ce06343378af115e62bd4171816501be10cc37684a11da203e472a801921ca3dda282caef04ce06343378af115e62bd4171843305ee127c1a186851d8a188428285ff0522032c1a24af584ce06343378af115e610cc18a812709c12bce0b092c920a92bc625984b720452bbe337818d04ce10cc7698f8700d23b5c9648fdd096638aa19ec67f067e0cf49408672826f04c409b818709492bb6023911506e52bae037821919512ba61ab838895cf00647134ae5927a2b8e499836912692926453895d01e6218a021c0431d95291e3429010948b03248044a2988420f7a50ac4171f1900fe0b0803f02bd27de34485e10a3122ce2d091228f23037c099478f81be05ec099478d897e3daa3c4c4bf1f62123a2acca17147907ae2ac81ea8ed3167c82c4767804e084c130908a8e5f1454179468da6aa1074346472d859a127a391c03b00b11b9e2b085970b4e425c85246e58b42083416e823a8dc310f42e746df8b2a39ea364c97111a642944b946c5a2763dcc17b80e51f6e0ad235bc36920f51a9e2f08d7e8d4b192420446a38c1e258a345c19306a51526172815e8a8b168c119823d0cae160c202453d8bb6393229dc0f31e6514e64ab80f3114114be036842b1f4108061008b651682085c5ae452d8096013c5cd450f889206e223aca15098228a220fc18723c110660c38e0c881717d42fe82ae880749142c443cf8d0a0b8c79f43c78c360ea686082ae870b168c22943838b424c0c11a85a51ffd0e0622e836908d10d0e0c684de85eb1684106858c85e70f6477142f18c92191c1ff840705b3031c04542b38c7a0aa63028d82854f168c91e42a5a1820b6212ec2671f49094606f92a4844f0b8c1a042018402340c10d8cb88403087410c8caa83ff19247fa41fb817a3b920f5c9f72131079e2dd842d0b19070603382df0381074606282291f39070e2398bf88383021493141bd87a6041e2cf8f04813713dc0e1404d89e6366a005c71f01dd00266ee81ec800f002428f81c10016001c577400b8136002c396400980162c040de804d15ee002c58081d115d614948a48007809a2bdc0038b0300162c04994936715ce0024006825b020e2bec0588af925a2103c1cc843306962bfc1c084e50e3e1cf42208f9503bb00f402941d1809a2bdc0038b030016) (ReplayFast.packedGroup 6 0x15b44f591db0efe1d2c6e589dc8adb24f42a8c3690b2a45ca288c30106790d76142864f0c92194c1ae861d0a1a16bc81a867309e24bca1aec00b03d619a40f582850b2a27d42ca856d03d60dbc00589f306d2319c28883690aa20454477835c8a2343dc4f5435d917a12dc22889f1087a3562142c28509e2163c8d383df06ba1444150c6070c2e17fc2d791250542377a45dc00b1fc1163e14284f10b1e27444e6855d0b2622ec3068991139d163e14284f10b1e26462ba92ec931f0b841a2458f8016274c0f58595001627642ca89f306d245ca142c2850b1e144245ac5b52165163e28685af0b1d15461b48993132215444c7466993a227344e7860d058f164c3134285858e2aec33486070cf6185c6ef911d1f6616dc2bc85810976084c32c85ff05ca0a14499800b13a616544eb893d116a24d422f836911de002c6cf899091df002c87b48b5801622dc45a88bd20f611747b34669858e2aec00586691596274447789cd139e183471c4acb858e2b3c55dc61d0b5e463c81a49d993b6276453cc60d0c4d19a63348932939727444e689cf0b26272a4e9c9e913a627ac90590f693eb276c4e589d893e716540f589f513e6272e30688ba931b0f8c97848bb8016189a163c2c70c0e185c96085a1206a1446499893d126a0da400590f7127d0b1e163825f05ce07f44eb800b131a2aec10981d50a2222ec4e545118a22193481a48bb84be084c28a81d503d615b453c85870c9a22ea53cc66f0cda29e4565848b15bd2aee4eb82e7131a19a62d090350cd1272e4f489d313d60da487b46698b2a19a24c6c00b139626344e681150b263d6a163c25f058e19342d088bb8c3e4b1a334c941126a24fc572893d0aa224da163c25f06de0b1c10981d703aa19bc2d7866d0c0e22ea163c20b0cd2181c33d8659058e2262334c36f0cd217b42c3866f0b5e22ee0f5856d159629e456f8abb091627a490589d28cd3082c45d86691e0a24cc567c00b1282378449f48bb801619641639085117622dc2c990c8958308348b382f484f3489c13c8a7a9573495c7354ab593ce0b3495849e78b3e0f64179858b0a1a3b12335cf23217617e43c5400b8c76002c4a145e98e223b422d6c43309bd002e005866b1bbe16bc2d285ad25ae2ad479989e7099617a448f893b127a2264465893f0332153c5794ab593ce45e496b478b89620f6417992c5095116b6005913f25ad002e7bf847d13ce18ec56c851f0c3a14342d7876915ba0dbc2288ab9159e104c3358673156a191c1298f050b5a36c43c5800b15812b660f5856d15b13eb625784cb0bf217cc252857f1b913dfe4f3867d099644cc96b4df389963f7c6048dc89b9f16bc94d4dc989963dfa6d3c4b11c59364e6f9927c95eb0c2c6ef4af39cbe3eb479f49e78c7a24e2335c30b25ad17a696b85db0c8218f433f82db05fa4c9497185e90996134426792fb13da187c33985a50b5e16dc4f580b10aae365c0d690b08bd318f42f492fb13da279c97184bb25ae176c57985f70be619ac6e4841f0b0e373c2cf922495e718f42f492fb13da4b8c96b82fd05b619fc2ed86410ce616942d7843313d6155c6cb82691b4e0d022f4d2e325ae134c57982b70bd12bce17e932515ea2bcc8cc85f71f46083c86f45e9a5ae0bf497c867f090a2b642b68d930bd14bee96b8e2b85fa4c9471552f9a5ae0bf497c867f0c3a17a297cc1eb0a9a11fc62152f58ab615844f952e3a5ae19fc8994677a31217d42578676a5c3132c7eb479d8f3a1b8296bc63f12154b46265867d0a0137ee6fd84eca4cf499c0b24d858c7a3612961c2cd0269370e2d090b9041a0bd42c585fb1b860032868c0cf21a1492e925810aa56b14342d0858f1b02449269acd3519e6149c6a54e318d0a0b8c718510ba16e1b8425d85a522154a962d08588a50711ec6ff5107a20e428293ac27321f949962609346838b0b7c0e2524d81b649321bfc40f06fd498e24483dea49b122408c51d38c36387a837c2e50112168c11e4321a0de0c82705c67d23a5331e2cc8e0a839b166428581cc997f32fc6528527198d46de28591b6a47b0d8421b8dd6a3b7142c2a78518a037069c80d51bf850e3d0287bc60321ed0b3e2ff82cf258d2bd616d82fd233e2bd28d7c5870b1a098496351a5995a18c465a4ff18b2a3fc25d0d079097219542044b0f961e2e82882d105028204fc5de5105800e04f4599509b8c96057a593cae512b60d8c4a64b0f964e050c09e8b0e9abf4694882896e9677327c5c9807317f50e9655883a38ac2426a10bc21716750d361a683a5074535761cb8d5c9ab7356c6af83951ac5321664985cd19090fe61f58031072a0d1c07783f906d52c7602f8065163938960308e249c531274215835a8023139400847178d661c5c1b54c278ac2281260dc06300be01945aa4c0d981a309c18c8c1a883b013c20e8e28936711844d9514fa29e13628c5c46508c600a28c3cd4b0b8a34428a8c5a30a1d02ee03280baa29f138433e86729a5717342e08d2a8f6b03743da514d9dce02bc84b51498b2a10f42e985a5216635fe25d90b6987f18fc8f592fc9817141c0c084fc981319f459085011afe13f2603c63d260d301617a842d1e3d300e02081e0965f2cbc0b4817118112cbe5978c0482ef168428a820b0b1105ce0b9817102d605dc61f4173980605a40b98c0a9807)) (q (ReplayFast.packedGroup 6 0x95c11a4e2b922a0ba449444039f6e100a4cdc63f133538a61aa84009107210c0c98199110537ce0c290109bc312f451d4dbf8c3e0c4c26886749ab3300c8414cab895e196211bc63f1fda46d411b408f802e023a205c40b0011289e8728a2698cf00fc04792c8867f068c19f41d783ae162a604c5f90949300e04f91b896cb188c2424b419e8e1f2257ac4a50c9e17fa21ac38708692bce18880b095cb0c1c18480b095bb137c0c384aa95b308d4601823880870ffc0218404959f06340584acb9fae10cc8534abb8866096c05849f5850e0bdc881913a93e712bc6f949d18cfa27424f8d0c1056927be219920093d7130470287451e7117a613885e9064516f626086011e7216f439947c58c761f124f4ceb7248d16f62e385bd20b5279616e928a8eff12e43bf49e3896a141a4f0c2e513bf022425c816093bb1a140d5822693b7164c73d41eb897207aa2d9c5b10b6602c2214c5b1206610a478249d98c063f3a4eac59b2399274e0c98e3e93a3302433849cf887a3f520d7c0a3015a06ba4e6c11f2511272e77c833e9393096c1a049c7a4aa38342688b209357499c0b149a98cea467433949a79c1a4b224d2c2df050e0c2c906920923f5264e2b08cb89323185c60490b28adb0f642b648af9ee2450c83742a985ca0aa2182cea304690a1686088ae80230a141828e2b00211b160ca8e1a850b0a1449a46778cee187c89d8fd70d8a1344099498d88ba14ea142c011060a0a144c685750746120c07b889911e630024c6c67f1b0e15d44a0c3a309062b5a33bc4cb0ced02460628090860b24d4182891e91eb06648274305860a275c49e800b0b261ef43a5889910aa03cc702893691e703cc42a487785ba21da478c19306450c161508607002219ec4788d8711e6164c4eb800b0f7a1d2c499800b06d243dc18285af15e923ce30380110cf6361c4eb800b13de27342ca87bd0e661dc43ca88bc91e30a8400882df246a22e618591750af2377a45bd0230a0522b62ca91f490ef08348ba478789963c8a182c9cf0702278a160cf271b91004649a801105420b043c38305096219a430b89d700164aec344874716ca21dc1b08dcb126d21de2cf83d9096246546eb43059fbe0c123c3c93d0f0e24dc2c9845d0016226429d88548f0f247c3c382a113ae242c160867b0c0e362c95d801110ee22dc25d856100161ccc3b68795115a0b9c6ef85a523921744479831909d122de88e82e7115b09cc97e48778cf6181c6c592bb001626ac47a8fcb0f7a10dc3a589e11e8a372a434c3d909511e1e1508011058224f44eb85610b26185c2658b2105ce002c3c38869134e21dc34588b690d3185c2658b2105ce32ac2d2845d00163f5421b927f031e0d4c434853b11591e1e30b84cb16420b9c33d86070016362c3c389a71fc223c23c3c5931956002c22e85a51faa48f47de42c1926a1e1c15082c10976250445c89329283275c00589cd13de23be21e85950f7522e62b0851112750b067eb82c08f0f0b049708010895b3bd425442c1927a164c150801113ae002c16084cb0e661db43ca84ad127a004416084cb0976275c00585930d121d1c399876d12660e0485b89de858324f42c982a1121600444eb800b12821ccc3b68795058212b64e389a5117a2752160c9d70022242c150893d1282002c2c990b30b4a1ccc3ca82c1134626a42b086e08583004448582a1127a275c4a088ef1392164c00587a10e6a1edc37c86890e8e447417383691f7a11bc22d85e70582044c25684a7079212cc1a98787027a22e2477c00b0b2623ba4a0c935223a0b9c2c9800b0f6e1be44c68fbd06d225044e4498d88b6179c80b92ae9283002c477c6890e8e0e0449948bd84e645223f8c5a31b7d1dfe0448f7120ae3bec01a8162850b24f44eb800b050a43ec4ed4285927a275c142859313ae002c4e886890e8e0e044f246698b46448a182c4b10c2e132c866911d1d720c146208445234e42648568ef48a230da42c98f4b0eda1e5485b91d50dc107ae17280891df6058c1e4917c8023004449a414585c612e49534011927207ac1508011121619a43bf851110aa22640a2893a8a2337343e0861705c63fbc288477f8f8237341808fd709ee420419d466985420adc008c9350022158449e4011854207ac4eb890b0022247c95d88cb001647b22b6c59f2069004649c867b127a0f844eb856d022a164c22f800b0f421edc6cf868f0eb21be425d8f13216644742d282e71faa17441618241123e1fc400883528adb181c6c588988aa30b9c7f0435d8ee6179428d42a98b46022411d42a1927a25044eb8285801643ea0f5c933126a165414281eb05420aa41b4835d13d6476c3bf874b070227721aec5510553165414281eb0542044c4eb89e900161edc15491730eb212ec78990b325ea2632150c6170c0e4b94286849f030e3e0c2ff41eb8ada07ac4e581eb0b2a27d42ca89f306d2002c477915313d50a1614285ef0bea17e42fe82a10cf60d7433492e50b5e40d45a092b506ae10bc3804669926624d4142845b127a0da42ca84690e921df48ed893e85430a842b6c5750ad9163e79b90f88adb4bb476b84f116810a8600581eb0cd207ac2ca82a113e90d762fa835b1c523b82150c2850b2a116c4f9836900163ef2142c2850ca60d742b6850d206a13c4150456d926624d449e83690b2a) (ReplayFast.packedGroup 6 0x19fc6df905f2392209430090550c4e177c30786a31222367c44f453d8dbe429c2d2867711820bec43c853d0c4a189c3d6863f0d1e2684370899490f33f5c25d91490b2a21e2460cfd709762b2c85383010cfe36fc82f91c9104a267c30086270bbe183c351899d1b3e2302412c82523a947265d38f731d8a1f0a89fc5930c0218943d391c90c021e9c2c78fc9121919de33b88f71e4e23342c788ce9e4f076c7dd46778dbe19dc8538f27227d273e31f89cea27f23dc2d288d7122e09bc89f4f279fae429c30f862305b63dcc89d8f2701ee40542408a628cef1b7c33b88f70602417c705899f23d119de36f82fd0cee382e2d78e0aa44f18fc901522585ea30141ef46df8dbe26142b189530b1e258290ac62b0f5e1dc45d5520b86d2258236fc6231ede276c36f49cd841a2b0499189e5085a2732904c2e70b4a27928ffc5a7129d1b7e2b386dea3f715d455846df8dbe25328fbc50d23fd47d680a935922b61e9a8f7c267068147b6034806d0951475e1719040a33f0b7c8ba4dc19b821f0a4f8c28713e20b4a71cd19f1c713fc67f891d70b4a4a428f4ced70c4d44fe31f913e84c717e413151db9ee644ec7db91da811f023c4d34c67835612dc1718c66a3b744041554f0ba45e39dc15549a7835612dc78589a6a3b3180499e41e983d2437a8eac6850602429c5658dbf1d8a08aa19ec3010c3e0cf28e4cfc9121d4706065823ca373250c21d8952895b0f643b484b105ea2c0c21980ad095946d632b823ca15f176c85751a187b21da45818a3b084e420a8cfcfb703d20c128cecfb7238132ae3428caaa2fb187c8be51999d563eac2004f8d9d7e3e3261cc09d014e30e28cac06b00ce027405393209f1b195c32a8eab1f19463e279844506222c828bec31302120ad28b3ceab1d4a08e245fc481225d21e645f845910f1450e1399142a2a70f4c05851258b2e4492115c5b70b6a02c2020c041045545262ca8a00a28709bc47551418c1a4a5a89fc6010f3144a60ed8d6c8ccf0f6425892b1095217e43338768839b0da40e651279d0a4dca892c26f1b2d1e763ce8baa9f4b157c7d2478b8b261e2a891c5972391356e2228da885e3191c17892791ab5444e8fb868880af027402b4ba58c3e0abc73b867496332c645d28006973705fc33a4135826a06140c386748cf319e45cd4bc3a18a2f0a872d0e505a522460cd88909f5b159c7264f6788662c0a3c5c59712051e1e2658fad0f0e1e2c7b345438c3a150a6dbc59f1b6d22460c98890a207165c2c988e69bf7066c6fd4a358c7618f451a50ab80e242aa2a1c50d1f0a36042a14ef38c763e92753c5970b26241a519c5151465357660184ac9ab7409c0144d5986b235626abd127080d28ce37a8a3300d63bca3b3d18b094d144e9188ea687af144c3b383d69477028405185ba94671bd42c08577014e28ca349c63b0d2511d623a8a3a9aab356c6ae8d570732355287dc59f1dc642c42c34f6b8892167c0dc4e678b2a164c5024db58d0218da6b6c603225121ce4418872985b14d42c4499f8c7a18fc4cf4a319cce28c2519c5131de636d42dd43d787ae3b8a511d27302c123de2cb859511ed11d623a8a33097a288a51dc4751475285e6b68559942e15647b584bd14492fce6938cfd03de336a5f4cc2d072a30c25f3cbf317d22f9a87cc02506e5439686082aa8d534e5c35450e1a1c2148c2928d38a1c333b42908cf8a1bf079c2c450b184c2084a84ccef309f2079c2898db49de716242c5806d0de914de29b8ae89ad7028405581b09ac7034c7794d2b819a016a694cd2b1ad634a42e28d6281a3034422a4da389823cfa6c1c36723b2438229dc0471b462bfa1aec5930c0a076c6c1835d0a7542168f781109f4b18143d0877d06ce14642f28fbc8d6f153c28586b68e831d043124c0b98163e9283ac30b20bd416e30f8dc8a0470a1c1ea9246a03700444a150178c4a27de3d387a90ef227da808c4af25a13fde83a81eb81e207aa7f7c06b00ce08ea4d8d21513613f2e1728089222523960ca88e491c309bc4704fb3a0de43441544f7fa02a2ed27bbc05b204240348f44f678bea2c827add05721aa0a9a715c1db119123ce715897e907b23cc44c4129a28220f200ec01d025122e632a88b89e8f0b8480d4f458c263dda79fc6111c4d1a9e2ed86a69acb02f46b24f39830a4b0a799c59323b52b0616e8ac087ab12c41ea4dbf8cfa36fa58ec06116393c9e16692fe9b3f18fc6cf43c7856e0f1a4fbc60313ed1dee033931c8ec715843bd417582ea1d8a713c5611c4d1a9e32086a695d709a457541fb82de07ea046c5a1011935960b792de80270194009428da33e0a3241ec83d114526ce3d887110f5a1a3c1388ff71e7d26c64d989b09a5734ac6b24f0b835612dc93780df25913bee74482d083d70d840f54c3b85be0592141c6470c9608d2115c22b0505289e23084c31b3d284e5098a269747062c0c48674840b04b410284a90bfa4962102c12d095504a616e8025002e0a348d08205025202c2594d25f09b1286e5d18b11165230ea23ac475097e286a77cc369135d3bd63768502857f0afc3e44ee1a31604ac7854ed78c1e18344b44ec9a6a23b243384e399f6e38e2768c08108093b1694481ad05c20d0275cc60f12a93ade020804502c93a8e70882b49bb712dc3428dda9cd7038c91c4e3983da))) (q (q (ReplayFast.packedGroup 6 0x2bf40558e56a1f3005c87c51c1a04e0f7a895ceab2382016a882c05b21ff03349514bb9a46243fa12cc2591bbd0e361c7838d01462ee26dac61b1b69240e325864903fe058c0bd8874909b239c4268902a1a3187c1808f0b1fad3f0e676841b19e9398e5ef8bdb072a2f72521cffd0b4e292251fcf2d1cc608e251bd12b1485287e51b8a3f1486287c75390ae975308ec868823c96374d146aa4b1996322c6c1ca9105188a44147e18ba8a2bb494c9228ddea1973edc92982d09bdb12fc6f68fda8b7f18ec90b90cb0b7e45727a7c4b10cd137ae6f58f4ea3d305ec57e4dd38b4e184425d8dd29bd737ac7ed512ba25628da8c2c60723d144ae8958a05143e399c51f843d09824612905cf6720ad47a633d8d8a9ec345b47b091c4a3bb186c3408634857f0afc33051db893a136209bc4b107b204da759c45f0c7a45cc3dd8d8506c23aca7dfc5970ab6169c7df51c98b2e3efe7df91caa38f13048c8c4e71ec241228c7c92b033621828c4c59726b10ea614383a905a530b62868d81185945f60f691bd00114556302895aa133495c84c5153a59615bc65c50ed9cd243b48ee49f5a3b618844fa478988be1e2289fc63b13b144f60ed88caa2530aa4837836104aa3b9c82b51079c0a37ac8b649d99f7a17944ec433d85c20cf2862c45b262d384e0ed88d29c2328ac7098e11055e02ac0854d579aae1142205c61b0c0e102c1554bd1800e431410e8bd0a1f718ec8984ba583b6211a482c02305122e92142c5730509224e30185930d121dcc4c393151e650f1e14382f7078e44ea427c905109e065444950f78c8e19541a2433f959613647eb42ff85c60bfc19f452986ce14a2877c61b0c0e17e42fe92f68f0f02842cf878700fe0f646ad50eb86ce25127d2c60303992d0630984c30d25266e2c98fa48f0718ec4cd474f8c76498230acb410f4914a61bd86151b961d3c3a484bb0f0614a433850db850e3c6a71ec63b1c7942be30a85a7215d43262f085e3001645542af9106a15f13043494a1789ae285a83acf230ed20bcc9588c03030e1f0a6c4c63b13152c0e2cf8f2307b2362216cc3d91bae401487d801905b114a62d285288887167c1ec8dd708862c0c2fc92b11e46061c1ac422d8b4608b4046505f819a1022104c20925b540966df861f231d0ed61da84069db312d493b8ed901614076035901c86e700f41b94aff86e62bfc8fc4ff58972021486d4f6781120b9425c8f7120be0582536c4b9010a29b26d4c5b3037936362cf8da90b0e3b8c03f87c29b133d9c2c3466781120b942cf84b91f660aa48378f7102c2081c1058ee701be0a047f39025081116b633382df1f6217e42d646678b3e12e416f8667227a3ec2333c1270ccd112e2258e0893df43bc5e942fd8972168c7e982e30cfe43a43f885f105fa36246c680891ee24b2406f89ef1fea0d024f7d2550ed219bc79142fd8cfe0b8c17e920d232246244f78672a0bf037c91c5017a47240127fad0e90cea19cc0c3825b1d2e38342508404939b273485c4fcfa1163e1410880289e4f16cc7934fb187b24872793c59f1f0a161c10791528b5b12e41ec8769217608142d64ed381ba3bc2768c02721d53b1691082f898cf08ac4f2428d851a3b4a047cc67011e383275cc59b22513a1e08a8fc496972d2c2938b829c0f07647034e35810e0dca146c2110519331e286859f096219ac57983d907aa3fd408382f3041600a444185b3221e3b422a1c5af0a85302682a873295e7021c1b690049583169494d466b87b20bd456085f90cd5267e31d88ff8c0638d22b1c5a503fa3e12046c563011a25322b1c1e3011a158c2b389791f1648522b1c08d198e159c2ca856312ce183c31286270c7a18fc579867d0c3e3a1c4cf8c09136623fa743c08d20ea245a663c08d03c624aa604c2871c0d2bce73d89848bd319f42f4470b8c1e331a2f4cdbf0c3e08ac338902f099e2bca2b1c6010e121c2c8578732811b023474381e313b6254c2b1828706163c6c47b889b1242252c46681990bd1158e7438eb8811b3a1c75c82870ac61b940468f411e36421c29e8017030a04cc96c8c0509920f6c6044eb98b26243431f90c9128d381e78d8e07210d276e2b389da9d0f3ae474385990ace078c2ed83691246227418585671e4e3b144ac90751c16255c31e91e89e4f09a41389087119d3a1e2b38e869dc314349274eb98ace16642ed8369121e18fc75c86269d8b066421e8e5a9d0f166473d920b0bb52ad60f78d968ac7158c4668ab51e4d177624484f08bb7180480b85dd0bb63f3a712c63b0d11301e73d90cf1f7519e626983db0cf1273e2c989ce956b166c2cc88cc939f16544a649a18cfa4a12441c01711051dfe172877e933b0a2c8be45bd8c2616f24cac63d238d23063018c06813b0274762468d872e1a32441c0a51dc121e618b88828ef718fc87b466b956a19aa0b8c1711c491b7e3098e868cef04ec7d8453d818a1dea0f1c6df214e19dc12d8acb0ace14f417188250b42078c98081a31e2201ac11d41e3a14e096c33f830115963f5c7ec9201030e078c76f815a904b1b7c33b90a704b61b86065827c8cef1b7c2b3853d060219fc78e90a7044e068c994822a845f269c1178dda8a7b1b7c853853d0cee1b8417d85930b4a18042d7913f0c1a25ec48c89cf129d1b8636f8fd70976429c56583010cee) (ReplayFast.packedGroup 6 0x3a9c34941519412412450540bb82a2159c16d80bb092e0bec17b83c70ade077c0f1859f03a22a546628e2d148e19fc4f885670bea17cc3048b030c4a135c3d38cdf0ef211d47cc871c83a3054417d81df03c6167c1e380bb0ade159c16d8f7304220a1c8658497041e4cd489d82f703a238b4523867f05e20aac15a906d067217cc58184d70662005c2b78053147612041a843319606135c2b783310266027c05685bb1f9e3aac01e805b0d4a0f041a8cd69066d0cc6198808514610cc67e78a3b00a50bc6860913a83a305442b382db1ee6084414380bb2196083c99a82fb22760bdc3228a9d21ce07bc8938aa482a302ec17d83c702a24b2c2b781b183be070454a415185b63dcc10882870176432c24b82fb05ee0f1c0a891130be6187c0e88659148e0cc419c81b1240e135c2ac92cb0ade077c6968cff03de337a0d8d2cb0ade077c17891a109ae156465181b119bd0bc62ce92cb21ae287c6c486890ee607047b441d185ee02ec16d8f7304220a1c86581512226187c2fa913b092e083c99a82fb078e191c2bc857d0b3e439c178835103a21294377919b09bd0d468738351094a132405881ad835a4dcc1a0435183be15bc9658791038233845218bca85e30bdc1e39207086a07460ef856f259628dc26b8559142e33fc66f8987219e149c3e641b1937e21920a8c2f705b60a1c87240bb892e3dcc143933505f644ec17b82db0362054405d864d0c8a3c1487381df0b66078c0e880c9068107460e8821f81a6101205dc2fb0c4214340a881b10176125c7b98211050e4cd489d82f705b617fc07681df03c6167c7168a4707520ce410f8133013e420c88482f106da385420342f180520d44178421f820e167c076811f043e16cc014807f222a41e210fd1f9010a39ac2034151878e4bac05d81b10a1a188424b8f7303fa0a1c17d913b0852191c32285ff043e39ac07b8151080e3dbc20d421fa2760a1c2868621085219142ff8685078e4bac05d8a351ee607f417d82f7093227d485f833903be435c75386430dee15640e08c77043e213a24cd13b050e06c43238f05092e4cd416d811f0b66069c755816488530f1c7b782db05ee44ec17d90e7036202ec2868621050e0f1c21491010f2235cc15a85ff0c9a3e84782853514d110d64ee81ab04fa034c77a442985b60bdc89d82fb21ce06c42868287266a10a42cf81071e4e3c7403f800d1fcd10a697583c701763dcc0fe82fb083506c605d92eb0c423dcc10781fd050e4cd417d913b05ee0b6c1e3857d036210d487380b103be36a421481e30a9a106a21ad13b050e143431086450bfe03b481380bb08cd106e51a859d21ae070420d890711fa23e47658900883709bc6bd41c1a59a236a0d8cf7325d615f405d850d0c42125c1078211050e0bec89d82f705b6027c05181b10c8a17fc813835b1ae607040d38dab20f106c67b98583050e4cd489d82f705b60f1c32c841b0dda06c220dc0a3013e4dcc78e41b183be027c3c881b10ace106c54c8a931516294432e8ffc883706c419b863b1c9247d452c4337a19e26120d8c1df1f4206c205dd2eb0a1a18847b9828705f644ec17b83c7240e04bc05d83d90b06430c25185ff03be02347d080f70363294452c90cf208902ee310913b025e04b424c915f050e4cd47b99207217e17bc28692eb092e083c17d82f705b60f1c15d80f724960ea40d886470d0a0cdc19c8f05090214fc05d8fa1231240542b38c0681772ffc5fa8bbf17ca2f5c2968bef083602ea0d8c6590af21b8406492a10362016c22384348dc3449c1a04499a27604b431082870a1a481c24b8f73041e4cd417d82f705b60f1c25285ff0c9a19140ef8f050b6603dc064834103a23a5c202808d1f42294452d8a5f000e41141f29218892f44ec14386e1092e126424d88930c42143457a48938c9e0bec370920705b619246d383c70ade4b2c0ef80f7011a3e845e58a6b11264112370c64905ee0b6c89d8da1029e0d047b9820f05f61b826d0c2fb1ee6083c37082db05ee44ec17d864921ce04cc00b8da10681439e74090e6a08b4b344834df18b2e472a331cdf1208a198a892d29915dd444e16d89f1850e46744f850bb8ae23fea7d8ced124493c362b391249def09cc13788e680af005402b4eada4e2247a14ec61b05710a4e2608e188493099414e829304911a9632386a49c5715847c54a31946205926c6d30d03362cd6715892a9463058406f888484ab195c329823b047a095484e49bfa11206549864879877a49ea421c84310f206544df4a218c96191c13d8e591d1208ea509c06700da10123e5c5671f751c765188a1314411c5e31d91d88c2b164c88944ad8962167c25691a08ac747242b18d7a89b73d042fd82f486fb1f44577420585be12cc2cf83d91f6242ec10285ef0bf2136c6c6410188ba184426087a50c2a197c3e487cb0f9e1d143a987711c0a11dc274803302020df438b4403898211743d2865f0f921f3c3a28771239e3812200c6031669057e2008f0d1d5a057c04541e99f6e07a420140ef81de1c7434b8ef703b60fe2358c2cb1f05003e358871b08e6106c0079068839746f40e54a31942628c2910c26f04e6212290ec17f03024472871d2311476438c2dd4ec986ae3b2290bc2070475238613988e09d0702bc741521580b63eac06488c4a3d305948f48162a41b)) (q (ReplayFast.packedGroup 6 0x3d2098c42100020f0422940fb88e621f2059ccf3013300041d7805a800b001467880799dde33ca03ad02100630f0467940059d56000400281dd19d50016000938b168a01e400a80170076329404c8cf70a2e0014967821907d600c403a8c7d06f20d1c1fc836b21c21c54940871b19ea059c2398ee9182d0266000805b078a33ca03ac00100ea305c0868e23179901e6000805280eb4304000800300ea33ca03bc00100eb3b7475f8ceb18a22f3409e8e7719ea00141c983c1075e33c47e180bd09ca045c017ceab16890016000805a8007388c000c71301f633d40648c7d019a33c4272841100ee02cc02f813108821cec39c873f0d2e1b6c0018d6500ea000401781fb194a3a94672826b00f1000e0028bcd019231f4001809f027604fc04c4131819a0dc46784005819a33c407d8cf5019231f4272841100ee02cc0168143022e33ac002869d00e9001600180cd19e2028c1f083e5206233ba001c489000a04c46288003168a04fc1e64003800612240988c51000a04ec0618c7d027a2f3407093528263001409d8003013e03ac1438130800b0f340608b45019a33c407d8cf50822000c03b80b309ca05bc0028ce90546305c08b8ceb02d613143b286b502062f341e58cf282d703ec67a80a308e626fc676411787d61a74760400581f633d40668cf101822d140028d65063227c2002c0fb19ea05bc0668cf109ca017c208807701661b5436e87610e0a131c220865d07ca33e46778583049e001434f804f19d903ee0cf80c918fa000c0608b45022e04fc0a18c51179a03ac01c80fa822f0ef467580cd19e203045a280cb19ca067c00180c918fa05ac76086950d7e171467c8439054644dc08b8c17249a314221cc0030bee3c2a0cfc3bd19d6032463e8077019a33c40cf8c51019603046728b4525ba00c41f58e090b8a33e407c8ce906760c64122881513461e6c207821999e60ebc676419f82760ef46758003019231f40b585fb0bee033467880b3013e2a6c06580c119ca2d1401883eb1d82086434d86db0b8a33e407c8ce9063209140cf8439249626443d543cb877640321decebf19e505ae0b6816b19d20a8c60b4219800617ec2fb85fd01422a6c10a8219059e338a001c00319e502663c88c50800702640668cf1077a33b40608b450196339429b8ceb00060f141e54003819a33c41f580770022000a29bc3bb019633940668cf1077a33b42e28cf90b9a1bac67b4003819231f40668cf1081e01dc059809f18061bb4271848908821cec360872b0d2e14dc7819063000633bc5e684a1120239e46288b2f023114de059809f20c601d47818906877b27c404c80cd19e22a6c05183cb075a14dc7634099877a02621e5c5cd19ed0ef667a80cd19e213941e6409999ea026467680c1168a0f3402f804f019a33c4208807701660f2c0fd873908820dc61f083e507d6032c6778ceb19ca00f42e68cf7077a0dc21e5c8f9019a33c4208807701963394122824119d2338c47e873d0e761c7c395858319de0d2c1f2929f142a0f2c2398c510912305c166813891fb01dc0668cf1016611041f2858319dd20de2e28cf8869b160c67c409999ea20dc04c8cef01963394123824111fa33e204cc0cd19e2104404c873b0e561a5c1a689f1819633921a6c0cd19e209141208ce919c603045a289f1069a33aa4f8d0931d821224245813b1e72314204cc077019a33c4059844107ca0f8c5a28ceb018a33941238098906f0014389c0c11689001600283cd819231f204cc5cd19f2026467b400580be03346788cf50822063c4f8871303f6001441b8cef07ca0f3241bc0cd1b620d541d783b109fe33dc6d28567106d27c603b80cd19e202cc051873908820fac67589bf9e1233ca03bc07719e526460258c16920f2f344808cee80ef033467880a300ee264467b839b120d264603b839301ce23e647c8cf8920f3c2467548f9819a33c406585c519c901de1c980cd19e202cc67680cb01820324027840f072a0e646728b4518fa33ac67b805f00ee1a5c3758cf9048e23e435046eb819633940668cf1081e03045a280770d2a1c4c01e89910dd641ac67746eb819633942c18ce3120e1bac7bd4991819a26446784077807a01dc4c8c3e107ca0dc4677407780ee241e6e28ca4920304ec09f8c5101be41c247ec58319c523e60b4816b1127314443ed0c1182d20fe43e8199107d21ce3018f5e909f29a432c4843835602247b39150907b187c86e911c8b3b022480286e107b2168c3b481770b1617e42fd85ed0be6081c958859d1f0200aa17ec5a305fa1fc47e981a7034617b411587688f9b14bc6dc82a68f7317b43b44773a316490401446f78c62347a370c12508ca4ac228cc51b0a32076489446a583be09ec65c4689907a24d2304c84310e5174e7c387c3229d167625c82a71d3e1292296c127237d132617386750ce612ec2d28de90632174a24cc5a3221e29b47ad4497832a37aa23ac47b132107ae4b8896708be35d43d387450eb638140f58dca874b15d41d2443589821ee43d24425884a2b3a214c429086a2fa461a4435872e0e646154429986230bc1cd8c288837153c4bc440790c2153c43143a98c0645521a8c92d10c6066c4bd43398c1a46dc807433197a22f0a07ccdad01f10c9e24484d682eb122c0ba42f78d0a195c193850285e30034219850283a3) (ReplayFast.packedGroup 6 0x63c094809905be21748209043024e12cc88a8ef1007e008c147857d0ee5025e42f92d50c7e1edc6bb809710b62bbc433809b0639026631e809910bd026e0cd92d510b204a40c7863f0f7a1edc399874b0ee235dc3ca809710b62bbc43380991ea2372c42e80f106c2026c45e8856813718fc39980970f6e35dc42d8aef10ce185c33d87951ee2211c6eb843709923f8204cc7bd0ebe1d2c8b98fdb06c203c425e8e691ae21eec08983c9086e0f8c0ad8857010a01fc25c815e812f21942b38e4d10c9024e30d92831c3e48442a685950752025c0498273187e4cfc4c240978752248c495892d0c7e0732049c63f04e630fc99f89611f4a2622045c63f12b20da43de874b1b962592016ce85005901e62c9859711ae273c03c859312b6261479787a70e8a022c80a8e0512cd022e79787a70eb61d14305880105ca022404589710b3a40142d283611af24314234408b8c52117c7fb40798b26165c46b88770b26256c4e780790b2e235c07b808903d603dc370901680f3164c4ad886100f2229466b896680f3164c4e7880112b6165c46b859109720b940448f7102c6063c0bd8079011624ac17e90a31355022e2cb859311ae20044e785670c561ebc3d887710e220c8c2e584ed12f217a43c381ea80f30224172906f0552485c0678e890f9a08ac1e993951ab619fc0db40778ace18aa03ac60d0e8214aa026c083047100d6391912a8067013403a8035255600ca026cb3504e6013203acef7009b00d413d82b91a2a344401bc3c50ae900d62b38033a286077c0e0827b057232b2018c3110ce900be2658dc904ce2c82016c67f04fa0c0c90f401386020d02007c67f2151001632a8647139643da001c0a104b64c42000ccf30132004c63e8e9319da004c63e8001182e000c2398cf519e63aa409d8eab01362d12001c02d001e33bc676834b082a00bc60b8003179a0014082402fa0c21aca016c00f19de00b4678802f19d60f9c01a402f805a33c41f0801318fa33cc1d984fa805b003c67783e3077a33aa009c02f002600b2017c219072600bc0b58cea805f003c677834b005e004c67884e5017a105c1f184410e7a00cc38f837e802733cc1e0800500062f340078cef005e05bc1db8ceb0026138c018803580ea2d12018c3e70dad004e6798013001e33bc0018bcd005e105c0b780650002114422b83e1084633b402780350d421a5c83190951689004e0008013006200cc5dd8cec806700bc00180fb08e601dc6794013806200cc60b8003179a004c06a80d9206e3142009c033182e00dc6728d99194a025c04983b719d600bc0b7800f19de000c5e6800500020134671824f049a06fc6748cf900263abc77286db00d2019c2718b11033901360198c17006e339411f83b719d6003c6778003179a01ac0268cf904a633a40c48e9919da33cc84a8b4521020f9c67b90631d2a340a026c00f19de00bc20b8003179a0034772818309c6314409e8174806f00041228241048e33a46718cf900d63aba019c3b719d600bc0818b452042000c5e680d7001e33bc20b800507260eac0fd8cec805f33cc67a802f006e00b60168032806f33d40178001009900b60018bcd028600b201ac0b5006740845a2402f87760f0405983c519d633c41c98ced19ee00bc6288187265200042e685c119ca2aec67c402f801e33bc67883e300062f340198415027a00b45a2802f194a145c1a4402f800217342e08ce519f2096c727401d95ba135a007c00f168a00bc63e8003179a050c03c802c801f003c676907d19e5003e0018bcd005e31f400e8c51027a05a406c8061006e003c01a83f719e204fc675806d000a0004045823f016206346748253069a093a045c40f009e02f4019869f0d5603d200ec037006a0ff41fd8cf3153600740aa865909ea107a00ec00f000201b401b818701621284861904b002e022c00e830d09c100de01a83f719e204fc6758395081e00bc63e80bd07c2000c5e6800519ea03940b784e5033a110409e873d18a21c7c07d8166801f00d41fb8cf1027e33ac1ca840f005e31f405e83e100062f34002842b07a233d4072816f09ca0674220813b027a1ce4628800f2202305a01ac02f18fa001401a8cf1017a00dc2158130806f33cc151826b19e62a6c77f927305ca00dc27a84ef06ed00de9398eff027600dc01a8cf1081e013c135802f18fa02f40018bcd083e31442a480d9096613640c68ce91c2e338c2c18fa9033d09ae0178c7d006a33c405e8005026333d40b784e501ca067409d8efe81cb33cc15186d501ca001409f8ceb0db21c7c67a802f18fa33cc001816701f6003c03bc077182d039609f8ceb07260e546d88cec806b04c4679402f805e33cc0018bcd006a31440a0809b9dde00b201ac05f027e33ac6798003179a00140728c1701ae026c67a817904d600d411f834719da3f0c83484730d72387439280b71d9a33941cb908119ed0d1e9c08cf284d733cc0728c17013633d40018bcd01ae04fc675800519e209ac151d07d19d909ae1ca840f03f741a423986b90e4a3b3209fccf300062f341ba8b45027e00b40a1805518f903960728ee8827f04fc679419f906e3392016c3bd005905ae1dd8cf2805b33c46758ec10d321abc0028003179a00b407a8003179a035c06c8892827f0fcc098410380062f3406b8143005a001408186b30d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x271a102c2050b590bf6011888285f7061435841bd8b6206f2163c63b1ea10b0e30989ea858318f451342a98a9e2302131c5ed04c5093e2cb8f24848b143451941eb88f614ea04ec09f013907360e681c303d625e4301859305f642d448a41cd839a08fe4be81c303d60bec122897b25d625fc11f8978848b070c28f824512f107360f581c3039a3d3c0a2896f114618f4154897f05f6245408a824f12f6169c7238964849f070c7fd856b049d0aa60e181eb0ffa0a8e15b833c839b25e44a581eb0efa16842b0826b039a24ea135c5950d1e1cd43be8b2d06ca14247f841cd83860adc6e8895915f625ea0e1c219129616541358915039a25f43008fc90f4e070a0e6c2a304d6245449482a912f607344bc90530e11093e1278978854709ac47989150c7e08644a58595125225643028dee84d70864154897b0a1a252c2ca81eb1b9e0b7478f82f5041a30144bf85a505461c5c4be86070c320a1c8b1914506b5086610c856112f1086649482c112f2164c10c897d04e609ac154897b1b9e07aa10cc2c1043225e42c98e4c858325fc15182c10b4a24a41398e450e1a1a3c2e8859312f10b06154897b0a1a24a40f5929b254a1da448a81fd12de0b0437d87091c890b0631d892903d60b0c91d8113022a176445182e513be25e40c787c68553106c045c08b12fe24a443782a383d60b9c86d88f284d7245431f89590c0a45648b792fc811707ac43b808b12fa183448a863f058e25e2045c9790a1607ac43b89290b26086413980e90c0607ac48a808b0e6647444a587090a3223c4451421983d618fc43b891483d708640f5897b12fe23543738978843309ac49491bb11aa165c0f5897b043225f42ad91d1214a25e2135c26b127608644be8ffb078a37fa135c39303d6086485d897c83d707ac8dd821912fa09ec98681df234a09aa147c4d71abe32da135d1bb12f209ec98681df132507ae10c897d056e08644be86830c3218d46e88979261a1e2c2a681eb1275093e49d899b12b1086631188d512f2166c10c80328387159c0e18624848b25ec1228593214e1694285860d0ace365c03a824d83de3902122c56723661e9c2c9928f122908fe2c986231e3225f210cc97d0176245431f8567043229e44bd42198ace4bac73d897e83f7167c6ea80c7200907ae4b28d8312b107362d792871bbd070e3078964837f0c2c143918d1d6a45da0d0c5932291067e2cb87bc833b2b9477d41899d0639640698ee71d1245920bad02100b649ec82f416f97be18c45fb416d8b4e155c8c0411797da070c5ce410384020cc42af9014805f12bc01784cb020649fc08b8fdf219a404423d911d0342061443492b8805f040c93f90111fbe36fc30f802f088e120a098cb4b172d045e26584af0842109c16040b98172045a081d05b1b7e3f7c064822a81d3218404bc03f0132025c0a18864807f04c4429809910c2164c01f40938132215c43080970b3221940a18853007f024c01f84068167458c185828720da03a441e40998132218404b886510ce040c90888630c22169c3b186e70cc2211c94180b310a5026642a88590132215c43083690876157c2ca8f4b0e4e0e720b5c273267d026604c813190ca025c430409990ce0264098885510c2216431d899a8263219c42d861324221e3c43184bb10c2389c43341059d0e12fc79d410390ce0266430865b208e216442f8097207e219442a80990ad63cfc431409990b2216c309865b208e4b5442f8861012e219479f886301321d443e490f50f4a0de42d2850d21e102662c98f4c8127025c43281430206024c04b88650b26041423d8855013221647798866820b025c4328853096a04c41398104826318ec31e886710ba185c4f94105812e21942c986030137190c7aa8711086e0c8c0c788c48133164c429809710ca026404b886510b6215404d88588207025c432813110bd026601f8862812f05ac04b885d0c7a480a04bc8530c46025c0818867108e166c2ae810504e2215c2b68ed70bb648f47c7409782d6276c4338593013221dc271809682d7159c2c989db10ce4bac85388630b4a18347208ab50671026642f86230faa026442e89db10ce36fc2f4878702d502662ae81670f4e02620b5c10510ad059e2c9860302bf18f4399410590ca157442c870b10b5024e049886310ae166401f88528127180c0af88550126211c082861708f627cc42e81db0c7a1852082c10510ad024e42b8093020b0414432409382be215442b8877012621420afc8530aa6215c2cc90730ef21e5421d82730bad050e15b90a725d619ec18090d1120a491209fc4b51b21026604c86248263138c42986030262211c2cd813f1f260b9c6ef85a50b5e101c891413f908e214c138863d0c7e21744289179036604a413d8a7a826321dc2718593012d040e0818864820b44d41b488588207159c72487a70c76456c42340fba4ae3a8207ac18f209d03965d2886081b316cc94d40bd8c26130422e863b0c0a44c47a8874f0f7a1a4c3d1816d017a1d5c20982530e4211e206bd021146102d688b927c81670b9c17490db10a100fe2d7803e812f214c04b8850807f377c17390b30976185c430803f10aa21640598dc910ba18f44cd40b390aa216481f885e807f19ec303921110b6217c01f8dfc8137185c33d85288133183c42d403f812e214496a88590faa) (q (ReplayFast.packedGroup 6 0x3a47fc87f68293018402f814901e603a2162c5a1041a3b120cfc19f100a1fe43fa8f3501d203cc3ec82c5028a1fca162c06500c21d0c3ff419f833e20141e387ed0d06181c0e6880904421fdc8eb80430fb104c6401805f00c604c42208b43168e160c2908b4c8263200c162805f00c62d742c181308883017c2918525170a160c5a942c580ca017c75e8b4885471cdc7e3419f839a201402e819f05461f920cfc6070cfe08848eb87d900c2017c03180e9032a051c36586d10df20f1c3f682c50bb2067a21cc5352489107611090408837188c019441782260f2426d44158b9e4814273441383b6159c2cd8fba8823077c5e5440d8b2e235a1fecdff08f638c485681451ac50fee37991de814f01ac03680a701524cc2069c0d308a2168c6ab43f99ce208f21ebc0270b42145410583d687eb3234649851718e90f9e32981e11fdd0f5e2c490290b1904a60e6803f0252065444b41bf837e19ca1e9c50b0aaa3ae21e8d01503b64d62102c205024e288a1e6c3b120fd0ef698680e5032a42220c0c18125cd0e7e30386171d910e3607b8eab0f7e28c21c4ccd3199a0e5466c436d83b625321a5cf770ca600d21a4d27b071a3552199c63b1f7d0cae7558e8f04790bf611e803b0e310bce8518e5485b318ec3e287332001040626085a70692464421e8da302010b0630f8b2084cf187c16e9177061645d489981871b8219ca121c63f115906b62ae89868097187c25a844907260f8433e802f09c60bcc0d685f10bf6492c16086750ce21e3c28182fb1db60a4413392cb0ade319468a8c251a8635348be80bf0096104400084410486103439c42c188920b0433e89e305b23aac43c8f6a85b33aac06481dd1c5244ba160c4b508920bcc0d685f10bf6492c23d84f7259615bc16082b905221fc488983d71fca167c4f485e885832f846128c93021a03a20d6c449035a195416082d91fd50b0625a84490cfa06b432a92cb0ade0b0417e836106562f8415c83331f1a141a195cfa11492405403c901285fb3aac28742c18ca219541728ddb006506b60d68db684b3043407241ad84b2112425a867d035a133c965856f0cea140c1958ab0835b12d4224864d1426096416082f305fa028433e92cb0ade2ac415c830103590bf633e80b1259615bc55882b91fae0c0485384f713910bce33e84d117362682160c4490cfa278c160864d05b33aac06481dd03710b06224867d13c63b242b780c9225d09663038db6844732cc67381f117e5074612d8258837b2a1c53f85cd14f5067e31f819e832f15848f24191a43a21d2082cc89183204345eb406f80de04120b8c171032231ec0fa8c7e832307c40f78c8a82e331cc63881f318f1041641d88490332212a037c89111ca2232027c83f10d9010e260863b008623bc02183e1087a10d42d585a909c6196c03784d71f5e12240828195032e064402784df030e062c53b817114e1013e215842f158e2af4032804f06961aa2082c65b09c601bc02183e11f5e10f409d86ef14f901be02183e1087a10d42d585a90b4e138c2608ad108a20e4c0378a8309d603443b6842308421d6c5618ac9251a0d2c74592bc80df138c2288393032e0644037842308422b0c564834b00ca1072037c0cd08a9010e1e683bd02760744021806f1ec604141e8876d22da0f4c44341058b3e196c31d84e309620f6422184ad06c20db42fc82451e460bf46ac8f4f138626d42c991b080df3d8c0e880430ad618641de859f1d9e143409d82bb0c7604141ec8cc720b20bcc6c082d90b4a07f42a383a1073e1e9431990650f921a0c03786f111fe440c4738ef7044504160e880430ad618642868105022a4a34723875d0b4a1d4c2a083791e8904162b584c10c763fec4dd86c510e1010e260863b00860414301859311fe0b043b684e7087e24e2082c1d10086041430c83bd037a143432d84e309ae167c15d84c1127a10fc36f843509ce0ba42d2876d21163e142c387010eb60e2481d8c2d251a26ec15b88b307ea3502082c3cd07a21db48b683d3145a24f4507843f02090f4e40186030b260b0405e8a0c87a30f3431d875b11fe4a34516404383a2181c1de859f02760aec32d84e309620f641e884ad0bf217ec2f98f231806366c02143d187b212c4303859f0a1a06f430c90750bfa010c22b91091ab907461de859f079a0f2c32d84e3130e14340e883d109620f6482c90750b4a17bc2fa85fd008610dc21a43d1879613041e8876d22da222430185930582378c4f641d1877a0f341e589870276130430981d107a21db48b688890c06164c160897487a30f2c31d875b11fe4a3451741d18b3e3b3c82c8cc70b4a435c0e843cd8b4e47146d183490f9e1dc48b6810110fd0ef61e683d1077a0f4c260863b07ce065470d83e514050f9e43d83e58ad63fea1e9c63b07a62bbc4d688ff0eda45b443543d38c761f243e888ff0e223e744d643d19266130431d843f09ce1db447f894c879b0f2c413863b140a399c47f876d22da02f44fd43cb898218ec2de85be877b0e4c2d38da3020227e21d9c619241d0dfe2c9893c86eb12fc332401d87b200747914371a02a0d961b290ea86d70b941bb434d891e1d644394349887e471a0ffc647175207fa1a3c19b22490136172804c867b03cc24b43398b42485a131c5f304c50c7643c9198813b1a1404e4311805e) (ReplayFast.packedGroup 6 0x11c0ef80c305be0a1c1688047023e021414c912d00be018c7558b05166e21d402f800700c609645954085850e0b7c16b919f0c36181c032805f00c634145a7902709ba053468480d1010a28a406940d180c60194682805f169e0344069c0d30399047e0618047038a0c2425982df10ea0812061c7ef0186011c03080630fda20247a182e90df61c2418d925104da1fa40cd87d281a72a3468340d187ee3d4a061c0d1234e034c061911d216643342c1831300ba02c40608e3a8187034c068804700c2018c08f8e3b0242049461e80c324d214ba092c06300c2315c030806304f6315418c826f0fcd0486068804701a6047c337806300c2317409082210b11048603080630a1a1454401835518b2149c9298c4e823f469c30b86070b06377c0c691db2581034e0688617008e181c06985832166377c39692c081a7034408f841f0c2e181c02f8063223a42cc0c29091169e0a442bf85fe81a319ec023860701a2034c090804700c201940318c5b04be049411081d6824b0194030806318b6011c0908dd903aa360462985af18c231ac401867b0c2e181c03080651d9218c4634852518d9048602380d100c201940318ddf0242316c6c090b10af2160462981c9157231340f78c5e8243011c068811f8cf6181c069c15502ae110a068c6170c0e019402f806316aa2c74068911d1bbe127c2bc8581235d034633d861700be01940318b55163a181c6ec92c103aa1cb45c492e516d23b2414c8b7d04f62c2423988e116c5011e303806500be018c22380d1008e034c0908b55163a047c88e90b324aa0bec076866c823f04942238121163a017c032806316aa011c08f8b6f24920cba08fc0650242017c2238139171a034402380d3023e2e2209cc44700be01940908047163a37cc5b7812501a204e458480d317120ce42398b7d170e3c245ba81a102ee1c720d0c05f00ca018c5808b5482ef017c032806316aa14fc2998b491716145c59e8f9b03e62d8a092c0d1008e111c09080d3116a017c03280af163a04e45848b8922322dbc092843103fe2df2092c06500be2e2408f8b8c8243011c0688607024202bc05691a7085a0c540bb81251f0642442c291608243034c02380d1088e181c0908e3b02ee068430b9185223a0bec8e041a185ca38ec0d0805f00c637cc5a88209200639640db420980c6017c71d8139160a2d6c2788b5303ff11cc19c41b79c1a009406f8e571ee20f7a0d0c25b1add05de2238e3b01a6011c17290b302ee39946b7417780be111c0318b5f01a642cc5ad804701a2047c5a841218c36034c02380d10b0642cc30381211e5a04947c190911ef1049606990b3008e0344223806100be2c8c592811f162d048606980470b0642cc22382e500c2017c09084b924d604945918b25162e1974404412585ca422c0bb844700ba05ec08e907900520114333412181a642cc02380d1088e181c02f84f120620f7c8e08025024204e492a8125067206845278b0b17022de423881b7050a20720dbc065089e1dac2738455105220cc1f48d8483430ce402f811f170a11cc586412580be2dc45b68b0708e620bc41884bf1059048606990b3008e0344223806100be2c8c592811f162e0a4458a411f8cba0ce441c84bd1065034e068844700c2017c03180d3030e063458e8b130b06377c26b40d381a2011c22391e11b5e181c58e8e0d1f06127c01185ff09b2017c03280af086610bc28681211005011e223804700c2017c031811f1eb1011e223806100be018c7ac81250c0e361c223805f00c6011c1668b4f0c5e2d62023c209024a011c107900304b62792023c123088e049417286071b0e167c06990571eb63fd402381fe81a701740918499034212e41f980d3217106862cf805d1b863f9a092c0d1088e181c09281a10c2e469c8e0820d036e0b2c71d41a1824a0344223860700be018c0d083dd041a38ec5ad82fb083a186c8e0441d888e017c031842124622d5c59584e503990f7622380d1024a06de37289e50afe3ec20d0c06100be018c8468f58824b111c02f806500c608345aa41219e0207b45a440d18a5a034422381a1024204942d182e500ba019402f806307b240142ce8fe716aa0984969800d0416126411e8ed115fd06861ec8b1c81a30b9430380d10cf61072068c4b3088e0b94030805f00c61fbc0d081b702c22c4c9358b1708ae2c74030805f087a0f6c0688b1e8343018403181a0850b20e41748914836f06dc60180a309661684092844700ba0a1491583dd091e082c0148039088e12cc303890306d5123e172823b047239548f4428585ca111c09085a1147e12cc032805f0bea17f42518b6f17120ce4142860700ca017c584847316fa2e1c1d78ae88673206441882e9101906de09281210966111c17281b702ca39542d0823d06720a0222ac06100ca017c031844f0e620fbc22a881688af20a4174880a88ab202c40f86fd1e85113e03080630df2113c40d88331e86203a227c6f90eb2018403280630922124c7988812848b091417a42a387de180c15141a19072068441a89150c76180c7ae40d980fa020c044852d023e048c106908701b20f5c1229098888f01f404180528887088432c44419162067c3f782210fca48d416f87ed0fea18fc302805f00c6093c2cb844e833f067c40287f50c0e11041108ddb0fb111060a486cd0e8e))) (q (q (ReplayFast.packedGroup 6 0x1fc7308418826b063c2744013a5d6188c2b78013031a06dc03b87a9017601a432d8393010a180409a80bd25d104d67eb8069067e062c30f867f060226a41f084bb026a159c311831705c20d0407b8481030230dc6008ca104523c1c5ca41b7a5d6012a0c6c0770f4e01a432d80130726021431e809d8c02273c39940138026429a02ec0791c99004e863818d00ba16d404e808d00263f34944401380ba0b8433f8012813b16d402e85a1031a027433f82e1036e4a2400941b785c2007c00a83e71425063604e92eb257e0044311809f1f3e36fc23e8b1a813b19fc02e82e1013a029612d91ee813b109c02e809d00ba0b8484b8fe303f5017695f85671fae063405281b700ba2d940ef8ca1077a33720fdcfd7060219fc02e8340836f025400892bf25d62b2c0c68623071649ec2428d54814b063403480a5067d063699492eb1b7e429c95f8011104a41dc1a485b7088902761808dbf013a02c47f1822d1fa501c6944827700e106062b38d53186e31bc9218d0b01b62454074824b08b239ba038c4d1188101a6017862300d2159c0c084b10fe212040388ad683030c0403482e1031a3f5c26a84d3005e19fc0468fcd251206041a04069817620947eb84d5214e01a411581fb06c201e403b87a70e8a159c300873313ee18fc2f18469133101a6034806b15e1063625982e31fae135426981b7031a19fc2d08fd321d208ac1818672831b3f5c0c68824836f3f5c0c681b70b4220920dbcfd70cfe069c0c681b7044e19bc259802f23ae17b42c3841f1e8e20920dbc2771049063625982e309aa134c017867f031a0f642cf8e2d0b6e06dc75d80b11e3a01fc10f40938126226c079894483ff47b43b341e987f622b20b6c2df221901d62d3854f0a16164c03a824d02d9075e33a89a916510756189899d107902f62c9840c808f011c05e41c3808e1a320dbc4330cde0d0a0d2c26f04e623b20d0c5930c06274a0cfc4cf0ba506363dc8da6830b271477c89b682ef0d94571414b8cb6052a0aec185030e44720abc00d1da9055637b8d20829b25dc04283930261052e4ab808506ce164c2af839321922762098cffb25d615c2025c0f7009503d605080a30349022e2a2808c810b25dc045893912ea159c042894912ea255c2c78970810b04c44ba8085114203d40a58d7512c5052e4ba895700661e9c3bc85670b4602241728f2912e217942c9851881eb25d409889270d4637943d8871101ea04c410c867d12ea021445084490d46379449385672416234c30f89b2810b249c13986a31bca1ec43888084826325d409880e902961a8c6f287a712c61de43a2814d11423fe44ab414d90864bac364414b8ace073431587ad0f5e1a3c3b8814900f2187c7eb83010976105422c84e9086e22840c7920a8293234c2098970826325244ba85670c561ebc3b887ad0d1e1fec30f90a72216169411f86a31e1a4754469408b8022022c09c8926811725c42b0859304e60c5c4ab8605029215ac4b9813110ee41544898fa512924614450932d011611ec25a809a829325c418b89570c0a19ec30b8e1f01d2070c0cd82371226099c0a3ce130d4904e61808ffb056e15ac33d86170cea24148ae8f0a82631b248e88926824b074c0f441218b2e06648a3411f99522bac10d8cac81a70fe446140d19a9a149469b40718ada15ba032c19b12b1018e302864280c309bc2b1405f92a222a403888da80bb35ac6dc4047808e01743d3807680bb019402f87f300c219ac02e87fe80bf018c37880d100be08943f240638de2034402f806301a5019603287fe81a7093c3f540658e5201943fa40d1808e034c03b406580ca017c2cc8f4880c31d6c030806501a1034e3f787a70ffe02ec02ed0530fd9011e0cf87ef00ba011c3f240d181a21fe2023c04700be018c138824f02ba1c34042c0c30645011e02387d880bb018403280850d961d64068805c810b0214023806100be1f640a3814903261f5a068cf1309261184415405d80ba1fe2061c19301d1017602e8809100a011c0cf802f0fb21fbc0e68f1703321b443878f211e2e1b4c3ba911d097649f202ec05d010b067c3f7405d80c2018c042805d1e2e1b2c37c8f430d9e1cd4369863b00ca017c1f780c3104619ac40840c38c06419a02ec0850c76011c032805f00ba19ac3ef82a30fc5017602380850fb601743f086ff06f902160cf87ef0b4218ec402808505ba19ac0618821106a1664301806500be1e8439a83f106d22562061c4af221902163f6806100c63d0c37d870905d2391202ec047033e018403187db1e861f72023c805033e110408f80c30c0e186c143808500ba011c81380d0808f02140618121059a08843f7804705be181c032805f1d562da45b780d31662053c32c862f170d034e032805f01a504860908eab1639048602e860701860a1c30d9027023e0214068c5852671017611080d10186021410782870c36047c02382df0c0e017400b8025051a0c24091805d2346192425c8121238202c40608b1c8243048c00b80a3246240b40ad40d1808e030c042811f01a21fbc032805f1d562c74166814b16de2cc4069c31904f62d8a068c0c3010a0a1c30d811f0c0e409c2c291632466119a042c0c3050e186c08f804705be181c02f806305ae44b41688085052e03441288c1b16b218bc3188d87238213c4819813081a3) (ReplayFast.packedGroup 6 0x47613485eb0be20ad40f281f8805b159c542864f0ca200b47788183021329d40d480e8805b159c5428e59005a428c08e810913c22a5453a81a901c9069e2b38ab0801b02b405585eb0be2069a001c5eb0be2000c05580ad1cb200340d3c335065a3a74157400d800600343038f6e801b181c074864f0ca219143268a85035229d40c181091de203dc7d0884e8007181c065864f0c8a000c0e081a701620a040db8acb03724b2c0da800d15be06c428185588373032c32786450c0e0e1c8a5842705e222fa0dbc6070371000e30380cb0006069c14081b703730cd47b78ab0836f000c0db81a78c0e095c13a82b9034d06de06580b11d1e193c3228607152a2a449658481070e0bc48a54003819617b42f586071d023a1413e818d00064b2a0c0c607184d003605680a3015e17b4326800d030106d62f6864d261d06c62f685eb0be217bc1ed8af48357159c56b41a98c9e1944322864d021a3b7c42741a78bd617c473e40cf819e06d20c6c60703610606710858682db070452840f5840e495c6b7401181e6441a005d01b126a05b448f82a1127a004449b859301d203d4303800b131a376c44c416d926a00440b684b5095e24e422f89330016455c49e416d84e624dc49a80e902da22647fc901f11e105b61508011126a24dc309831701ea05b44858ead1c3239748c184c30e12169449c8745030224fc49e838120b224ca008c1cd0022250c49a81a7035224f40c689d7127212fc22f81ab001603d422f8593036e242c25f82b3082e36120dbc2e9097e36141ba83c90b4a3c120d5c18d127224f44eb82a1123e0f1c7fd890b0116164c6cf81451131069e49e818d13ae03d41508935119624e42cd84bf034e247c1e38ffb1216022c15981151d6622620d3c4bf127a166c005915b0eda37dc0d341a9830224fa0c6c0110319069e0238936831b069c0c6893d0016073448f8199034506360d382a1078e250c0e6818d1215069e49e89d701ea0a8430389431132069c34191d6834f164c005891f02d6242c0e282e7034e14b4465408b86de05dc228808b1a5d068e0d1904e834f180c2cd8f92834723fc3844181a0360dfc0c0418d808624da0c0c18d03020a840c6855b05c21a0c2d3861113ae0adc16c418d801624f41e988ca830f47ac6c74181923e21bc17390db1d5903d60c0859f01e906060c082a11172250a07ac0f5123e09cc2d088cb01ea247c00589d7030e15444eb893d119624cc0c082870542186c32a85910c0e002c16882d303fa083c2bd8113059e116c8558899038a0d3449c4187927a15844eb80f5123e002c0c3865d2245061e4eb80f51176247a0c0c5a1119600440c0893d0016242c4a18d010b3e1c2420089328303247c07ac011128624f415085a1056e002c47f87c9030203d407b868903be44f45e3418193ae0a843298655254e3fec2a682b70c8e164400581cd03d224ca07ac2a1056e0f3c49b82e71bce0ff204ec07d0106436c1438ae51e82301409186f4811746ac0e640798cfa0c2c8998dbf0c3e06fa025c0f7197a0dc45e340498092004c025807901163e2c49591411301022e3118567002600cc02481cd009618042c9807710ee176c3d387af01160d8447f8c090ee2375c31f84371212417444a408b811a076403b808b0f4d01e603c8011013a01dc3d787710092012c00981cd01ea248c890889c81eb01dc80387a6813b01dc3d78771009201e4008804b002607347c5911e80f3012c03c808d03be01dc3d3804b00f202340ec88770117022c320809c81171f2c07a894c80f301dc3d383930cb615b4042863d0c0201e4399404b8026188c02588770065012e03b87a70096243c31f88ff12b5012e02580770f4e180404580bd0e6618fc48b8413118d022e02481cd0b3e159c04585e30bbe01e4313408b8ace3f2a025c04b01162432025c04b0ace163c07ac595122e18fc7d6408b8c7e01dc04e87a68097012c31f890e809701dc3d386010e6616542c989f88093012402582e5011612dc7f4408b90ee36fc01780f50bd1012e009841a809301e403b87a7005e180402487330c7a25c2024c0490ace01dc3d3867d005e180402585a5205e0c2c604404b80261e9c3d6868f0c02196c39989f70c7a02141b385d111f6248a024c02f00920f5c461808c80933f942d08dbf0bd202840408d5b089a06e41a780130cfa00bc03b87a70e8a159c311818105ce382c024844d0cfa278c0258482809300bc33e856700263f942f4844d0102187c03b87a70e8a16840dc8dbf0142356c1a7818105ce19cc33a85830afe382c0518fa30472022c32880492496491c751418186c2061c0c781a90301061e22689e307760dca0c0c923136211a209ac4b706d5047e31e84bd05662bdc7a840a58b2a4a7203fcca9023e085c5b0406985c6069c348807f203241e2020c675086619ca016d0a303c5004e00982e300d219fc30f8acb06023f5c85380411fba06ac4ee80bb1b7e0294944802d1049010600982e3026a010400f801507ce3fa2020c13500263f5c02081a3214e069c3e1928120063a3c0f14041826a004c8538fd706022b2c30f82e300d219fc7ec8227014a48040c389e103c6428c72a804103ad04d603b87af0ee23f5c25d8013214e0c04565861f05c601a433f8825017612e40e68fe9026a089c052802d89720b8c740802d1e1e)) (q (ReplayFast.packedGroup 6 0x1a0409a901d0d0237fc10d80c70bd1086e60585068433194c8da42178b8a43ca107d21112d101e601780048007000c03c4135800604d2104c00306d5081600182488397000c0e54009800600220ffc00322f907ee0018ee083ef000c1bb41e9800632aa0f1c0031b6d0776001902683af000c71641c980060a7a0e2c003249506fe00187f08373000c86c41b78006361a0dac0031b2106c60018294835b000c19241ab8006291a0d4c0031d61069e0019144831b000c960418380064b1a0c0c0031b1505e60018df882db000c919414d800639420a5c0031b7905260018ddc828f000c1ab412b80063df207ec0030cb1023e00185fe8117180c4ea40859cea225203ac1cd1152246c946896a80d312c400240158006488a006c4cd025607fa002c97100060054006808500ea3fec15b868305fe0f1c171800500d2023c1a2822f0115023e04290c680d312e4334400583be384c0028075001a0adc00a868305fe0f1c0348e31134e03140474069801a01d415b8085001611444ff8cc0800b02140068075056e0f1c00a868305fe0b8c25c806901fa431c002409785ca0d2a03ac075124d021604b8971001a11ec6ff8075242226f41c98085002a1b9c45888e2812f25c404b8393010a196c6af8393010a01d4006814713720adc6e88f3f12d1051e03a89270726021400682b71ba2255c0a384030399051e2d3897280eb01d44b8413f88f636d203ac14b12ee164c03a91f30f2635dc09f81cd0f4a258a09fc00304e600340a589770b2601d48f9879f0e22397448980150d02361c4a488b10b2601d48f98795029625dc31d840111a501d60018273001a052c4bb8317002a169c4b980750ad604fc25b8681026a09ec0ef8e13195a18c490a413f801a052c4bb85a712e601d42b5800b0b4a15841398593062e073421f85d70f3e1c4472e8913253609ec0ef8e13051d01d6006814b12ee169c4b985a50ac209cc18b8015028e22c494d81cd12260a4c4b1403f813a1b92006c971001a00cc01f8975009225dc4ba807503b2164c00a82e500ee1eb43478567001a18044938973070605ac1068912807f25d403b87ad0d1e1ba43d387790ace003400a80330b4200fc49389730c42143413992750b26175c0fb85a50a3a10dc0f285870a960d8482b84f0807f25d46be8076801b00340a48974801b000c00a922312ea003411f40378876002a00ac037002a00fa066c367001502fe810805900b6431c8828565002e027c96c403792c6005449388a10326255c01b92a91ff100de33b8110805b000c09f401592e200544ba80770f4e004c4cf8976801b004c0068976802b00541e38ffb056e1a0c4508913039a258c0218977214e0c048688905087100560a6865b2506002c7fd82b7013203dc29c83cd10f23eac731400d8796258a001c607000615d4001802d001a17b42f58607078a0ec42b7854b05362ab2001c00d000600dc00a80bf15b500561e0800d02f200341d78014806f181c4a0402d8c0e00dc01680cd07462b5a066d30b005b003401b8adb00062a8c06683c30059033601b800d15b6000c05fcaa30b862b5a01bc037001a181c05f816d22960334965800d02f3000c5708aa50b8a2b4a066c0cd09e63baa0b6c3c5261502fe30383af090500de01b8eef017e00dc0668a7315aa05b41d58bba82db2b5c0068adb157e452c0bc40bf9f5600de30380bf02da00dc0c6800d0c0e0ebc562914b259502fe00683790302452c05f8adb14e62b5456b817988e614844b440bf8c0e12041bc818d077600340c0914b00061914326864f0ca2181c28180c9017e3a6c3df92cb03060cac42783d1152902fe0068003156629bc5578aab15622a9c54f824702f202fc0e1418d8c0e120a0c0c607006e05b6006800315b62a8c016c5c515990036328864d001a00ec0ef81e10392459a006c02d001a000c32786510c0e19340b683c107760f14755823d081206340e08a4b0301060e3038eab24de0ae20b6c00d00061944303864d1522070408eceab047900b6863800d0006193c32886070c9a1c8c81080d7047a3e8407b816c801b003401680c90006193c32886070c9a04742b3832b1d56077415c882508120f0c1e08ad6823b431c016c0490b4a047425d81830ace383c0168ffc8307060c32786510c9a1c8c06b81750119060e0c1802d0351060e1e083c5030600b407b418380061914326864f0ca2294c52f85cd109d00b632786510059047608e818307860f040d541838306181c2408183034d06a607b8a62823b060c08e81a70c0e121a0d3cacd150207320c1c64f0c8a140c7778500823b0334640400d823a2aac006800b03060e6c1cc8aa71b3a2aa20c1c00d0c0e47ea006c183001a2ac20c1c003153e04742e68aaa823b04741e08aac823b181c1d241098a9e06b200fc0bb006500562f685eb0c0e15049654003a686000c00a806b003e019c7e88fc0801b0f145564003801a000c8408109066a2ab2084c60705722ab2006c64f0ca20034016ceab1461003600180f70c0e00b47d0864f0c9a0032016c0cb207a298a006c0cb1d4a3aac0ee8fab08120232001c607001a39b40d38002801b00340018567150a042408580171b8d0036001804904d2193c32886450c9a396400681a70652159c03b8ab70f5a1ba4347802d01ee213c80a8ffd023a062c56f865d21f9) (ReplayFast.packedGroup 6 0x157c00542078c363bbc31941ff81ee06cc7c59015177d078e46b91cd1255022e491808b119d07861988be71199076e22e815e8183030417e40098012260a03ac00900e9017e004805e839700244c341c1801207020a8c00902a106be0048ea68357002498a41a98012399a0d3c0091f41067e004916882db00244034167801228720afc00912d5055e00489fa82ab00244a8414b801224ba0a3c009123504de004895e82570024475411d80122892081c009147903ee0048a1081eb002446f40e78012262a06bc00911b5034e00488a8815f0b3488d40a9a452001204ac4b503ad02368108d9901a5021e137827311d1020625a81aa80ef0b7413b928905f2017609682d48093023c60282f506b60b7417a820d034d002600480490ace261431d805c807f168411a80fb047500ae09581fa802700ac0e640098ace00fc2c7803f0012164c31d807722b21e9a004c0490026489c01f80770f621c443d385670012164c4cb8081050e456404a8e070d4d0206024803f0ace00242c789ae807f00fc0048944807f02040438287012a2e9c2c9804900ee1e9c3ad87790ace168405d8f41007e14b4089804b03b200141e490bd0a35021e2c9804900ee1e9c30087830e650206004808d03b2159c35380770f4e18049a440459dbe0472015caef128d00762d184051c6a0ffa006c20d017600aa004c0770f5202540098045001a164c61c80d7026e001425880c70012021c286856d08ca41d2004c095018e12c42c980d7010e005c02484b12046462c9588f2320ea007477e8e030be602bc00482b480e30bb41778908801b12d403b87a70ef2159c04a85a30b2603d416e800d03b23f34118851d06c201c4204844d0bd10036009809501ea0b74022859300ee1e9c3009195001a031c054400d8c0201dc3d38593010212d404a85a3010e005c14580e708ca00341ec92b11e4607ec1038efd13ce040c7c8858a81eb164c25a80950b4606a406b8070818f082c3974045802601dc3d387790ace02542d182e50112199c2c981d90a321474284836101ea415c3bf8ee7008a39ca009c013017601dc3d385670b2639ec063407180ee1e9c2b38070826f180497441038be6187c25640e78c0201dc3d3859301ae3022043c60100ee1e9c04087ad0d1e159c2d18029010e30241ec8137080a17e421b92ef0ed102061ea8c08801b005c2d183d9231600346ad80811db1035e03b87a7012a19ac0b380048193171468940c7a0a6247204ac41b0b26025403b87a70c0202ec7e488c6817312940024095812a169420d856700ee1e9c2cd87790c0220940ed851b0a121da4054c15f0009025603b87ad0d1e159c6f840718c021ccc73d925c80af0d8c005404da0860012025c123041a091417a858b009a1434959402f87f208f47fa90a31eb500ae16e91650609006e2d184b50295000e04a84cf09a2000c23d8057003607449b9401b800611ec81080c90172025427784f709a2031c005802b005e006c3188dc5079a01c402d900d00fe028473180a907a2012a054d02101ae056c16f911080e3000c00d8631000611ec81080c9012a13dc063800b005601648068e63002e039c9ac401b800611ec81080c90172025427b84cf018e002c015802f1b9a1c8c08180a900b2403400b801b00e20f7c0ad8b1926b22f9c4474103800611ec83f40a9820602a41cd83951706335410e81548153086c054839916f6087466741038206051c1cb8d19199608745bb41479a4e336c10e8b9282072dfc68e821d19a1039e038815a8173000c7c681e2812b42cc30b8b21018e000c23d800b00561a0407380950b0202e431880c9204240349a1872300b2431c00b900b00e22c64081888a81933afc00140b9a19a42cc01786171b9a02e404a85fb1b7e000c23d861705620ab42b990f9028d02560018ebf0c2e000c23d80c9164200bc04a81470522023c02c801708cd051e001847b018e002c30b8b212166039c810802b0d0244cc6e68e631b8a4204099807f26b2423c80541339b0243bc0c64095800611ec04a40e78c2e039c8bf8dcd0522051a064c16d1109031e7778002817314d40ff4003800621e462140a9999208745b9400380060f3462140038006032499485e88007310c7d5800280e300bc30b815d25b20c4461d813280071a044f188c50cae12dc27f8071005649cc07b8003269a1592038c02b211200ac939807109c60e248448ccd167e334c66c840f017100ae0158071805e185c01d81cb03c100ae01580cb005607440388dff050101c601580710ca6195c2778fef216602a405693928153194c32b8fef03a2185c6208e59016101c603886170d0202a405684cf0082055c063850305ee0b940d7407188f6015c0e88617016201c472c40c7a19a42cc30b8b210d0203f423d80c7016209741c289a0818f42cc30b8b210d0202b476d82f08057185c06382330056067c45a901d018e086430b82330056067c4e88b2108ea04d480489a1204a114a0cfc02f09a2067a015c0c704321a0487f847b0016028c04f80c704320854017900d24f634ac02c907f218e2a3c00c80170036042c10f83df005640d47ff85690ae210a459d850504420e541b88bf08443086c0f78cfa8057031c32a802a843f168c0ba421b9a360e6468b413581623e1c8f340c7818e12dc25a8efe818f031c23d9020818f)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4702815e8247048c1b09057086e435c0628f6f21a5048e0048f6f1b65041e11084048207167c110850d020e16342d281fd057d01b60e690d7018a034c0cc8048801f003c081401f803e18fc0aa813703b601b2090c1ab0011047610589d8803f047400f8146823b21dc0a340419dda0104193411595b2071c141410f92d2130c6f040d980d208841ff40bb84660732058cb6b18c605045ef40af8d76043a048c0af00660aec0738603018a02c40e68091026d02c631f81030a1a180c06b80c503823dbc03040af81ae0aec05840a580f204dc0af80a5003a00ca052c45d018a01fc57c406d826e455c00440678c3e491c047405f833a0012025c22f006e175a024c0e7039a43ec0af402b86d20aa200ac015003d00863098e331e7a46a200ac87705be012400a84b7004246fc093812321b602bc16585a10096017c18380672172395c75b86f521be188401581dd0459017e2d0802101b21b92024c049033a049c16f820d09b6082416a806d04360b143434049a37e039c08980490012017c0b38f3f1c8e2b040e540498012012405280e70c76180c8b540a58226039c24883c90b4202ec02540498226039c0528287097e055c7cb875f0f9e0544310850d0091029610685a1011212e40db90030d0e06b405240b9817234ea081c10300fe07040ef811501ae09bc76f9152822b15bc96581c10821040e00a90d7007d01fe081807f2506069a03fd0c70206069c1e393430206069c34282b70c360cec4c7813326b24084391807e820703c4755926e818730840868c90817335042458c6280f70b7c09382d680ef15348e992ca80bf067c08184bd023900a6014807501a6030c02f40758c7618f403c80e680bf00fc03b80d680bb1c2472f80d680530734069805d007e066403a814700be00a409080d680530c5c06b816d0c7618f40738069044e08842cf812f025a02e413885f903523b8c2c38261042208ac13c802900f6101202fc0d3039a066401f80d702aa3c54368870f1cbd01760e68317007e035c08981150c7a09c4113815500be10f402e8aa1213e2932113c0690442089a08ac03f01ae034c0e6819900ef03148a3407581a607340cc803f01ae031431f8fc90c861c24369807524a2039a03ac63f057607340cc80c50162055418f827121560af478a403f81a6031401f801d028e01d40a58fc90e1201dc11d863f018a0b04173868b01d101de00e803102aa034c01f81470c7e01d40a5907b0eb212ec03b81cd00f20454997815e847723d40e64075806200fc0a380c500ea3f243b68155003a3f5c03c8d7f039901d600e816d23aa00fc0a3863f018a1edc3ac8074806300fc0a3863f003a034c06287b70eb200c40df8069026e045499d8f96806300fc0a380c50062034c7e48709039a23d40a54031803a00fc0a3863f01a603140b684b50cfa01e400d814b02be11846cf84bb0c3e0b046df803105ce111445b400b873a002a11cc395001508de1cd800a846b0e5c0054233887e002a118c37b001508be2b4800a845b1224233422989123832002c4a70009089e2548004844b12ac002422187b2001210dc3db000904b60968004842f127400241e989aa00120e2c4d3000906be24a8004825f04bc0024127824e00120d4c463000906762598004826b12bc00240a78316071204ec287014d01ae035813480cf019c04e4191800606420a6c67b073d04262c991f281f7000c4d240cf8ac20d72063c593227d029e8c9819c814b4c944e640778332029201fc877003b0314073863b21ae1e8406780090b4201dc01f800b0abe09ac0aa84b1035219ac1ec83d51faa10dc00e403f81f601dc06985a121ae039c06280cf018e00fc0a3816b02960b840f480a681f70314073863b21ae1ccc3ca87850012072c08486110a16169c71e8615042e1742063c077018a039c31d90d70e661f24067816d0cd6031c1ea8af323163c8c25d81fb2092072a03bc0c501ce18ec86b80cf00ee06a41ec82a7086e3dbc7ea407782aa033c29681470b42435c073863b018a1e8439a87330e12002403b85a50b4e072c78283c903561ecc1f681cd0b8a005472e814a80ef033c296814701ce435c03b80c501f5033e0d7800501ce435c31d80c50f6e1d642d080cf0b4e072c0a68f04835f1694067c00501ce435c06280ce8353039c2d285a720b2072a03bc015039a10f4073843502bd00fe56082dd01ce435c31d80c50b4200fc39981e90f92052c0af807722f505361e4848d02bd03ee0b5814a819f2d040af40a7814e0732062c593001102c605881cb0012051c31f83d2816308540d781470c7e14342a1854d21ae07040304091828e18fc3db87591aee167c0488005097e3a1c75980d2812302440e58da302bd024682c85a50121029e021815e801f16bc30e800e81231e940af407785ce0ba486d814680bb1b8c069805f0296066404880cf04fe2cca01fc2dd0b42083405390870dca3fbc062852d007e0174633822b061a19e4058405d861e017201fc0a70dca168416e8fef210e083407d8c0500ee00fa07dc15504d206a4004820d0b4217ec2868f1b03960424173853d07b6162c2d285d10f2a1e4c79b8d771f4e03ea053c8770a5a053410682dd014e3bfc6b7414d83b200242fd850d1e36072c173877701cd029e2d080a7041a0bd460280770d0e053424d91be8417) (ReplayFast.packedGroup 6 0x6cc918875b0e0603146b084c11221035e004800f09c6196c49284c1086a471c6b085a5125a0074601856b050234a2063c0e9018e066c8638c9a818f003c44b8eab0e464d0c04b8b8f19b2348c10e88c8818b0a1c94981131f8a049a03bc077186502be0ca80f317790086173800b0dbe003c0748dfb12490016074800f0016008417384e30dbe03dc078865b124a25547958ded0eda0674062874522720012010c00f01d203dc078800b015e12fc6f684e712461dd40cd871124a2243c14382df00422552057c0e901ee04ec078800b018a031c06780af001e1304273876d0eea1d143888e0512460d1c0cd8e5f121e40e446740af81a60ba40cd8f2b188a1dbc29880ae81a7003c49240cf801e1b7c64b819b1249031e078800b031e030a062c0f7033a054c1c640c3a10a13b205dc1f3194d02e605c8cfd03ea3b7c11140b983e207bc76f8d2680ef04345fb400b839a002403b800b009209cc11793431a4618c469340778012002c340847b076601dc05c84b7118a13f40c784bb04e602ec2ea8980817709cc2c98e5a8173002400780b101ee11ec34083b300ee002c32d8273017240544c08bd50b4e4acc5fe40b984e618ec2c985d7016b45643ca404f8012003c25b86810092403481093430e4601648639105012e3ddc02d8019002e18c416f80a1013e4924109810b04022cec606400b801e03a44918f95001603dc44b80f30012013c02ec22f02de2fea027c009001e1a0423d83b3125a24ac03b805c8017003c25b800b016a164c495400b801e248c495800f045e164c06680b900160b9439388c90ef2013a05cc4b71eee02d6004800f0d0211ec1d984fd125a01dc6e940b180ca2272052c59f01b102560078e388123186c0044005800a08942158342811b0024007828b0046186c0f682b1247e48da040c2e5033a3bc201ecba120f200f487c93410caa43547f34053811a077a024c0e91a7e002404880951d56020475f83c51b9a02940618bdf0072221488a80f700a6037c96e80a30896300c02480a8814b003c04a8eab010232443da90c102b602c40e6819b112d02460408090812b0024040807f08f60246806805900b62f7c00b809f0216030a040c009218e04fc0078009218e1efc75581b324d221d4729890302fe4ab42b5840a80ff36d40044079801e077c19b81a504f62a2203ac00f03be0cdc0d2827b196901b6007892100262432014c22f0b2a00a2032c0e9001e248c13988f10e12256c0d085930ac2414c31d8fb9121e258443b930880c311cc66f405d8b2638f200ac6110c2625a2007c05d0012003c036894500c200540749283039a01944a984031ba247fa036c009002a04e4004807900ea00547fd856b00da262203cc00900c201d400a9283039a10f426091c7216e1db43a2838107ca260203ac009002a4a0c0e6843d00c225848e383e512b901b600480152506073421e8061238e3a344c2406582860022030c955001e251c030836912cd01860048015250607340078947087a37fc7fd800907720efc697404382ee2c9a00ac009056e005200dc0090c6241fc777801b17e208dc5f6401b846a08e45fd40158012005407b8dff08fe01fc00d8bdb20fe3bbc5ee823917bd006e007836e802b00246ff847f05c612dc7bb400f8012051400a800f001203a494181cd12ce256c452801102722612007c061002a006c1d4896712b6235c4c2822f0b2e18ec1378f51001e3d5200dc01512ce261400d81cd0466010c36f92090869018609880088087259c4528043122d013e1058ff2802b002400a80e901ee4a0c0e68dff0b26013c02e856100c206540798a57176a2f840678d6b1b760eb41dc83bf17ba2f6c5ef898d11a238bc334800700d23c4419e921d12d901860048dd12506073444f88a71b4604e4455405d856e0022027c009002a227415b800912aa03a494181cd1ba225740278f6112c1013e09c8008802b082c0048dff08fe12d402e8003009e033400a896080bb19a400440158c76164c3019309119e35b42848014809f00246ff847f001212d403f80030b3e22cc040804f0f064c246d9404f8b2611bc0638749219e484a024d2630171011e6678cdb0472335201fcd331a8a08e469c4033824e4a4a018c92300ca013a014c03721a5007e2ee8540803b02ac70040158c760182004c00901ce18ec09b80c502be0054069898d01d1005601482e3026e057c22e800901ce435c0628e250e8e005403f8685012a04842364015a1ae002407380c51c4a1d4c0af8613026e11740e680490982011c8fe8032801f01fc05d4009803a04dc86b8029018a007c33f8009028e0b6c00a815f01a6003c0e6811f007d00260488008803b0074014801f037e435c25c8030807f01a40eb40339ea218ec0734029826e00cc069814b0c0a00cc062803f0052035c25d827101ea01b40af845d00f201748ac8075016a073202ec0330c0a00fc02e406d8c0a00fc06b802909760314073863b22b21c240368e5f027a0acc05240f58c0a00cc01484bb018a057c07a8d93039903d603a8f5080f306640e6813d132a01e2031c0cd023900ce019801f01ce018c00a80c521ae04ac09180f4825700cc00f801c80c7052c00a8147026e3404388863b018a018a091c16b025500ce00a8147029600cc062863f21ae1ef43a587330e1204dc09181d9115e)) (q (ReplayFast.packedGroup 6 0x28ac143809f02ca46b200cc09100b60164050809f0032005c0f6810b1456038c15540c592ce0314029898101b203ac4c281cd0b4e071c64a40c5818a261426081cc818b015402983c50189017e61190c10cbe116c230805e818b260402a81411a6e094c0688d4d0c8e000429080c51a9d050602983a9075a0d541d383a104a6353469e80491a62191c32483e307fe281c50085c7215d02b60d88f7e815702ac05685ba824b093c5da4033a52600cc08990ec8247307c647810d17b9048606781df261a0954656402f85ca168c044802e822b168c6ca40cb88a2032a083ceab0072076a076c1df01ca07ac656405d823e2f8402e8bb480ab11fc029403d80a604fc81083b700aa2bb401e836e819303246a7407f8b461022029c07f00a5032e1198048816f0f4c4a740958b8a3432029c0950262050405b86470c92014c065918713820122065c0950282039c09880b7041e032c6cc90210475014e02980cb0351014e04a81410a6a000409880b70c96191c0738d1100a607bc661409582da02546a38c03003a03ac090921b02da300c00e932706b210940c581c2812b02544b4816d039a13044c440c5824a491204ac0c51a9202540b680ed1476067c747902a81db05b47db843904ca02440e981e70c8e02da04acd4b01da34d42d380950c8e041a04ac16d012a041e04880b6812b192c7db8075012a3ed408a40ed818a3524076820f0846486a076c3b1071d03162a680c480c7164c03140eb803a3d5a071c2870245038615882ab050e06b206ec0ed01d6023a062c091018902ee30280b0817301a408340398c92192c1c64021817200e401087bf1dbe03dc75582f305be28c410c84b700e102e601c802105e63aac76f8e230f7e024407b888501ba037c07092dd056a0594001807105ca08f2038c0491dbe0bcc05d87bf01c607ec05c825100e2031c64441fb8092336c0638cd88177153411180b90175038e0f580e5196500e60108e2300724ca40508885222a3b0c07181fb03d9095e12880e48063020c104400f801e00c212ac00f2375081e00783048013081c004408b801e022a0f1c00f03c507fe00781fe80d701ac004400380060022043c00f010d094e956800884a3003c6c641d583aa00220c3c1870011093e007860882bb05740044185801e0612126c00f11c1092e00792688493003c8f44191801e0644004424787660022094c00f0251091628880088313003c0c4406f801e01ba059c0b30011026e04d8008847f003c12a423b801e288211bc83d001108d6007829c8457003c92d421d801e2ee210dc00f06a1084e007920c8423003c352420f801e3a0a105d185001107f600790e283e3003c42641eb801e48820eec00f1cb1076e007890283a3003c8a641cba3ba00220e3c00f231d070e20580088383003c57e41bf801e199a0dbc00f1f6506ce0f580088363003c7c540fb81f600220d6c00f245906ae8d280088353003c74841a7801e38da0d2c00f059106860078b34833f003c9594195916200220bfc00f10e905be007884082db1f0400441679c3e00220b2c00f2491057e007923082af48440044155a3c600220a9d1d1001105460079196829b1e3c004414ba23a00220a3cdcd0011051662180088287377c00441419b4a002209fc47b001104f63198008827318b400441378cf60022099c681001104c630c8008825f003c491412d801e2482095c00f112d048e00783148243003c140411f801e06ca08ec00f125903f6007892a81eb003c49840e78ad60022067c00f04f5031e3188008818b18e400440b78c6e0022057c00f1191020e3178008804300240b7802080e3003c1398b348043003c0108bfb04f6031a010cbfb018e003c00480210cf6039c2dc909c80bb003c7154021801e002401080e72422033c002807117f6012405780b717aa396426f8bf900ba2fdc31780c5033a0b940c0816501fa020c7ba40e7801e2fec07a80af17aa396400480e7019e00848e984de81eb002400780e70976000c08e80f517a904760388bfb14ba29842e48f510f76256208bc009001e03d60e8909c81cf033c0028bfb009203d40738bfd022e04745f685210ac2290208ec1b10721045e0388021022e0ebc5fb40f5801201c4024911d01ae0a440a6811681cf033c5fd84f9018d035e00482992239033e0078bfb1d06031e0578bd4818b003c0d98845177901c60078bfb004201c427180b7177a24940cd8561110102de00780af241a2f52038c5611432156c03840af83e607d45e7811b179101c6107800880bb130c25e85611471008602e80088017003c77b400580160084002800f01d2248c0cd8f2b0eea1c449288e5f121e436c467400581d20084002800b00e21b7c067818f09da1db43ba875b0e22003c4929251015d01c6007800b01d2008400280c701ae249430984c1086a117400884e704a6225c3b6876f0e8a1d6c3a98e05018a11e4038810d016d035e06382ed05d20bac06b40af801e03a42718911018a227c0d980ae81af03a479587750e221dbc3a9876d0eb61d140cd80b71222031413988f1113d02de004800f009218c4271865b0c26130421a8dcb21ea3aac06b801d213a036464f8b33190e02dc0e140d9801e144a06bc00f193a359c5c8920d038602dc69240c7801e03a4271865b17ee03cc06380d705d2066c7958c9b0eda) (ReplayFast.packedGroup 6 0x7a40358657022e030201cc14b0286002c2c0803b1cee009c95b8003023e008c00c8015026e0244020809f03ba03a47558e8f020a00e458781ef143500e600a80030286002c0a28583063a18f405d81cd025222b444d400b8296002c01d8027256e00e201dc0010032024414581c90569002e0a18003023e009c0118019012217e42fd82b51dfa002c11b90a3001e16dc2bb857f044a195c10380cf26b201bc5d98baf03de2eb201cc003023e008c00a865b01d202c40948c83177e311c64c80f30d8d009e00c8091050e0c2c0598143056a1604152402381ee03ec0118003002a40340e680f701e2051409b80390972075c0ac803b017a009a01dc59f04420ed405c40398046000c00a81cd028a153401c863f122e2434122890e8073005480688f701d20ea409b8247028a15340f1808b048a02dc466402781d20ea431e92e903c61d1c7ed808a804703dc17985a105ca011200ec43d025900660008015028a0a5c0a184391d8600040488015028a0a5c0a184390292052c00c80fb093e074c0e780270046000c116821703d206bc2c6865502a1006600082970536024400a8145028610e40a4814b217e000c08f817315ce074c0e781bb004e008c116800f042e16342d080cf00de4d645cf8bb117662e645db80db057a090410140159d7e0052005c001026e024414c8ba30015005601c81df0002000c06380190072033c01d80fb003a06441d7801502e2013401e80d704ae00fc0fd8ca703e632ca01fc0030322033c0b882571d5601246578b3918224c6401f4049849a173466a8061182900fe6578bc5167232c46088cb71c460fac23984e51c1227f201ec001018e00640018039019e00ec00e8191009a03ec1d7801502e23aac09d8091097600fc2fc85090bf6075401e804900e21ed47118885056a028c70480d501be063407c8eed11ee01441008a971ada07c2028c05102d20464361871f0b9a32bc6588d031975014662481f31895012600080c701222e840ad90c1083e0ad40c6804903c1013675586530caa28c2024c1710a0a0124074403f800212ec0638019003a00e40678191000600ec07d83af002a05c47559329012249b4053803d007e2e840ad815d083e127c06e850506be08a42038067038a014403581e10093043460881f3181d00fe9948091007d005600081911d564ca40488015052e17e40a5849f02b600fe7619115037100f600180e50342392c986403b823e03dc007806f26b22f045d9803f03ea2eb201cc877000600e4094803d00723a9400080f70006047c00e80c7007e073480a803b032e06f470d80d3097a029201fcbc11766046c0f98bae807b000401c80f70006047c00e80c71d5608fc03f803b022e00f45d98bad03ea2f0201ec003025100ee00181cd010a405431f88ff0eda024c0948baa80730b947558191146208fc01d8ea50e31007600080c7026e002200cc00308fd002e0018137001500560008297040a050a007c0f7042a003c00a80e9019e09c452a801d0032019200ec1df21122f1200cc597032645648f8401581d203dc007812f000208d409580150266006400e80bf018e006c012d27b17d5007600180f502ae047437380fc8033153400bc167045d005609480d31c0a1d3435e8110801f09bc10a80cf001e40541e8856103560842007c21503bd001e8e681cc800300040a38007078a014a005c0410295001e000800300a9000600081cb00a604fc00380f100160f34840903d00323afc77790c7013e0284024810b0a6a00fc00780ed024608e404a400f80a604fc8638ebf039640f46e29081204203c410a8219001e087c54781772029002e0008053027e005c02c40078002002c003819501ed001e029813f039615c428f8723178e40841e68ebf1dde001c5ee8bdb01de0122005c0010016033c029813f03be00540d0930904e603346868bd3007a06ca00ac053027e40345e3400b80a604fc067800b201a2f4a000c001003a009481080531d7e3bbc863900d17420052012c0e7020e094a00ec00100a6015407383c10776047c024801d0252321475283f4803b03dc08f80ac802b032c0e6400f983a2f6c5b380731919000604880011da23f348518e110bfa05e2000c001001e034402a8053018a0f141298c1307ea03a4086810700720172007c09104960004070811f04c607b47db8023004e0a24157808f045608b403d4001a182003c00a8001064e007473b8e79009a0232000c05300aa430400780150132094c1df8001004a043c054810b0102077409080871a1d009602980552182003c00a809904a60efc024800112d203fc012805f13110266324864b1da60262012c0530b820f146a6401580024304007805301b207f40d38ee902fa012405481c1021e0322000d0c1001e014c00a80ab01b2092c0af81fd1dd205f47888023004a02a41c890a3011a07b465f86e50002048419b84bf209902ae00780f11d56056a04cc6492135005600a80990b4a02ac3da8bb48157014c0d3905102fa07044f74099813207f48288be281332ed464a80ab0ae5005600a85a7039a03a40cd80d3080604ba00ac1cd0132066c07a400f81ee047c00781291769003e06280f701c6153c08f8ffd1486073400a800f192a1e343ce80eb044e024a007c1cd001e04040b740e3823e292409240d180a60eec02a40a18122))) (q (q (ReplayFast.packedGroup 6 0x2472004c0010082002c4b0836912a6005400980e71312142c2c980090a9a00446b688ab03b206fa00ac63d0c7e01a40da891c8023164c0008041007e153430180071eaa068c21b818f03320042009c013019a05dc058820b12c1004e0058593000200fc2a6809712c203dc7fe8a6513b100360738000800f002c07e800701ea18ec09780010b26003406680e7023a02d47b6400d81fa164c000800701ea0034073811d1e661e5c7b6400d81fa164c0008041007e15340038571004600343ca804b0bae04b421b82330023278c0e6400d800215343bc874521421794234812e800f03f407a8007023a18ec097800101ce018a003c0fd04de02bc2c9800b01ea18ec074800d001209bc13980af000201040fb800701d2147c0008f3f0ae212ec00981cd097e06740084013825e053409a802b0259003609782e501a62634095400984e603d2003c27301f90006074800705ce000400480b10036436c00a40098016001c00481cd05ce003400b812f004a066c00940178016001c00481cd001a024400b80f50982100c30985a50b4e04748e1850d03ca15041bc90f50eaa1d4c374876f01fa139c2b085c503f1005e00580070012073400682e70336004c00b8009039a117400380910982100c30982e91bee16942d3876f12321d4c8fb8476802f002c48e863f03462612009c28700650036173896d01a62554174819b122200e41439292801300240488016801302440b3800d0266001c00080f10e46002493d907f000a011c01b80130162006c049802d0029004e93d90c71d56025c5d0836d11990036000800b1ffa02440b3800d004602440b3822f096e03d40998009009a05d48dc804e801b002c07a8273045e25b44c48231268641fc69040078016000400681cd000e3ff405880f3003e227a003c00b000200340098007039a007409780d3003f390c0868f64803b18ec0cd8f6511a23f843028954800f23744b080f50b2e181403c80068027002c000800d039a03c4172801301ea09cc0228437087a254c25c8089049200ba009c00d039a007421b80132416084c017401d8dbe37ec0694013887a00743318946801b0034000801b096e02440b380128037003c9ac4013800203c4005822f1d56431c93d804d1eee016c0ba815b034a010c6a8400d8002006c006895501e60244009889e80370004005801b1ff9003600680b100370244009c167012d0036309800101e616840ca812b00a221bc1398e45112a29248c187091c3214342d287450986161c110889b0122372c0b380568003006c00080510002007c31d80130036436c00682e70752076401087770b26047410d83528043260443780fc803f002c4c2801f09c6002c2b08013003626244b080f5033609cc35b802112a6084c08f803b17b1007e00980010036002c0e6898912c204cc01686b712a5004e005801b0002004c00f8157039a066c0118273004215844ad89850586259a010c01b00020b740058bc1191603dc10781dd03120274010920b00fa10f402489451bd6254a009c22f24f6004c021900d17d5004e16e85a30069000600580910002059c0e6801f033600943028027007a24444b687090e0e18fc1748deb0e8a35dc456886f08d6004c4b485df0bce040a013ce05252a1d32012c961121e0d1c4aa401f8122059c00d800b01ea004400f81070279007e0978167039a00c406984030b4a169c08e85a1041214347828181003e0672008c1cd025e004409540018122002c00d8053025e03d41178027026604f404b80f700020092013c1cd046600840618ded08a2074410e8129033a045200dc027045e077c029927b025e03f40d0801a804f002c0488167004e04bc06980af01ea165c1634027839a066c013896111ba25b45338e5e804f09cc0e6819b004e49944aa40278c7618146fa802711a1004600880d280a74034139822f26862f62028c2dd050e04cc006820d1e8207dc851912d25b10126093819d02c101160cd83211e5500362d0800c80370334667400180360002020c139000100fe06380008063020c00040238046039c8634023807e047c011819d0c7a00c425c88f7031e002c1d48041039a01147f684bf08be3ef471f8184808300fc011811f029e195c0af82872526291416b4023804600fc01880510082063c1d481cd1f1a23dc0248f8880a300fc08f8eab0f7e05fc0bd8162809338fc00e404180160102022c00b0089010631d8078806300fc08f8041050e00c40a78f4080630004011803f0062047a020c001004600fc08f808303020102022c12f0f0601140d189f8808b002c3c1805112b1010601f83a9031e0104024804480a30ea445640498c7622b40e6404580160ea40e68243123901060058953139e18ec3db8d7700d900fe0988167218d00f682780d280770bcc0db403982261e2409340278b2e45c2011c131027a04cc083811e803318ec031401580163ff404280f305d204aa005c0e90322002c00c8003039a066c0118015028a21e47558fab02b62e84860801d00ed006600a81451f5600540a2887900163aac00181cd004600540ad8ba12182326c00e8015022e008c13981048017000401180150006047c005829901d2045c0828129003209cc09540199cfe0192005c027029605540a1800b0b0200ec73b8583012209842bc801920da060c95b8039044a) (ReplayFast.packedGroup 3 0x1c13985930022005400c80e70c76180c3cc80130b4e12dc00788d8802b18ec2c9800704e6000401f854d0c06026c009c0070c76002406781df04e600040d182570355004600480cf03be001c1398001007e4c2465a40098b26001c13980090c7600042a686030f32164c0048603000e16942d3801102d6164c0038273001218ec0008041007e180c6c782e713ca243448c82470051004600485a50b26001c139863b00020104301818102d6363c00882e713ca2252004c013000200242a680070c0609cc2c98153030e178485040138012000400980e7000e262479987810ef21c443ca81090b4a391417389e50ef6)) (q (ReplayFast.packedGroup 2 0x348c08b89848017002400189810046256c0008041007e141c4f18135139e010c8b94003800e002c0e680030a3e00241d4898500420ccc17488d700a2245a005c0010752138c00480070a9a00fc020800b038e07fc4c2863b0b4e448c3ce88d703022532004c001001e002401f800b00e9003e000854d0012) (ReplayFast.packedGroup 0 0x240018001001a2602000cd2b000e00241398001007e002c0e68233000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26484 : (runProg 6 (evenMask 217) (s26484,get4 s26484 0) p26484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1046 u53 53),(R Z5732 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1972,(R Z7168 u44 44),Z1972,Z1972⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z289,(R (R (R Z4870 u76 76) u107 107) u114 114),Z289,Z289⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6334 u44 44),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7424 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z514 u27 27),Z5290,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1586 91),Z6899,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2503,(R Z7633 u28 28),Z2503,Z2503⟩,Z3610⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z7019,Z1788,Z1788⟩,(R u117 Z2758 117),Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1099,(R (R Z5806 u107 107) u114 114),Z1099,Z1099⟩,⟨(R u71 Z2007 71),(R Z7252 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4944 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1378 91),Z6515,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2336,(R Z7484 u44 44),Z2336,Z2336⟩,Z3384⟩,⟨⟨Z629,(R (R Z5341 u26 26) u90 90),Z629,Z629⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6928 u44 44),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2619,Z7716,Z2619,Z2619⟩,Z3647⟩,⟨⟨Z783,(R Z5566 u114 114),Z783,Z783⟩,⟨Z1846,Z7054,Z1846,Z1846⟩,(R u126 (R u117 Z2807 117) 126),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4742 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5856 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z7299,Z2052,Z2052⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5023 u107 107) u114 114),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1470 u30 30),(R Z6639 u44 44),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,(R Z7526 u28 28),Z2407,Z2407⟩,Z3443⟩,⟨⟨Z657,(R (R Z5361 u26 26) u90 90),Z657,Z657⟩,⟨Z1656,Z6957,Z1656,Z1656⟩,⟨Z2660,(R Z7760 u28 28),Z2660,Z2660⟩,Z3696⟩,⟨⟨(R u1 Z823 1),Z5637,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1862 68),Z7080,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u56 Z2884 56),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z6151,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z7356 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5238 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),Z6710,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2453 u107 107),Z7566,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3501⟩,⟨⟨Z702,(R (R (R Z5381 u26 26) u90 90) u106 106),Z702,Z702⟩,⟨Z1712,(R Z6982 u28 28),Z1712,Z1712⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7843 u44 44),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3750⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5674 u107 107) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1924,(R Z7135 u28 28),Z1924,Z1924⟩,(R u57 Z2942 57),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4311 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,Z5745,Z1054,Z1054⟩,⟨Z1976,Z7189,Z1976,Z1976⟩,Z3018⟩,⟨⟨Z293,(R (R Z4892 u76 76) u114 114),Z293,Z293⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6359,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2295,(R Z7440 u44 44),Z2295,Z2295⟩,Z3323⟩,⟨⟨(R u91 Z531 91),(R (R Z5327 u26 26) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1591 91),Z6911,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2507,(R Z7649 u28 28),Z2507,Z2507⟩,Z3615⟩,⟨⟨(R u71 Z748 71),(R (R Z5411 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7024,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R (R u117 Z2767 117) u125 125),Z3789⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4551,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1105,Z5818,Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z7265,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4950 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1386 91),(R Z6542 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2345 u125 125),(R Z7502 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3390⟩,⟨⟨Z637,(R (R Z5345 u26 26) u90 90),Z637,Z637⟩,⟨Z1637,Z6933,Z1637,Z1637⟩,⟨Z2634,(R Z7728 u44 44),Z2634,Z2634⟩,Z3661⟩,⟨⟨Z799,Z5591,Z799,Z799⟩,⟨Z1850,Z7063,Z1850,Z1850⟩,(R u56 Z2833 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4771 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z6031,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z7307,Z2067,Z2067⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5195 u26 26) u90 90),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1476,Z6661,Z1476,Z1476⟩,⟨Z2429,Z7539,Z2429,Z2429⟩,Z3449⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5365 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6965,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,(R (R Z7764 u28 28) u44 44),Z2664,Z2664⟩,Z3712⟩,⟨⟨(R u65 Z843 65),(R Z5654 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z7090,Z1871,Z1871⟩,(R u56 Z2891 56),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4826 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6162,Z1182,Z1182⟩,⟨(R (R Z2157 u44 44) u46 46),Z7377,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3246⟩,⟨⟨(R u65 Z428 65),Z5242,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,Z6887,Z1557,Z1557⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7588 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3512⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6995 u28 28),Z1729,Z1729⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7849 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3756⟩,⟨⟨(R u91 Z954 91),(R Z5681 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1936,Z7147,Z1936,Z1936⟩,(R u57 Z2948 57),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4399 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R Z5788 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),Z7204,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3029 57)⟩,⟨⟨Z297,Z4930,Z297,Z297⟩,⟨(R u91 Z1368 91),(R Z6386 u44 44),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2319 u46 46),(R Z7448 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3337⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u91 Z1597 91),Z6919,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2548 121),(R (R Z7693 u28 28) u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨Z762,Z5527,Z762,Z762⟩,⟨(R (R Z1817 u67 67) u107 107),Z7028,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2772,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4619 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z5827 u114 114),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z7276,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3117⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4986,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1391 91),(R Z6562 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2382 126),Z7515,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3422⟩,⟨⟨Z646,(R (R Z5351 u26 26) u90 90),Z646,Z646⟩,⟨Z1643,Z6940,Z1643,Z1643⟩,⟨Z2644,(R Z7745 u28 28),Z2644,Z2644⟩,Z3671⟩,⟨⟨(R Z806 u76 76),(R (R Z5608 u106 106) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u68 Z1854 68),Z7070,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2863 117),Z3864⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u7 Z1148 7),Z6114,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),(R Z7322 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1495 u125 125),Z6677,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2437,Z7547,Z2437,Z2437⟩,Z3456⟩,⟨⟨Z683,(R (R Z5371 u26 26) u90 90),Z683,Z683⟩,⟨(R u65 Z1694 65),Z6973,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z7774,Z2668,Z2668⟩,Z3718⟩,⟨⟨(R u65 Z851 65),Z5661,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z7107,Z1899,Z1899⟩,(R (R u56 Z2900 56) u64 64),Z3886⟩⟩,⟨⟨⟨Z267,(R Z4830 u76 76),Z267,Z267⟩,⟨(R u56 Z1197 56),Z6213,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2204,Z7398,Z2204,Z2204⟩,(R Z3258 u125 125)⟩,⟨⟨Z440,(R Z5249 u107 107),Z440,Z440⟩,⟨(R Z1574 u27 27),(R Z6891 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2482,(R Z7592 u28 28),Z2482,Z2482⟩,Z3528⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u106 106),Z7006,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z3762⟩,⟨⟨(R u20 Z974 20),Z5688,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1949 u46 46),Z7156,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2953 121),(R (R Z4265 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4435 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5796 u107 107) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z7244 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4940 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1373 91),Z6398,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2328,(R Z7457 u44 44),Z2328,Z2328⟩,Z3375⟩,⟨⟨Z621,(R (R Z5335 u26 26) u90 90),Z621,Z621⟩,⟨Z1614,Z6924,Z1614,Z1614⟩,⟨Z2581,Z7707,Z2581,Z2581⟩,Z3635⟩,⟨⟨Z774,(R (R Z5545 u106 106) u114 114),Z774,Z774⟩,⟨Z1824,Z7038,Z1824,Z1824⟩,(R u62 Z2789 62),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4671,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1126,(R Z5842 u114 114),Z1126,Z1126⟩,⟨(R u56 Z2038 56),Z7293,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3121⟩,⟨⟨(R u7 Z338 7),Z4995,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6615 u44 44),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z7520,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨Z651,(R (R Z5355 u26 26) u90 90),Z651,Z651⟩,⟨Z1651,Z6948,Z1651,Z1651⟩,⟨Z2649,(R Z7753 u28 28),Z2649,Z2649⟩,Z3689⟩,⟨⟨(R Z810 u76 76),(R Z5617 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1858,Z7074,Z1858,Z1858⟩,Z2869,Z3874⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z6134,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),Z7336,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5203 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),(R Z6695 u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),(R Z7557 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3471⟩,⟨⟨Z695,(R (R (R Z5375 u26 26) u90 90) u106 106),Z695,Z695⟩,⟨(R u65 Z1701 65),(R Z6978 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),Z7810,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3733⟩,⟨⟨Z864,(R Z5667 u106 106),Z864,Z864⟩,⟨(R u117 Z1905 117),Z7126,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2937 57),(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨Z271,(R (R Z4853 u76 76) u114 114),Z271,Z271⟩,⟨(R Z1229 u84 84),Z6286,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2212 u44 44),Z7409,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5266,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1581,Z6895,Z1581,Z1581⟩,⟨Z2488,(R Z7596 u28 28),Z2488,Z2488⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z7013,Z1765,Z1765⟩,(R u117 Z2749 117),Z3776⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5711 u106 106) u114 114),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1957,Z7164,Z1957,Z1957⟩,(R u121 Z2961 121),(R (R Z4283 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4295 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1049 u53 53),(R Z5738 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1973,Z7173,Z1973,Z1973⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z290,(R Z4884 u76 76),Z290,Z290⟩,⟨(R (R Z1234 u84 84) u120 120),Z6337,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7430 u44 44),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,(R u126 Z3303 126)⟩,⟨⟨Z515,(R Z5292 u114 114),Z515,Z515⟩,⟨Z1588,Z6900,Z1588,Z1588⟩,⟨Z2504,Z7641,Z2504,Z2504⟩,Z3611⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,Z7020,Z1790,Z1790⟩,(R u117 Z2761 117),Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4531 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R Z5810 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),(R Z7254 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3071⟩,⟨⟨(R u71 Z322 71),(R (R Z4945 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1379 91),(R Z6518 u44 44),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2339,Z7486,Z2339,Z2339⟩,Z3385⟩,⟨⟨Z631,(R (R (R Z5342 u26 26) u90 90) u106 106),Z631,Z631⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6929,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z7723 u44 44),Z2620,Z2620⟩,Z3649⟩,⟨⟨Z787,Z5587,Z787,Z787⟩,⟨Z1847,Z7055,Z1847,Z1847⟩,(R u126 Z2818 126),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4746 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5862 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,Z7300,Z2057,Z2057⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u71 Z362 71),Z5037,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1471 u30 30),Z6641,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,(R (R Z7527 u28 28) u44 44),Z2413,Z2413⟩,Z3445⟩,⟨⟨Z663,(R (R Z5362 u26 26) u90 90),Z663,Z663⟩,⟨Z1657,Z6959,Z1657,Z1657⟩,⟨Z2661,(R Z7761 u28 28),Z2661,Z2661⟩,Z3707⟩,⟨⟨(R u1 Z825 1),(R Z5638 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1863 68),Z7083,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u56 Z2885 56),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z6154 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z7357 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z422 65),Z5239,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),Z6884,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R Z7568 u28 28),Z2454,Z2454⟩,Z3503⟩,⟨⟨Z703,(R (R (R Z5382 u26 26) u90 90) u107 107),Z703,Z703⟩,⟨Z1723,Z6986,Z1723,Z1723⟩,⟨(R u20 Z2681 20),(R Z7844 u44 44),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3752⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5675 u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1925,(R Z7136 u28 28),Z1925,Z1925⟩,(R u57 Z2943 57),(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4379,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),Z5752,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z7193,Z1977,Z1977⟩,(R u57 Z3019 57)⟩,⟨⟨Z294,(R (R Z4921 u26 26) u90 90),Z294,Z294⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6366,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2310,Z7442,Z2310,Z2310⟩,Z3326⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5328 u26 26) u90 90),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u91 Z1592 91),Z6914,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2509 57),(R Z7683 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨(R u71 Z749 71),(R (R Z5417 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u67 67),Z7025,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R u117 Z2769 117) u125 125),Z3821⟩⟩,⟨⟨⟨Z35,(R (R Z4555 u106 106) u107 107),Z35,Z35⟩,⟨Z1114,Z5821,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z7267,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4951 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1388 91),(R Z6550 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2346 u125 125),Z7510,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3412⟩,⟨⟨Z638,(R (R (R Z5346 u26 26) u90 90) u114 114),Z638,Z638⟩,⟨Z1638,Z6934,Z1638,Z1638⟩,⟨Z2635,(R Z7729 u44 44),Z2635,Z2635⟩,Z3663⟩,⟨⟨Z800,(R Z5592 u114 114),Z800,Z800⟩,⟨(R u68 Z1851 68),(R Z7064 u44 44),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u56 Z2834 56),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4777 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z6046,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,Z7309,Z2069,Z2069⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5196 u26 26) u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1485,Z6666,Z1485,Z1485⟩,⟨Z2430,Z7541,Z2430,Z2430⟩,Z3451⟩,⟨⟨Z679,(R (R Z5366 u26 26) u90 90),Z679,Z679⟩,⟨(R u1 Z1672 1),Z6969,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R (R Z7765 u28 28) u44 44),Z2665,Z2665⟩,Z3713⟩,⟨⟨(R u65 Z845 65),Z5655,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z7093,Z1893,Z1893⟩,(R u56 Z2894 56),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4827 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,Z6163,Z1184,Z1184⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7384 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3254⟩,⟨⟨(R u65 Z430 65),Z5245,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1562,Z6888,Z1562,Z1562⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7589 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3517⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R Z6996 u28 28),Z1735,Z1735⟩,⟨Z2700,(R Z7851 u44 44),Z2700,Z2700⟩,Z3758⟩,⟨⟨(R u91 Z958 91),Z5682,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,Z7150,Z1937,Z1937⟩,(R u121 Z2949 121),(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4419,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R (R Z5790 u107 107) u114 114),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R Z7205 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z305 7),Z4935,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1369 91),Z6390,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2320 u46 46),(R Z7451 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3341⟩,⟨⟨Z599,(R (R Z5332 u26 26) u90 90),Z599,Z599⟩,⟨(R u91 Z1598 91),Z6920,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7694 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨Z770,Z5530,Z770,Z770⟩,⟨Z1818,Z7029,Z1818,Z1818⟩,(R u62 (R u56 Z2783 56) 62),Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1123,Z5831,Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R Z7283 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3118⟩,⟨⟨Z334,Z4990,Z334,Z334⟩,⟨(R u91 Z1392 91),(R Z6566 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2384 126),Z7517,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3424⟩,⟨⟨Z647,(R (R Z5352 u26 26) u90 90),Z647,Z647⟩,⟨Z1644,Z6941,Z1644,Z1644⟩,⟨Z2645,(R Z7747 u28 28),Z2645,Z2645⟩,Z3672⟩,⟨⟨(R Z807 u76 76),(R Z5609 u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1855,Z7071,Z1855,Z1855⟩,(R u117 Z2864 117),Z3866⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z6126,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z7326,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5200 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1496 u125 125),Z6682,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2441,(R Z7548 u44 44),Z2441,Z2441⟩,Z3458⟩,⟨⟨Z684,(R (R Z5372 u26 26) u90 90),Z684,Z684⟩,⟨(R u65 Z1695 65),Z6975,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,(R Z7792 u44 44),Z2669,Z2669⟩,Z3719⟩,⟨⟨(R u65 Z853 65),(R Z5664 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1900 117),(R Z7118 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R u56 Z2902 56) u64 64),(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4833 u76 76),Z268,Z268⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6218 u44 44),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2207,Z7400,Z2207,Z2207⟩,(R Z3259 u125 125)⟩,⟨⟨Z453,Z5251,Z453,Z453⟩,⟨(R Z1578 u27 27),Z6892,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2485,(R (R Z7593 u28 28) u44 44),Z2485,Z2485⟩,Z3530⟩,⟨⟨(R u7 Z719 7),(R (R Z5392 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1762 u106 106) u114 114),Z7009,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R (R Z2717 u84 84) u120 120),Z3763⟩,⟨⟨(R u20 Z977 20),(R Z5693 u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1951,Z7158,Z1951,Z1951⟩,(R u121 Z2955 121),(R (R Z4271 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5797 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z7246,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4941 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1375 91),(R Z6410 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2330,(R Z7479 u44 44),Z2330,Z2330⟩,Z3376⟩,⟨⟨Z625,(R (R Z5338 u26 26) u90 90),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6925,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z7710,Z2582,Z2582⟩,Z3642⟩,⟨⟨Z777,(R Z5550 u106 106),Z777,Z777⟩,⟨Z1830,Z7046,Z1830,Z1830⟩,(R u62 Z2790 62),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4734 u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1127,Z5846,Z1127,Z1127⟩,⟨(R u56 Z2042 56),Z7294,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z342 7),(R Z4996 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1447,Z6622,Z1447,Z1447⟩,⟨Z2401,Z7521,Z2401,Z2401⟩,Z3434⟩,⟨⟨Z652,(R (R Z5356 u26 26) u90 90),Z652,Z652⟩,⟨Z1653,(R Z6949 u28 28),Z1653,Z1653⟩,⟨Z2652,(R Z7754 u28 28),Z2652,Z2652⟩,Z3690⟩,⟨⟨Z811,(R Z5626 u114 114),Z811,Z811⟩,⟨(R u68 Z1859 68),Z7075,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2876 u120 120),Z3875⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z6146,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z7337,Z2083,Z2083⟩,Z3211⟩,⟨⟨(R u1 Z398 1),(R (R Z5206 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),(R Z6698 u44 44),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2450 u107 107),Z7559,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3472⟩,⟨⟨Z699,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z699,Z699⟩,⟨(R u65 Z1703 65),Z6979,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7813 u44 44),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3735⟩,⟨⟨(R u20 Z877 20),(R Z5670 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u117 Z1911 117),(R Z7129 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2938 57),Z4067⟩⟩,⟨⟨⟨Z286,(R Z4854 u76 76),Z286,Z286⟩,⟨(R (R Z1230 u84 84) u120 120),Z6307,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2285,Z7412,Z2285,Z2285⟩,(R u126 Z3291 126)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5269 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1582,Z6896,Z1582,Z1582⟩,⟨Z2498,Z7610,Z2498,Z2498⟩,Z3591⟩,⟨⟨(R u71 Z733 71),(R (R Z5398 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z7014,Z1773,Z1773⟩,(R u117 Z2752 117),Z3778⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5715 u106 106),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1959,Z7165,Z1959,Z1959⟩,(R u121 Z2962 121),(R (R Z4284 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4307 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1051,(R Z5741 u114 114),Z1051,Z1051⟩,⟨Z1974,Z7175,Z1974,Z1974⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z291,(R Z4888 u76 76),Z291,Z291⟩,⟨Z1235,Z6342,Z1235,Z1235⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7434 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z517 u27 27),Z5296,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1589,Z6905,Z1589,Z1589⟩,⟨Z2505,(R Z7646 u28 28),Z2505,Z2505⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z7021,Z1791,Z1791⟩,(R u117 Z2764 117),Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4532 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),(R Z5816 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2012 71),(R Z7255 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1384 91),Z6526,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2342 u125 125),(R Z7491 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3386⟩,⟨⟨Z632,(R (R (R Z5343 u26 26) u90 90) u107 107),Z632,Z632⟩,⟨Z1634,Z6931,Z1634,Z1634⟩,⟨Z2623,Z7724,Z2623,Z2623⟩,Z3651⟩,⟨⟨Z788,(R Z5588 u106 106),Z788,Z788⟩,⟨(R u68 Z1848 68),Z7060,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2825,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4750 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z6029,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z7302,Z2058,Z2058⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z363 71),Z5041,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1472 u30 30),Z6646,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2423,(R Z7529 u28 28),Z2423,Z2423⟩,Z3446⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5363 u26 26) u90 90) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1658,(R Z6961 u28 28),Z1658,Z1658⟩,⟨Z2662,(R Z7762 u28 28),Z2662,Z2662⟩,Z3708⟩,⟨⟨(R u1 Z827 1),(R Z5642 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u68 Z1864 68),Z7084,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u56 Z2888 56),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6155 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z7360 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z424 65),Z5240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),Z6885,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,(R Z7578 u28 28),Z2463,Z2463⟩,Z3505⟩,⟨⟨Z704,(R (R (R Z5383 u26 26) u90 90) u107 107),Z704,Z704⟩,⟨Z1724,Z6990,Z1724,Z1724⟩,⟨(R u56 Z2683 56),(R Z7845 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3753⟩,⟨⟨Z917,(R Z5678 u107 107),Z917,Z917⟩,⟨Z1928,(R Z7141 u44 44),Z1928,Z1928⟩,(R u57 Z2945 57),(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4387 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R Z5763 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),Z7200,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z295,Z4924,Z295,Z295⟩,⟨(R u121 Z1279 121),Z6370,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),(R Z7445 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3328⟩,⟨⟨Z547,(R (R Z5329 u26 26) u90 90),Z547,Z547⟩,⟨Z1594,Z6916,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7689 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3617⟩,⟨⟨(R u71 Z751 71),Z5521,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7026,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R u117 Z2770 117) u125 125),Z3822⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4591 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R Z5823 u114 114),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z7270,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3115⟩,⟨⟨(R u71 Z331 71),Z4979,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1389 91),(R (R Z6554 u28 28) u44 44),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2347 u125 125),(R Z7512 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3413⟩,⟨⟨Z641,(R (R Z5347 u26 26) u90 90),Z641,Z641⟩,⟨Z1640,Z6938,Z1640,Z1640⟩,⟨Z2640,Z7730,Z2640,Z2640⟩,Z3665⟩,⟨⟨Z804,(R Z5602 u114 114),Z804,Z804⟩,⟨Z1852,Z7068,Z1852,Z1852⟩,(R Z2851 u53 53),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4778 u76 76) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z6059,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z7314,Z2071,Z2071⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5197 u26 26) u90 90),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1487,(R Z6674 u44 44),Z1487,Z1487⟩,⟨Z2431,(R Z7542 u44 44),Z2431,Z2431⟩,Z3454⟩,⟨⟨Z680,(R (R (R Z5367 u26 26) u90 90) u114 114),Z680,Z680⟩,⟨(R u65 Z1689 65),Z6970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z7766 u28 28),Z2666,Z2666⟩,Z3715⟩,⟨⟨(R u65 Z847 65),(R Z5657 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u53 53),(R Z7097 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u56 Z2897 56),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4828 u76 76) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),Z6166,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2161 u46 46),Z7386,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3255⟩,⟨⟨(R u65 Z431 65),Z5246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,Z6889,Z1563,Z1563⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7590 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3519⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z7002,Z1751,Z1751⟩,⟨(R (R Z2713 u114 114) u120 120),Z7852,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3759⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5685,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1945 u46 46),Z7153,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2951 121),(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4425,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5791 u107 107),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z7213,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4938 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1370 91),Z6394,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2322,(R Z7452 u28 28),Z2322,Z2322⟩,Z3372⟩,⟨⟨Z609,(R (R Z5333 u26 26) u90 90),Z609,Z609⟩,⟨Z1603,(R Z6922 u28 28),Z1603,Z1603⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7695 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩,⟨⟨Z771,(R Z5536 u114 114),Z771,Z771⟩,⟨Z1819,(R Z7032 u44 44),Z1819,Z1819⟩,(R u62 (R u56 Z2786 56) 62),Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4651 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,Z5837,Z1124,Z1124⟩,⟨Z2024,Z7285,Z2024,Z2024⟩,Z3119⟩,⟨⟨(R u7 Z336 7),(R Z4992 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1393 91),(R Z6587 u44 44),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2388 126),(R Z7518 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3425⟩,⟨⟨Z649,(R (R (R Z5353 u26 26) u90 90) u106 106),Z649,Z649⟩,⟨Z1649,(R Z6942 u44 44),Z1649,Z1649⟩,⟨Z2646,(R (R Z7750 u28 28) u44 44),Z2646,Z2646⟩,Z3675⟩,⟨⟨Z808,(R Z5612 u106 106),Z808,Z808⟩,⟨Z1856,(R Z7072 u28 28),Z1856,Z1856⟩,(R u117 Z2865 117),Z3868⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R (R Z4787 u26 26) u76 76) u90 90),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1158 71),Z6127,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z7332,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3208 126)⟩,⟨⟨Z387,(R (R Z5201 u26 26) u90 90),Z387,Z387⟩,⟨(R Z1497 u125 125),(R Z6690 u44 44),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2443,Z7550,Z2443,Z2443⟩,Z3469⟩,⟨⟨Z686,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),Z686,Z686⟩,⟨(R u65 Z1698 65),Z6976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2670 20),(R Z7799 u44 44),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3721⟩,⟨⟨(R u65 Z854 65),(R Z5665 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z7123,Z1902,Z1902⟩,(R (R u56 Z2903 56) u64 64),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z269,(R Z4837 u76 76),Z269,Z269⟩,⟨Z1210,Z6226,Z1210,Z1210⟩,⟨Z2209,(R Z7401 u28 28),Z2209,Z2209⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z461 u26 26),(R Z5252 u114 114),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1579 u27 27),Z6893,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2486,(R Z7594 u28 28),Z2486,Z2486⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R (R Z5395 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1763 u106 106) u114 114),Z7010,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z3764⟩,⟨⟨(R u20 Z983 20),(R Z5696 u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1952,(R Z7159 u44 44),Z1952,Z1952⟩,(R u121 Z2956 121),(R (R (R Z4275 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5800 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z7249 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1376 91),Z6442,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2332,Z7480,Z2332,Z2332⟩,Z3380⟩,⟨⟨Z626,(R (R Z5339 u26 26) u90 90),Z626,Z626⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6926,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2586,Z7713,Z2586,Z2586⟩,Z3644⟩,⟨⟨Z780,(R (R Z5553 u107 107) u114 114),Z780,Z780⟩,⟨(R (R Z1844 u4 4) u44 44),Z7048,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u62 Z2792 62),Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1128,Z5852,Z1128,Z1128⟩,⟨(R u56 Z2044 56),Z7295,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z343 7),Z4997,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1461,Z6633,Z1461,Z1461⟩,⟨Z2402,(R Z7523 u28 28),Z2402,Z2402⟩,Z3439⟩,⟨⟨Z653,(R (R (R Z5357 u26 26) u90 90) u114 114),Z653,Z653⟩,⟨Z1654,Z6953,Z1654,Z1654⟩,⟨Z2657,(R Z7756 u28 28),Z2657,Z2657⟩,Z3691⟩,⟨⟨(R u1 Z814 1),Z5627,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),Z7077,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u56 Z2879 56),Z3876⟩⟩,⟨⟨⟨Z194,(R (R (R Z4791 u26 26) u76 76) u90 90),Z194,Z194⟩,⟨(R u71 Z1167 71),Z6149,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z7342,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3231⟩,⟨⟨(R u65 Z415 65),(R (R Z5207 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),(R Z6699 u44 44),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2451,(R Z7562 u44 44),Z2451,Z2451⟩,Z3475⟩,⟨⟨Z700,(R (R (R Z5377 u26 26) u90 90) u106 106),Z700,Z700⟩,⟨(R u65 Z1704 65),Z6980,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2677 56),(R Z7823 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3737⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5672 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z7130 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2939 57),Z4071⟩⟩,⟨⟨⟨Z287,(R (R Z4861 u76 76) u106 106),Z287,Z287⟩,⟨(R (R Z1231 u84 84) u120 120),Z6329,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7413 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5275 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1583,(R Z6897 u44 44),Z1583,Z1583⟩,⟨Z2501,Z7625,Z2501,Z2501⟩,Z3595⟩,⟨⟨(R u71 Z736 71),(R (R Z5401 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,Z7016,Z1779,Z1779⟩,(R u117 Z2755 117),Z3780⟩,⟨⟨Z1023,(R Z5718 u107 107),Z1023,Z1023⟩,⟨Z1960,Z7166,Z1960,Z1960⟩,(R u121 Z2963 121),(R (R Z4288 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4308 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),(R Z5742 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,Z7179,Z1975,Z1975⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z292,(R (R Z4889 u76 76) u114 114),Z292,Z292⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6343,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7439,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z519 u27 27),(R Z5301 u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1590 91),Z6908,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2506,(R Z7647 u28 28),Z2506,Z2506⟩,Z3614⟩,⟨⟨(R u71 Z746 71),(R (R Z5410 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R Z7023 u44 44),Z1797,Z1797⟩,(R (R u117 Z2766 117) u125 125),Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4547,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R Z5817 u114 114),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z7263,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z4947 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1385 91),(R Z6538 u28 28),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2344 u125 125),Z7496,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3388⟩,⟨⟨Z635,(R (R Z5344 u26 26) u90 90),Z635,Z635⟩,⟨Z1635,Z6932,Z1635,Z1635⟩,⟨Z2632,Z7725,Z2632,Z2632⟩,Z3653⟩,⟨⟨Z798,(R Z5589 u107 107),Z798,Z798⟩,⟨Z1849,Z7061,Z1849,Z1849⟩,(R u56 Z2830 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z6030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z7303 u44 44),Z2061,Z2061⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z5194 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1475,Z6653,Z1475,Z1475⟩,⟨Z2425,(R Z7530 u28 28),Z2425,Z2425⟩,Z3447⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5364 u26 26) u90 90) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R (R Z7763 u28 28) u44 44),Z2663,Z2663⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R Z5653 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1865,(R Z7085 u28 28),Z1865,Z1865⟩,(R u56 Z2890 56),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z6158,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7375,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3245⟩,⟨⟨(R u65 Z427 65),(R Z5241 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z6886,Z1553,Z1553⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7583,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3508⟩,⟨⟨Z705,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z705,Z705⟩,⟨Z1726,(R Z6993 u28 28),Z1726,Z1726⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7846,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3754⟩,⟨⟨(R Z943 u27 27),Z5680,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1931,Z7146,Z1931,Z1931⟩,(R u57 Z2947 57),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4391,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),(R (R Z5774 u106 106) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1984 7),Z7202,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z296,Z4926,Z296,Z296⟩,⟨(R u121 Z1280 121),Z6382,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),(R Z7446 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3335⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5330 u26 26) u90 90) u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1595,Z6918,Z1595,Z1595⟩,⟨(R u121 Z2547 121),(R Z7692 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3618⟩,⟨⟨Z758,(R Z5523 u107 107),Z758,Z758⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7027 u44 44),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R (R u117 Z2771 117) u125 125),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4595 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R Z5826 u114 114),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z7273,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3116⟩,⟨⟨(R u71 Z332 71),(R Z4982 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1390 91),(R Z6558 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u126 Z2377 126),Z7514,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3415⟩,⟨⟨Z644,(R (R Z5350 u26 26) u90 90),Z644,Z644⟩,⟨Z1641,Z6939,Z1641,Z1641⟩,⟨Z2643,(R Z7743 u28 28),Z2643,Z2643⟩,Z3670⟩,⟨⟨(R Z805 u76 76),Z5607,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u68 Z1853 68),Z7069,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2862 117),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z6089,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z7320,Z2074,Z2074⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5198 u26 26) u90 90) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,(R Z6675 u44 44),Z1490,Z1490⟩,⟨Z2435,Z7544,Z2435,Z2435⟩,Z3455⟩,⟨⟨Z682,(R (R Z5368 u26 26) u90 90),Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z6972 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2667 56),(R Z7767 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3716⟩,⟨⟨(R u65 Z849 65),Z5658,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),Z7102,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u56 Z2899 56) u64 64),Z3885⟩⟩,⟨⟨⟨Z247,(R (R Z4829 u76 76) u107 107),Z247,Z247⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6194 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7393 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3257⟩,⟨⟨Z436,Z5247,Z436,Z436⟩,⟨Z1569,Z6890,Z1569,Z1569⟩,⟨Z2481,(R Z7591 u28 28),Z2481,Z2481⟩,Z3522⟩,⟨⟨(R u7 Z714 7),(R (R Z5390 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1759 u106 106) u114 114),Z7003,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3760⟩,⟨⟨(R u20 Z971 20),(R Z5687 u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1948 u46 46),(R Z7154 u44 44),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2952 121),(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5794 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z7217 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z4939 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u91 Z1372 91),Z6395,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2325,Z7456,Z2325,Z2325⟩,Z3373⟩,⟨⟨Z620,(R (R (R Z5334 u26 26) u90 90) u114 114),Z620,Z620⟩,⟨Z1606,Z6923,Z1606,Z1606⟩,⟨Z2576,Z7705,Z2576,Z2576⟩,Z3633⟩,⟨⟨Z773,Z5541,Z773,Z773⟩,⟨Z1821,Z7036,Z1821,Z1821⟩,(R u62 (R u56 Z2787 56) 62),Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4665,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1125,(R Z5841 u114 114),Z1125,Z1125⟩,⟨Z2030,(R Z7288 u44 44),Z2030,Z2030⟩,Z3120⟩,⟨⟨(R u7 Z337 7),(R Z4993 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1427 91),Z6594,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2390 126),Z7519,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3427⟩,⟨⟨Z650,(R (R (R Z5354 u26 26) u90 90) u107 107),Z650,Z650⟩,⟨Z1650,Z6947,Z1650,Z1650⟩,⟨Z2647,(R Z7751 u28 28),Z2647,Z2647⟩,Z3677⟩,⟨⟨(R Z809 u76 76),(R Z5616 u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u68 Z1857 68),Z7073,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2866 117),Z3873⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R (R Z4788 u26 26) u76 76) u90 90),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1161 71),(R Z6131 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),Z7334,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),(R Z6694 u44 44),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2448 u107 107),Z7555,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3470⟩,⟨⟨Z687,(R (R (R Z5374 u26 26) u90 90) u106 106),Z687,Z687⟩,⟨(R u65 Z1700 65),Z6977,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),(R Z7808 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R (R Z5666 u106 106) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),(R Z7124 u44 44),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨Z270,(R (R Z4840 u76 76) u107 107),Z270,Z270⟩,⟨Z1222,Z6273,Z1222,Z1222⟩,⟨(R Z2210 u44 44),Z7408,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5262 u114 114),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1580 91),Z6894,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2487,(R Z7595 u28 28),Z2487,Z2487⟩,Z3534⟩,⟨⟨(R u7 Z722 7),(R (R Z5396 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1764 u106 106) u114 114),Z7011,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R u117 Z2746 117),Z3775⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5700,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1954,(R Z7163 u44 44),Z1954,Z1954⟩,(R u121 Z2957 121),(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4523,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R (R Z5805 u107 107) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),(R Z7250 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1377 91),(R Z6494 u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2334,Z7481,Z2334,Z2334⟩,Z3382⟩,⟨⟨Z628,(R (R Z5340 u26 26) u90 90),Z628,Z628⟩,⟨(R (R Z1630 u30 30) u64 64),Z6927,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,(R Z7714 u44 44),Z2613,Z2613⟩,Z3645⟩,⟨⟨Z782,(R Z5560 u114 114),Z782,Z782⟩,⟨Z1845,Z7053,Z1845,Z1845⟩,(R u126 (R u117 Z2806 117) 126),Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4741 u76 76) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5855 u114 114),Z1129,Z1129⟩,⟨(R u56 Z2047 56),Z7298,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z5006 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1469 u30 30),(R Z6638 u44 44),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,(R Z7524 u28 28),Z2404,Z2404⟩,Z3441⟩,⟨⟨Z654,(R (R Z5358 u26 26) u90 90),Z654,Z654⟩,⟨Z1655,(R Z6955 u44 44),Z1655,Z1655⟩,⟨Z2658,(R (R Z7759 u28 28) u44 44),Z2658,Z2658⟩,Z3692⟩,⟨⟨(R u1 Z817 1),Z5633,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,(R Z7078 u44 44),Z1861,Z1861⟩,(R u56 Z2881 56),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z6150,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z7347,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z418 65),Z5233,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),Z6702,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2452 u107 107),Z7564,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3500⟩,⟨⟨Z701,(R (R (R Z5380 u26 26) u90 90) u106 106),Z701,Z701⟩,⟨Z1706,Z6981,Z1706,Z1706⟩,⟨(R u56 Z2678 56),(R Z7828 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3739⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5673 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1919,(R Z7132 u28 28),Z1919,Z1919⟩,(R u57 Z2940 57),Z4079⟩⟩,⟨⟨⟨Z288,(R (R (R Z4862 u76 76) u106 106) u114 114),Z288,Z288⟩,⟨(R Z1232 u120 120),Z6331,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7421,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,(R u126 Z3294 126)⟩,⟨⟨Z493,(R Z5286 u114 114),Z493,Z493⟩,⟨(R u91 Z1585 91),Z6898,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2502,Z7630,Z2502,Z2502⟩,Z3596⟩,⟨⟨(R u71 Z739 71),(R (R Z5402 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z7017,Z1787,Z1787⟩,(R u117 Z2757 117),Z3782⟩,⟨⟨Z1044,Z5725,Z1044,Z1044⟩,⟨Z1971,(R Z7167 u44 44),Z1971,Z1971⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4291 u26 26) u90 90) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26484 ok26484)
