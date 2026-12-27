import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 8191291199919214952470) (lf 57349)) (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 94566456393772) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 123153758814294) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1122437) (lf 85770967351324) (lf 936845490657034278) (lf 1122437)) (node (lf 125355869642914) (lf 8043600157037493141532) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 136347495612468) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 134705745051690) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879587985) (lf 1008900883591462956) (lf 999913478834339920) (lf 11879587985)) (node (lf 4228243495) (lf 1026915279751708712) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 9150620988537844842550) (lf 14027432081) (lf 14027432081)) (node (lf 17249018081) (lf 1044953869933281288) (lf 17249018081) (lf 17249018081))) (node (node (lf 972865490509791368) (lf 981886982408585274) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105016045559963) (lf 8456421416) (lf 105016045559963) (lf 105016045559963)) (node (lf 630813) (lf 8486484164185122619456) (lf 630813) (lf 630813)) (node (lf 3326247) (lf 8191029990041315360788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335429) (lf 3260783) (lf 127555698114586) (lf 1335429)) (node (lf 123705863954589) (lf 125353386295396) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 1026915281496997932) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 8486529217773582450784) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098442) (lf 85770362912779) (lf 8191246172719034187814) (lf 81000834017453136398098442)) (node (lf 126455045701766) (lf 864776896133988380) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921869) (lf 136347898544180) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 1103500668712976446) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 105562176487476) (lf 8191291226307494019142) (lf 14161207443)) (node (lf 12282388627) (lf 837769590141796392) (lf 12282388627) (lf 12282388627)) (node (lf 5973385237) (lf 9150503897146556252218) (lf 5973385237) (lf 5973385237)) (node (lf 3482023) (lf 8191020978444014092300) (lf 3482023) (lf 3482023))) (node (node (lf 120409073885339) (lf 105558888153099) (lf 120409073885339) (lf 120409073885339)) (node (lf 864795044787617948) (lf 864785690750517292) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008928926708908190) (lf 1035940071327039564) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 882802293920530452) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 1071957877122252832) (lf 2483101701)) (node (lf 2885984291) (lf 981870486713860124) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511622) (lf 102260353220660) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870067985174806694) (lf 1103500665357533196) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 9060384808) (lf 130854233178222) (lf 385041)) (node (lf 12550758563) (lf 1026906483659014172) (lf 12550758563) (lf 12550758563)) (node (lf 1062962225558880396) (lf 8486367065097252634678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 828739306377019400) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 126450682724363) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 1008908577555300392) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 8412724206189379584058) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 6272613637970259607564) (lf 3211535) (lf 3211535))) (node (node (lf 2214830101) (lf 1035940073541779532) (lf 2214830101) (lf 2214830101)) (node (lf 106115691405471) (lf 8486322023603420708908) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 9150611993433217990732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 8191327227616722354196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 85771235426332) (lf 999895885306118180) (lf 7231862348606289805445)) (node (lf 55528088969251) (lf 819740897712701468) (lf 55528088969251) (lf 55528088969251)) (node (lf 14564335813) (lf 981896874993221684) (lf 14564335813) (lf 14564335813)) (node (lf 130857051963562) (lf 134702523695130) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695903) (lf 94561490010119) (lf 130857454403694) (lf 1695903)) (node (lf 103915460059277) (lf 1008892086894460956) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 100064014532662) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360888) (lf 972874285662797832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458903) (lf 1008906381418037302) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 1008918473160097832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 9150503900445091135552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 882806691430170636) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413179532) (lf 136348502523988) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197744825) (lf 8412580083304722071596) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024035) (lf 1035951066443415636) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 999895884366594070) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3277151) (lf 8781623039076013375510) (lf 548869)) (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 1116987273641639980) (lf 6644359235) (lf 6644359235)) (node (lf 9003074085041039229124) (lf 126452293746774) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 221195) (lf 85767678558219) (lf 855785095410728998) (lf 221195)) (node (lf 1368103) (lf 9150404801462079504412) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1035947767908483124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3014736) (lf 134703463399494) (lf 3014736) (lf 3014736))) (node (node (lf 1204243) (lf 1035922481355735084) (lf 127557845844056) (lf 1204243)) (node (lf 105564995944592) (lf 100059182432296) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 864793388674187322) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 5903624713299868942348) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320413320) (lf 1026922978682372154) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911211163) (lf 1117012562409111592) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 9150593972437638709312) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522857) (lf 7010456383720266088468) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3408241) (lf 828753601639006240) (lf 1335431)) (node (lf 12953329821) (lf 126452897923174) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565911115702276) (lf 918834384642424884) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805324288167) (lf 1035951068054077536) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 3489988615) (lf 127555161374762) (lf 112711552868493)) (node (lf 162730472685604) (lf 8486367050803601473564) (lf 162730472685604) (lf 162730472685604)) (node (lf 5436448781) (lf 837769592020877366) (lf 5436448781) (lf 5436448781)) (node (lf 1108019663920054450) (lf 1103500669249847366) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220629) (lf 112155286732811) (lf 8781623065464292442182) (lf 1220629)) (node (lf 29140480991253) (lf 100061329932328) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 1008908577555513402) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211529) (lf 5903633720499123699724) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 1035933476472012864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356211743) (lf 981879282806980652) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338137) (lf 1035940071327055948) (lf 6510338137) (lf 6510338137)) (node (lf 3359031) (lf 127555161194516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 1044953871543894048) (lf 2483200005)) (node (lf 11208532131) (lf 1116978477548240924) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1035930175722176564) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 134702523645972) (lf 16712016101) (lf 16712016101))) (node (node (lf 385055) (lf 119856096297000) (lf 127556100948030) (lf 385055)) (node (lf 1351104630041640972) (lf 981870486714236956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 8043699250522946633782) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 8456142855) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 102263037575208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956297302) (lf 8486529196882861523002) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3326223) (lf 1044923083875680268) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 1117004867103031372) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935583414) (lf 7527109346167288709164) (lf 105565935583414) (lf 105565935583414)) (node (lf 141302345441441) (lf 1117004866230616140) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 6272631657866327261206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 85770967089180) (lf 936849888569327652) (lf 319495)) (node (lf 55528357437477) (lf 85767544537116) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564237449) (lf 1117004865827602484) (lf 14564237449) (lf 14564237449)) (node (lf 15906676941) (lf 1103500666699710496) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 819749699509993516) (lf 972881985465417790) (lf 2214731789)) (node (lf 130304007577741) (lf 9150620974244193681436) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1116992771199778870) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 891813890416492552) (lf 2105589) (lf 2105589))) (node (node (lf 14564139159) (lf 1035927976698888203) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 112158642372648) (lf 12953526455) (lf 12953526455)) (node (lf 122060489179290) (lf 1008911876090396736) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178785) (lf 972878683977744396) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 8456405003) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 918828887621337132) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 1117018059967332436) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 891813891356016662) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 6272613645666841002010) (lf 548875)) (node (lf 53328528777233) (lf 1035951068658057312) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 9150566939844758159404) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 9150593986731289870426) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 936849888703545382) (lf 1269899)) (node (lf 56628540153895) (lf 837755298235498524) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 1035951066443415604) (lf 13758980291) (lf 13758980291)) (node (lf 679987) (lf 134705074012254) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 130857454469230) (lf 1812127763)) (node (lf 1466419) (lf 5637570600) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 8412580091001303466042) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 792714907673067532) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 1116994971229945914) (lf 50031738740763) (lf 50031738740763)) (node (lf 846779546229620890) (lf 1117015860944044072) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105785658228184424664121374) (lf 1026926276613275712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 7010483405318030360596) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3539313) (lf 972874287273410592) (lf 1597579)) (node (lf 123708011454621) (lf 774704900767809564) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369609413) (lf 1008906378532012084) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941383) (lf 1117019159881777254) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 100064618266664) (lf 104465954111550) (lf 112711552966797)) (node (lf 32438747504683) (lf 8265060165114212745244) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 8486340043499488362550) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 1103503968455868496) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981046450943836164) (lf 9060401204) (lf 1044953874362466378) (lf 10182981046450943836164)) (node (lf 169328347742228) (lf 1035927976698888232) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106488855) (lf 102263037788218) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 105562176995392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 1116987273641361452) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 8486484170782192386124) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 999900282278887444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 828755800930730020) (lf 10000343173)) (node (lf 11476983971) (lf 6862963500321660567580) (lf 11476983971) (lf 11476983971)) (node (lf 15637995717) (lf 105558753935412) (lf 15637995717) (lf 15637995717)) (node (lf 15906463915) (lf 134705744871444) (lf 15906463915) (lf 15906463915))) (node (node (lf 1187979) (lf 125353654517800) (lf 972886382975057990) (lf 1187979)) (node (lf 1351104630041640972) (lf 1116978477548617756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 9150503894947532996662) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 828753600028393480) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12282224791) (lf 837769595577647158) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 981890277923356712) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 1035930177333149754) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 828753600296828940) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186381) (lf 119852807913483) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 8412553061706957799468) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 136347495612500) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227973) (lf 828753600967917590) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 819740897712504843) (lf 1044943976207532068) (lf 1368199)) (node (lf 29140078338053) (lf 1026906483658752028) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638077577) (lf 123151745450036) (lf 15638077577) (lf 15638077577)) (node (lf 8523735143) (lf 1103490771363348516) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 918828887084204043) (lf 936856486981271620) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 819749693805658152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 8486484158687564480566) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 127555697967112) (lf 2007229) (lf 2007229))) (node (node (lf 12416360585) (lf 864793387331960843) (lf 12416360585) (lf 12416360585)) (node (lf 136352328261814) (lf 125351037141032) (lf 136352328261814) (lf 136352328261814)) (node (lf 745557) (lf 105561572671552) (lf 745557) (lf 745557)) (node (lf 3326241) (lf 7453340366678639755276) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 123154631229526) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 9150503889449974857772) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859779) (lf 136347898544212) (lf 1859779) (lf 1859779)) (node (lf 3260753) (lf 127555698081814) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 792723704705744922) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 1035953267681312868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 1026940570264436826) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 1071957877524906022) (lf 42334217805837)) (node (lf 88859811120682653817520134) (lf 8412553052910864777244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 1117018059967332404) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 134703463465030) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 100059182432267) (lf 8191327250706466537534) (lf 12013707411)) (node (lf 3557187603) (lf 125351036878888) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 8043699252721969889338) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7305577262904345001996) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 918839882200645643) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 125352782102568) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195679) (lf 112155958083660) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 792724803814735892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 891813892027105312) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 864776894657396764) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878448541828) (lf 100064014286900) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 134705744773128) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980976582794) (lf 105557411561483) (lf 114361558761552) (lf 7527046286980976582794)) (node (lf 10994520702000933650442) (lf 918820094346887196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323533) (lf 864791189785149494) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800679) (lf 134706148212846) (lf 8523800679) (lf 8523800679))) (node (node (lf 85771907383428) (lf 125351036878855) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512784544503578662) (lf 918836583665713192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038389123694614) (lf 8265123232001670463546) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260685) (lf 7305604284502109274124) (lf 3260685) (lf 3260685))) (node (node (lf 2214830107) (lf 981896874993221643) (lf 2214830107) (lf 2214830107)) (node (lf 69823216672799) (lf 7527091331768779194412) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287299617) (lf 8486511192379956658252) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 8191246162823429537812) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 123154362793995) (lf 882802294994272292) (lf 13221601413)) (node (lf 15235113123) (lf 8043555121041219354652) (lf 15235113123) (lf 15235113123)) (node (lf 14027382921) (lf 1035933474257109044) (lf 14027382921) (lf 14027382921)) (node (lf 130857723248842) (lf 1103490770423824406) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302667) (lf 136348502523944) (lf 127556906254410) (lf 1302667)) (node (lf 97318390292621) (lf 981870489130188828) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1008906378532257846) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185305) (lf 882802293115224072) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659209) (lf 100061195714571) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 1116998268757737512) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107521051) (lf 8043699256020504772672) (lf 6107521051) (lf 6107521051)) (node (lf 3277079) (lf 8781415867995595816972) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 125353386082388) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691421881) (lf 7527136367765052981292) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 1035947767908483156) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 855780696290476054) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 837755301926486044) (lf 101166882275366) (lf 1188959098322862084)) (node (lf 88255274378863047984037892) (lf 6863008536317934354460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476048404616) (lf 8456405044) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8523735087) (lf 134702523793446) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 94567328825388) (lf 999907981276201030) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 94563637493800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448525) (lf 9150593966940080570422) (lf 14027448525) (lf 14027448525)) (node (lf 1720444884563640414) (lf 8191210127429340741640) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14563942537) (lf 102260219002891) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814629402) (lf 123151745466408) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794701) (lf 1116998268757917760) (lf 794701) (lf 794701)) (node (lf 3211559) (lf 1044953870201716748) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 126450683002891) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 1008900880974118956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 195719848542276) (lf 119855223881814) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178841) (lf 8191246163922941165590) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 1044949472826228758) (lf 90117)) (node (lf 12819095707) (lf 1026940571136852058) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1008900880974135340) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1035953265466703958) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187977) (lf 85767544340491) (lf 972874287676063782) (lf 1187977)) (node (lf 1026915284114751620) (lf 8264961085922410414108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 8456421428) (lf 50033081294923) (lf 50033081294923)) (node (lf 24696963152) (lf 16443179184) (lf 24696963152) (lf 24696963152))) (node (node (lf 14027071633) (lf 1008900883859898412) (lf 127557308973136) (lf 14027071633)) (node (lf 7449468967) (lf 1035922479140667432) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1035927978309894198) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018049) (lf 8781650052977196253192) (lf 17249018049) (lf 17249018049))) (node (node (lf 972878685320429716) (lf 981886979388424203) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103916399648939) (lf 1008926169741606952) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 9150566950839874437184) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 6125012668180596998164) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597573) (lf 3285391) (lf 1044943975536443418) (lf 1597573)) (node (lf 12953329823) (lf 125352782102539) (lf 12953329823) (lf 12953329823)) (node (lf 11953868503918561476612) (lf 1116987274044571692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777095) (lf 9150612004428334268512) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112709673787525) (lf 94560953106439) (lf 8191327237512327004198) (lf 112709673787525)) (node (lf 1035927981061849222) (lf 8043645193033766928412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 7084387493895012302902) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 134705745215550) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 105557411659787) (lf 1044949476047454278) (lf 12013756563)) (node (lf 12550824099) (lf 864791188308672552) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 918836587021303866) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 1044916486805815308) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 981890277923356683) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 918828887084269612) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1117004865827668044) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 891809493175287828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 8191246169420499304480) (lf 4630585349)) (node (lf 2886000675) (lf 1008892084880736284) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 981886979388424244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 134705744805900) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 5637472267) (lf 882809992380973118) (lf 647185)) (node (lf 837764100167843978) (lf 1035913683047972892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027648652) (lf 9150449851752004452406) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986667575) (lf 7453115184498247565320) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 136348502523956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 1026922976333217832) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 8486511182484352008250) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 828750301761896460) (lf 3244303) (lf 3244303))) (node (node (lf 2214830093) (lf 1035940071326973963) (lf 2214830093) (lf 2214830093)) (node (lf 106115691372703) (lf 9150404810258172526636) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025113761) (lf 1026932873683042380) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 1044953870738587668) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 774704906874748956) (lf 127555161325604) (lf 1105927)) (node (lf 55528894275619) (lf 837755296490618908) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077637) (lf 1008918473160097844) (lf 15638077637) (lf 15638077637)) (node (lf 1941733) (lf 134705744920602) (lf 1941733) (lf 1941733))) (node (node (lf 927828394321723526) (lf 94561490010123) (lf 882809992917844030) (lf 927828394321723526)) (node (lf 97318390243469) (lf 8486529180390187106332) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1008906378532274230) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812229816) (lf 127555161096200) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563942551) (lf 1026920779659116598) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 1026932871938015272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 918839885556187200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 891813890684928012) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 136347495596043) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 8486367059599694495788) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1117015860944044116) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 127555161210902) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 1044957169407737878) (lf 155655)) (node (lf 14966841503) (lf 119855828156506) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 94566456410156) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 136347898544214) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 352267) (lf 981870486713761803) (lf 882806693175001126) (lf 352267)) (node (lf 30239321546787) (lf 819740902544556060) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416455883) (lf 1117012562409111604) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 134703731834954) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1035922479140667403) (lf 1071975470918910040) (lf 1543675923)) (node (lf 12886352044) (lf 102258474123304) (lf 12886352044) (lf 12886352044)) (node (lf 5839167571) (lf 864793388808405050) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 119855223881768) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451415) (lf 1008911878103760960) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 1044919785877618708) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3441009) (lf 8191102054232423186464) (lf 1597575)) (node (lf 15100813469) (lf 126452293746699) (lf 15100813469) (lf 15100813469)) (node (lf 13758931139) (lf 100061195714612) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 1117015861346893920) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 9060122664) (lf 936849888971980842) (lf 95118293049477)) (node (lf 162730472685576) (lf 864776898818342940) (lf 162730472685576) (lf 162730472685576)) (node (lf 5167947789) (lf 8043618185729653817398) (lf 5167947789) (lf 5167947789)) (node (lf 2040053) (lf 1103503967784779846) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 112159514787892) (lf 1044957172628963398) (lf 46732801187861)) (node (lf 169328347856932) (lf 981884780365135912) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775721031) (lf 1026922976333430842) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 6272568601973985820684) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 1035933474257109003) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 1008900880973856812) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 112158642454604) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 855785094202769428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 6272640672762163413028) (lf 4630683653)) (node (lf 11476967587) (lf 85770363011100) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1116994970222805044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 1103490770289606676) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647199) (lf 123154362794024) (lf 891820490170613828) (lf 647199)) (node (lf 164929764409380) (lf 1008892084881113116) (lf 164929764409380) (lf 164929764409380)) (node (lf 6376005711) (lf 8265060179407863906358) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 792718205939564552) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 9060728884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 918839882200645672) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297300) (lf 9150611983537613340730) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3178773) (lf 6272631652368769122316) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638235) (lf 9060401236) (lf 103914654638235) (lf 103914654638235)) (node (lf 105565935583390) (lf 837764094328520748) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345375905) (lf 123151745466452) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 792723704437309462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 85765396856843) (lf 972878685588357156) (lf 581639)) (node (lf 29139809902597) (lf 85767678754844) (lf 29139809902597) (lf 29139809902597)) (node (lf 15637979273) (lf 112158642372660) (lf 15637979273) (lf 15637979273)) (node (lf 15906676909) (lf 1103503965234642976) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 127556101013566) (lf 5435957261)) (node (lf 103915460010125) (lf 1035913684658733084) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 100064014549046) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 936849886690279432) (lf 2105581) (lf 2105581))) (node (node (lf 10805747849) (lf 1116992772206690358) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 5772050472) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410617757850) (lf 1026926274868314176) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211553) (lf 999900281742016524) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 119855827861590) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 8043699245025388494892) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892579) (lf 125352782102612) (lf 1892579) (lf 1892579)) (node (lf 3178833) (lf 936849887629803542) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 828750302701420570) (lf 286739)) (node (lf 53330676293661) (lf 1035951066443415563) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 981879285223211052) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 1008926171754922074) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 1026906483658555403) (lf 972878685722574886) (lf 1400971)) (node (lf 56628540203047) (lf 837755298369716252) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 1117015860944044084) (lf 14698520779) (lf 14698520779)) (node (lf 1666396739890462770) (lf 16443572400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570224147) (lf 94567060717612) (lf 7969885257028256448574) (lf 5570224147)) (node (lf 3691421747) (lf 5771788328) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 8486367067296275890234) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 828743704692031500) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 1116994970222805003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 123153758814248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424395685918) (lf 9150620994035402981440) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 1044923084412551188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3359091) (lf 127555161292832) (lf 1335443)) (node (lf 12953329809) (lf 85765396955164) (lf 12953329809) (lf 12953329809)) (node (lf 13758931077) (lf 1026920777309929524) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941351) (lf 134701986676744) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 102263641554984) (lf 107764488994884) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 9150422830154240180278) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 1103503968992739416) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645083369476) (lf 119855827861556) (lf 8191327260602071187536) (lf 10182981059645083369476)) (node (lf 1499191) (lf 1116992771199516712) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 1008908577555529786) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178765) (lf 792718206208000012) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 105561572507659) (lf 1286173) (lf 1286173)) (node (lf 34638576148511) (lf 94566456131628) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 9150566957436944203852) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 127555698065428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 7010528450110397169700) (lf 11074084997)) (node (lf 12013854883) (lf 7084324429206577840156) (lf 12013854883) (lf 12013854883)) (node (lf 13356277897) (lf 105558888153140) (lf 13356277897) (lf 13356277897)) (node (lf 16040878251) (lf 1103472078725873686) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 126452897726504) (lf 999907980739330118) (lf 1187975)) (node (lf 164929764360204) (lf 8265123215508996046876) (lf 164929764360204) (lf 164929764360204)) (node (lf 7449731147) (lf 918834387998048310) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 8191102041038283653128) (lf 25233924184) (lf 25233924184))) (node (node (lf 100615985488019) (lf 864791193073483830) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 1008911876090232872) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040025) (lf 1116994970625966138) (lf 2040025) (lf 2040025)) (node (lf 3162391) (lf 828755799320117260) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 119856096297044) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475369022) (lf 8486340038001930223660) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564843680) (lf 8456421460) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260741) (lf 7969741119849947774998) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1630343) (lf 819740903416971292) (lf 8191327236412815376420) (lf 1630343)) (node (lf 55528894341157) (lf 1035913683047710748) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143113) (lf 125351037141044) (lf 15638143113) (lf 15638143113)) (node (lf 7449927759) (lf 1103500666968145956) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940489) (lf 94567060373548) (lf 999906881764573252) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 837764092583575592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 9150566945342316298294) (lf 5436465229) (lf 5436465229)) (node (lf 1941693) (lf 1071957875511640072) (lf 1941693) (lf 1941693))) (node (node (lf 14563844233) (lf 918836583665713163) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 126450682986536) (lf 1531963) (lf 1531963)) (node (lf 745549) (lf 1008911876090413120) (lf 745549) (lf 745549)) (node (lf 3195173) (lf 1044939576550342668) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 125353386082390) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 918828890439909420) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859747) (lf 1026940568519524438) (lf 1859747) (lf 1859747)) (node (lf 3342673) (lf 7305766419586253045782) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 828753601236353050) (lf 1106053)) (node (lf 10625756967207516225552) (lf 1035953265466703883) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1008900882987483180) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 9150621008329054142554) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142603) (lf 8191210143922015158310) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 837755301054070812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 125352782102580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 134704134553680) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 102263641554996) (lf 1044953873557159998) (lf 14161191059)) (node (lf 3959873587) (lf 126450682724392) (lf 3959873587) (lf 3959873587)) (node (lf 119860928987282) (lf 8265060181606887161914) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326211) (lf 7453151215494289850380) (lf 3326211) (lf 3326211))) (node (node (lf 120407194837147) (lf 105562176651328) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559213) (lf 136347898544168) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 981896874993287244) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3408249) (lf 936849888300892192) (lf 1089541)) (node (lf 8265006124671624773776) (lf 918820090991149084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 864793387331960884) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 1103463281961631756) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980775231620) (lf 105562444922920) (lf 118759605272664) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 85767679016988) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 8043645207327418089526) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 5460866824533992112136) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 125351036878859) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 102260219002920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 8412697184591615311930) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7453178237092054122508) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 981896878281670732) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 819749695819005996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 9150593979034708475980) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 1044943975133790228) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 126452897726475) (lf 891809494249029668) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 8264916049926136627228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143175) (lf 1116998268757737524) (lf 15638143175) (lf 15638143175)) (node (lf 130857723248810) (lf 1103500666028621846) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695883) (lf 136347495235595) (lf 999917876343980120) (lf 1695883)) (node (lf 130304007577771) (lf 8412724189696705167388) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 1026920777310175286) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 891809492369981448) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416376981) (lf 100064618528822) (lf 12416376981) (lf 12416376981)) (node (lf 135801968320663) (lf 105561572507688) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 8265060184905422045248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 101166882062348) (lf 3293463) (lf 3293463))) (node (node (lf 846764701413228692) (lf 125351037141003) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421873) (lf 864785692092792876) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 1117012562409111636) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 882802294054748182) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061023700435124228) (lf 864776894657298443) (lf 855780697364217894) (lf 9740061023700435124228)) (node (lf 125905692565667) (lf 7084369465202851627036) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874094915720) (lf 123151745466420) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 69826438291535) (lf 1103500667102363686) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 981879282806915079) (lf 127556637884486) (lf 10805715081)) (node (lf 3154468903) (lf 94563771711528) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1008906380545622070) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640382) (lf 1044939576281907208) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14564139169) (lf 102263910203450) (lf 14564139169) (lf 14564139169)) (node (lf 1414164371814563866) (lf 125351037157416) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794653) (lf 105561572687936) (lf 794653) (lf 794653)) (node (lf 3227943) (lf 5682272796012252938260) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 136348502523990) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 1026915279752036396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 195719848542244) (lf 1026943867054456918) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211609) (lf 1044943975268007958) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 8191327228716233981974) (lf 155653)) (node (lf 14966579355) (lf 1035947767908483083) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1026915279752052780) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 1117018059967332438) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 85771235786780) (lf 127555161341990) (lf 1138699)) (node (lf 125355399856260) (lf 8412535038512355262492) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 1008926169741606964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3014766) (lf 134702926528574) (lf 3014766) (lf 3014766))) (node (node (lf 14027202705) (lf 1026915279751708679) (lf 1071971072872398928) (lf 14027202705)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 1116992771602710582) (lf 15101206673) (lf 15101206673)) (node (lf 17248821441) (lf 5534689831825006821388) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878684649324680) (lf 1008908580172857402) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276715) (lf 1026940568519524392) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 8412724209487914467392) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424553) (lf 6272586620770541846548) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1138823) (lf 3309935) (lf 1044953871141240858) (lf 1138823)) (node (lf 15100813471) (lf 1117019160485757030) (lf 15100813471) (lf 15100813471)) (node (lf 11953940561512599404548) (lf 837769590141796404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777063) (lf 1026943868799320160) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293082253) (lf 94567060045864) (lf 1044953871946547238) (lf 95118293082253)) (node (lf 126456052375686) (lf 8265006121918684200988) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436448837) (lf 7527109351664846848054) (lf 5436448837) (lf 5436448837)) (node (lf 1859763) (lf 1103500669115629636) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 105562444922932) (lf 8191327255104513048646) (lf 14161240211)) (node (lf 12550824083) (lf 918834384642424872) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 102260353433658) (lf 5704818709) (lf 5704818709)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 1008911878707740736) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 94563637559340) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177917086) (lf 112158642438220) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473717) (lf 936845489449074708) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1044943975939096608) (lf 1409392645)) (node (lf 3422871587) (lf 1026906483658653724) (lf 3422871587) (lf 3422871587)) (node (lf 13893165251) (lf 1008908577555300404) (lf 13893165251) (lf 13893165251)) (node (lf 15638257893) (lf 1103472078591655956) (lf 15638257893) (lf 15638257893))) (node (node (lf 253963) (lf 9060401192) (lf 891817191635730494) (lf 253963)) (node (lf 1417261) (lf 1116978477548601372) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 864791192469504054) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 792714907404632072) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 136347495333899) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 1035930175722176552) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054346977364) (lf 9150593969139103825978) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3260687) (lf 7010483400919983849484) (lf 3260687) (lf 3260687))) (node (node (lf 1946329101) (lf 1117004866834595916) (lf 1946329101) (lf 1946329101)) (node (lf 105015911309471) (lf 819749698637578284) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490593) (lf 9150621000632472748108) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 5903651740395191353366) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 855785095276511268) (lf 73735)) (node (lf 29140078370853) (lf 864776894657495068) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027366537) (lf 1026932871938015284) (lf 14027366537) (lf 14027366537)) (node (lf 1941709) (lf 134701986873376) (lf 1941709) (lf 1941709))) (node (node (lf 1187857) (lf 94567328546860) (lf 891817192172601406) (lf 1187857)) (node (lf 130304007577765) (lf 9150611967044938924060) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1026920777310191670) (lf 14966972619) (lf 14966972619)) (node (lf 9187586568371679461560) (lf 1071953477465128968) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416376969) (lf 1026920777309929483) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 1035940071326973992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 105558888316992) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277083) (lf 909828289194442764) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 136348770959444) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 9150449846254446313516) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876195) (lf 123153758814292) (lf 1876195) (lf 1876195)) (node (lf 3195211) (lf 1071953478404653078) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 1071984264730230806) (lf 155659)) (node (lf 8191210140627843104918) (lf 1026943869403299936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 8412724223781565628506) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 614411) (lf 981870490002604060) (lf 891813892429758502) (lf 614411)) (node (lf 56627600613411) (lf 7084387479601361141788) (lf 56627600613411) (lf 56627600613411)) (node (lf 13893214411) (lf 119855223881780) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 134704134488144) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1116987273641295879) (lf 127558248497246) (lf 1812111379)) (node (lf 11879678096) (lf 105557411659816) (lf 11879678096) (lf 11879678096)) (node (lf 6107603027) (lf 8043645209526441345082) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 1035930177937129530) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1026943867054456872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418591) (lf 8486529200181396406336) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195179) (lf 6272613642368306118676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3457393) (lf 101166882226208) (lf 1204363)) (node (lf 106113677893777) (lf 136348502573176) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369543875) (lf 100061329932340) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 1035953267077333092) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 3489988619) (lf 127555698245674) (lf 112710479093893)) (node (lf 162730472669192) (lf 918820091528314908) (lf 162730472669192) (lf 162730472669192)) (node (lf 114912724082885) (lf 8264979114614571089974) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 134705745281094) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122309) (lf 9060384820) (lf 1071984267951456326) (lf 46732801122309)) (node (lf 169328347856916) (lf 1008906378532012072) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775720983) (lf 1035930175722389562) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 1044917586317459468) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539944263818) (lf 1116998269764829248) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956079) (lf 1026915279751774252) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690018385) (lf 8265123241897275113548) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 882806691967041556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 792724804888477732) (lf 4630814725)) (node (lf 12013838499) (lf 774704901304713244) (lf 12013838499) (lf 12013838499)) (node (lf 14027382981) (lf 102263037575220) (lf 14027382981) (lf 14027382981)) (node (lf 16040960227) (lf 1103500665894404116) (lf 16040960227) (lf 16040960227))) (node (node (lf 647215) (lf 125351036780551) (lf 972885283463430212) (lf 647215)) (node (lf 1351104630041640972) (lf 1026906483659030556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 8412634131997808754742) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 792723703497785352) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671546515) (lf 8456142859) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669463) (lf 105558753935400) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 1026922978078392378) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 792723703766220812) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 9328836692) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550622) (lf 8043618180232095678508) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564909264) (lf 125351037157460) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178821) (lf 1044925283570057238) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 85771235524636) (lf 127555698196516) (lf 1122439)) (node (lf 55528894308389) (lf 981870486713958428) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143185) (lf 5772050484) (lf 15638143185) (lf 15638143185)) (node (lf 15906480301) (lf 134701986906148) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 837764098019508268) (lf 1071961177267748926) (lf 2214731785)) (node (lf 130303739076749) (lf 1116978477951549468) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 8265123229802647207990) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 972878683709308936) (lf 2105533) (lf 2105533))) (node (node (lf 12416458901) (lf 1116992772475125814) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 119852807913512) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 1035933474257272896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 127555697999884) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 123154362794070) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 8265060173910305767468) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 1117019159478976596) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 972878684648833046) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 7010483408616565243930) (lf 548883)) (node (lf 53330676293649) (lf 1117015861950873696) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 8412724198492798189612) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8486529214475047567450) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 1035913685262712860) (lf 999900283486847014) (lf 1663115)) (node (lf 88858040197222780681601030) (lf 8043618171436002656284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 123153758814260) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 134706147754094) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 94566456066059) (lf 8191246185913173721150) (lf 10134659219)) (node (lf 3959857203) (lf 119852807651368) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 9150449853951027707962) (lf 6107586627) (lf 6107586627)) (node (lf 3285391) (lf 7010429357724455305228) (lf 3285391) (lf 3285391))) (node (node (lf 85232590831888008332066826) (lf 102263642112058) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 1035953265466703912) (lf 12953559227) (lf 12953559227)) (node (lf 105785658223678075989245982) (lf 1035933475868033088) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375405) (lf 792723704303091732) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1071953479075741728) (lf 1597587)) (node (lf 15100813457) (lf 819740897712603164) (lf 15100813457) (lf 15100813457)) (node (lf 15369543813) (lf 1035927976698888244) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 134702523547656) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 102263909990440) (lf 108864000622662) (lf 7526974222789667537028)) (node (lf 10994466657705893576714) (lf 8486421093999130017820) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323589) (lf 7527136373262611120182) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147479) (lf 134705745428568) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 119852807651339) (lf 1044953874765119568) (lf 10537312403)) (node (lf 30239992635415) (lf 100064014286888) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1035930175722405946) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 112155823800331) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 6863008545114027376684) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 981896877409255500) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 1071957876316946452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 101166882258980) (lf 10000375941)) (node (lf 15235080355) (lf 7527046286976412385308) (lf 15235080355) (lf 15235080355)) (node (lf 14564335815) (lf 981890277923356724) (lf 14564335815) (lf 14564335815)) (node (lf 16040681643) (lf 134701986791446) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 126453166161960) (lf 127556637818950) (lf 1302673)) (node (lf 97318390292645) (lf 8412697168098940895260) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 100061330178102) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456473) (lf 101166882029576) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 819742003734659206) (lf 864791188308672523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 1026926274868150312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 918839882737614912) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7010528436916257636364) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 123154362794068) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 9150422824656682041388) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214162190496) (lf 1008926169741606996) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3342661) (lf 8191102048734865047574) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 837755301658050588) (lf 1044953871812329508) (lf 1122313)) (node (lf 55528894275589) (lf 1116978477548339228) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044953874766020804) (lf 126450682986548) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7449927727) (lf 134705745002532) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 94563637493771) (lf 936857586492899398) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 864785690750451752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 981884782781349942) (lf 6510223437) (lf 6510223437)) (node (lf 140753864851644) (lf 7305766411889671651336) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14564139157) (lf 918836587893719098) (lf 14564139157) (lf 14564139157)) (node (lf 34638576050203) (lf 136347495596072) (lf 34638576050203) (lf 34638576050203)) (node (lf 745501) (lf 1026926274868330560) (lf 745501) (lf 745501)) (node (lf 3309861) (lf 1044943974596919308) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 125351037157387) (lf 6375596055) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 94563772039212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 1035947767908483158) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 7969849206241004863510) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 792727003240677402) (lf 1138821)) (node (lf 10805829789) (lf 1117018060974129252) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 8486529189186280128556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 1035947769519194202) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000833945388945089052676) (lf 1116978478823964700) (lf 1044939578295173158) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 7527136358968959959068) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1117019159478976564) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 134704671424600) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 102258474123275) (lf 1044946177512521798) (lf 10403111059)) (node (lf 12550856883) (lf 136347495333928) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 8412634134196832010298) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 7674512144379207122956) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 105558753935371) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559197) (lf 819749693805723692) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 1008918473160163404) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 8191102047635353419796) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3424633) (lf 999900283084193824) (lf 872488965)) (node (lf 1335331) (lf 85767544438812) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 918836583665713204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076843046387410583718) (lf 134701986709516) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 139275) (lf 112159246352424) (lf 122058140155998) (lf 139275)) (node (lf 11611234467) (lf 981870486714220572) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697860) (lf 8265006136212335362102) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523800631) (lf 6272523563778688778248) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836371475) (lf 125353654517812) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437512780695877238806) (lf 102260353220648) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 9150566947541339553850) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326221) (lf 1044919785340747788) (lf 3326221) (lf 3326221))) (node (node (lf 1946378261) (lf 1008918473160097803) (lf 1946378261) (lf 1946378261)) (node (lf 96114251527134608588390430) (lf 8043600165833586163756) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 141302345490649) (lf 1008918475173527628) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309887) (lf 7674755343157132083220) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 85770966990876) (lf 936845490522816548) (lf 13221666949)) (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 105561572507700) (lf 14564253833) (lf 14564253833)) (node (lf 130857723052202) (lf 1103503964563554326) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302663) (lf 9060728872) (lf 127557845778520) (lf 1302663)) (node (lf 103915460059301) (lf 8486511165991677591580) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 1035927976699134006) (lf 14027448519) (lf 14027448519)) (node (lf 136904835801273) (lf 909823890879496200) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563860629) (lf 100061329932299) (lf 14563860629) (lf 14563860629)) (node (lf 7010591510958326464662) (lf 112155823800360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 8412634137495366893632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 855780695619387404) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413228684) (lf 126452897726548) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691389105) (lf 8043645201829859950636) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806307) (lf 119855223881812) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 891809493309505558) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188972292462395396) (lf 918820090991050763) (lf 882802295128490022) (lf 1188972292462395396)) (node (lf 125905692565637) (lf 7527091322972686172188) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766020744) (lf 125351037157428) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13503584176538181550126) (lf 134705745018918) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 981879285827190828) (lf 936859785516154954) (lf 11879456905)) (node (lf 4228243499) (lf 981879282806915112) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 8486529194683838267446) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563509310) (lf 8191246156226359771144) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14564139145) (lf 102263641784378) (lf 14564139145) (lf 14564139145)) (node (lf 1414162721943142426) (lf 126450683002920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696397) (lf 8265123235300205346880) (lf 696397) (lf 696397)) (node (lf 3260711) (lf 5903633724897170210836) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 9060728918) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 1035922479140995116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1603336999258325028) (lf 1035951066443415638) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227993) (lf 8781541974282720559126) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 1044953870872805398) (lf 286725)) (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1035922479141011500) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 125352782102614) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 106507) (lf 85770967367708) (lf 1071953479478394918) (lf 106507)) (node (lf 125355869642884) (lf 8486322014807327686684) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175202411205714526218) (lf 1026940568519524404) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 24696963152) (lf 134703329181764) (lf 24696963152) (lf 24696963152))) (node (node (lf 7674638256168252833928) (lf 1026915279751708683) (lf 999917876880851032) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 94566456066088) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 7527136375461634375738) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 5682263784414951669772) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 972878685320429704) (lf 1008908580441292858) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911276699) (lf 1035947767908483112) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 8486511185782886891584) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 828747003763834900) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3375473) (lf 792723705108398112) (lf 1204359)) (node (lf 123708011454623) (lf 1117019159478976523) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 864791188308672564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805324288199) (lf 9150621011627589025888) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479126669) (lf 94560953106443) (lf 891809494651682858) (lf 112710479126669)) (node (lf 22542605918217) (lf 8412580074508629049372) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 837769591886659638) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 134705745264708) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 112159246352436) (lf 1044953874094030918) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 100061195714600) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544182333624451366932) (lf 981886979388637242) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178761) (lf 5682272791614206427148) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 1026926274868150283) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 94563771777068) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1008918473160179788) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 972874286468104212) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 8191327234213792120864) (lf 4630618117)) (node (lf 6644097059) (lf 1035913683047612444) (lf 6644097059) (lf 6644097059)) (node (lf 15503777987) (lf 1026922976333217844) (lf 15503777987) (lf 15503777987)) (node (lf 16712016103) (lf 134701986775060) (lf 16712016103) (lf 16712016103))) (node (node (lf 385035) (lf 119855827861544) (lf 972881984928546878) (lf 385035)) (node (lf 24741897609229) (lf 85770363371548) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 918834385179476022) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 792716006916276232) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044238822162438) (lf 136348770959412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505339063) (lf 1116994970222805032) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248486510676) (lf 1008908579568877626) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3293455) (lf 7453205258689818394636) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 1117004865827602443) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299327646) (lf 7084387488397454164012) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709622460577) (lf 1035940072937799756) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473729) (lf 6125057705276382412822) (lf 3473729) (lf 3473729)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 909828290805055524) (lf 188423)) (node (lf 24741763391493) (lf 918820090991247388) (lf 24741763391493) (lf 24741763391493)) (node (lf 15638143173) (lf 1035940071326974004) (lf 15638143173) (lf 15638143173)) (node (lf 1941677) (lf 1103496268653133856) (lf 1941677) (lf 1941677))) (node (node (lf 1140957193) (lf 819749693805658123) (lf 936853188446388286) (lf 1140957193)) (node (lf 103915728511117) (lf 1026906485403975708) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1035927976699150390) (lf 16040714443) (lf 16040714443)) (node (lf 9445854496202495295672) (lf 855785093397463048) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563860617) (lf 1035927978913873974) (lf 14563860617) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 1117004865827602472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 981890277923520576) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326235) (lf 936849886958714892) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 9060728916) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 864785694911365164) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 1035953265466703956) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 855785094336987158) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 6125039693076896153626) (lf 286731)) (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041038983332) (lf 8486511200076538052698) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155211) (lf 1008892084880637963) (lf 909828290939273254) (lf 1155211)) (node (lf 56628003282983) (lf 7527109337371195686940) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410282221763) (lf 1026943867054456884) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 134704671359064) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 1116987274648551468) (lf 1071978769453793374) (lf 3422724115)) (node (lf 12886352016) (lf 112155286732840) (lf 12886352016) (lf 12886352016)) (node (lf 5704933443) (lf 8265006138411358617658) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1035930175722176523) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 1035951066443415592) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105784551419033653416149022) (lf 9150611986836148224064) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 828750302298767380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3482023) (lf 891809493980594208) (lf 1335435)) (node (lf 123705863938193) (lf 136347898544139) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 981884780365135924) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 1117018060370149476) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 9328558120) (lf 1044943976610185258) (lf 112711552835717)) (node (lf 1400875) (lf 8043699236229295472668) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8412553067204515938358) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 1103500669920936016) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 5637570571) (lf 1044949476315889738) (lf 10182836931262867980292)) (node (lf 1387137825643986964) (lf 1026920777309929512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426915254343) (lf 1116994970223018042) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 1116998268757737483) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956063) (lf 1035922479140732972) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 8412697194487219961932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 936849887495585812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 828753601907441700) (lf 9463472261)) (node (lf 15235063971) (lf 6715389547731715719196) (lf 15235063971) (lf 15235063971)) (node (lf 14564253893) (lf 918839882200645684) (lf 14564253893) (lf 14564253893)) (node (lf 16040960203) (lf 1103503964429336596) (lf 16040960203) (lf 16040960203))) (node (node (lf 81605370723245044590002182) (lf 125353386082344) (lf 936857585956028486) (lf 81605370723245044590002182)) (node (lf 164929764409356) (lf 1035913683047989276) (lf 164929764409356) (lf 164929764409356)) (node (lf 5302214727) (lf 8486421108292781178934) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 792724803009429512) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282159251) (lf 9329164340) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 105558888153128) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843417) (lf 9150620990736868098106) (lf 1843417) (lf 1843417)) (node (lf 3227925) (lf 6272640659568023879692) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186389) (lf 119855827861588) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015844192414) (lf 8264979109117012951084) (lf 105015844192414) (lf 105015844192414)) (node (lf 1013431976446263456) (lf 126450683002964) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195205) (lf 792724803948953622) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 819740903148535836) (lf 1044939578160955428) (lf 1237127)) (node (lf 55528088969221) (lf 1008892084880834588) (lf 55528088969221) (lf 55528088969221)) (node (lf 14564335753) (lf 119852807913524) (lf 14564335753) (lf 14564335753)) (node (lf 1957999) (lf 134702523777060) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 864785690750451723) (lf 909834889216999492) (lf 5435957257)) (node (lf 6936768500368374268044) (lf 94561490010152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 8412697182392592056374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007277) (lf 999900281473581064) (lf 2007277) (lf 2007277))) (node (node (lf 14563942549) (lf 100064618856502) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 123151745450024) (lf 16711688377) (lf 16711688377)) (node (lf 794715) (lf 1116998268757901376) (lf 794715) (lf 794715)) (node (lf 3277089) (lf 1071957875780075532) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 123151745466379) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 8412634126500250615852) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 126452293746772) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 999900282413105174) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 1044923084815204378) (lf 548899)) (node (lf 10625612834976808796176) (lf 123154363039840) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 8486511174787770613804) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 9150612001129799385178) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 1035913683047514123) (lf 127555698212902) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 8264979100320919928860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 1035953265466703924) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 134703329247300) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 100064618266676) (lf 1044943977952362558) (lf 10403094675)) (node (lf 3557187619) (lf 123151745187880) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 918836584202731578) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 102263037575179) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 1117018059967332392) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 1116998269160849472) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 1044925283435839508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3252619) (lf 882806692772347936) (lf 1597603)) (node (lf 15101075617) (lf 837755296490520604) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311429) (lf 1116992771199516724) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 1103500665089097736) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 105562176487464) (lf 111063023878218) (lf 7527046280383705464964)) (node (lf 10994520702001000833034) (lf 9150503880653881835548) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724033677) (lf 864791189650931766) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 134705745477726) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 123154362794036) (lf 1044957173836922968) (lf 10537312389)) (node (lf 34638307581975) (lf 864793387331960872) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 102263037804602) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 112159514853452) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705567) (lf 7084369473998944649260) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 8412724216084984234060) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 1044939577087213588) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 85771235328007) (lf 855780697230000164) (lf 11074117765)) (node (lf 12013887651) (lf 774704903452196892) (lf 12013887651) (lf 12013887651)) (node (lf 15638077639) (lf 1026926274868150324) (lf 15638077639) (lf 15638077639)) (node (lf 15235375275) (lf 134702523662358) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695889) (lf 136347495235591) (lf 1071965574777389126) (lf 1695889)) (node (lf 103915728511147) (lf 9150566931048665137180) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 981884780365381686) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456441) (lf 855780695350951944) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805764245) (lf 100064618512438) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 1035933474257109032) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107586587) (lf 918839882871832640) (lf 6107586587) (lf 6107586587)) (node (lf 3227927) (lf 7305676342096147333132) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 123154631229524) (lf 103914386137229) (lf 103914386137229)) (node (lf 21475368992) (lf 837764097147093036) (lf 21475368992) (lf 21475368992)) (node (lf 1859683) (lf 1026940568519524436) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 101166882144278) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 837755296490422283) (lf 828755801064947750) (lf 9740061023700435124228)) (node (lf 88253503491431971867082756) (lf 85770363109404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 972891882010476680) (lf 136347495596084) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8523735119) (lf 134701986922534) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 94567328809004) (lf 972886383511928902) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 918828887084204072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502292496) (lf 8412724203990356328502) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438225983) (lf 7969849198544423469064) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458889) (lf 102263641767994) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629418) (lf 8456405032) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794709) (lf 1035933474257289280) (lf 794709) (lf 794709)) (node (lf 3162407) (lf 8191327223218675843084) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 126452897726550) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 981879282807242796) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 55531981545509) (lf 1117012562409111638) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 8191210135125922136086) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 936849887898239002) (lf 1204357)) (node (lf 106113677910173) (lf 1117018059967332363) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 9150611975841031946284) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 1117012562812010586) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 85770967695388) (lf 7969885243834116915238) (lf 81000834017446539126980612)) (node (lf 100066766635142) (lf 864776895999770652) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921925) (lf 126452293746740) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 16443572408) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 102263909990452) (lf 8781560015069509140550) (lf 12013723795)) (node (lf 12282388643) (lf 8456142888) (lf 12282388643) (lf 12282388643)) (node (lf 5973385285) (lf 8486421110491804434490) (lf 5973385285) (lf 5973385285)) (node (lf 3449251) (lf 7969660049559096819724) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 105562176667712) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 837764092583641132) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373598) (lf 1026932871938080844) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375413) (lf 101166882127892) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 127555698163744) (lf 1409359877)) (node (lf 2617548835) (lf 85767678656540) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 102260219002932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 134702523580428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253969) (lf 112159514787880) (lf 15570763952) (lf 253969)) (node (lf 12550774955) (lf 1008892084881096732) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697804) (lf 8412580088802280210486) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798679) (lf 792710509358055432) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 126452897726516) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957927) (lf 981886979388424232) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 981886981804605498) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 8781343810401557757964) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 1026932871938015243) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 8412535047308448284716) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025179297) (lf 8486529206778466173004) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 1044949472692011028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 85764591550475) (lf 972874287541846052) (lf 13221798021)) (node (lf 29139809902627) (lf 774704906270769180) (lf 29139809902627) (lf 29139809902627)) (node (lf 15637995657) (lf 112155823800372) (lf 15637995657) (lf 15637995657)) (node (lf 129757540335786) (lf 134705744887830) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695879) (lf 8456044555) (lf 1071975470382039128) (lf 1695879)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1116992771199762486) (lf 14966989007) (lf 14966989007)) (node (lf 9445854497302812360920) (lf 936845488643768328) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805764233) (lf 1008906381149601846) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 981896874993221672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 8486421113790339317824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 855785093665898508) (lf 3162395) (lf 3162395))) (node (node (lf 846763051944411276) (lf 126450682986507) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389089) (lf 8265006130714777223212) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 1026943867054456916) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 972874286602321942) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292932182022) (lf 918820095219302428) (lf 891809494383247398) (lf 1188972292932182022)) (node (lf 94569074278532) (lf 819740899725983772) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766004360) (lf 126450683002932) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040911055) (lf 134701986955306) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 972891881070067792) (lf 14026940553)) (node (lf 7449468971) (lf 1008900880973791272) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 1026920779055136822) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884026638398) (lf 8191327221019652587528) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 828750302433935496) (lf 102263910219834) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11584834533905444192282) (lf 136347495612456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 696349) (lf 8412697187890150195264) (lf 696349) (lf 696349)) (node (lf 3309863) (lf 792716007721582612) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 8456421387) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 1116987273641623596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603336999258325028) (lf 1117015860944044118) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277145) (lf 1044946174291296278) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p37935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16923a2c4e90c81033e3a280cea56f153c2ea52b5820a137407152b3820a4ac626f80e28ea329e41d58a8c8e87208c3a8471180ca033c032829f0e860ccc38852af8fae1c9a385c065011a1c2c94552ad90621f2c3e483d6a5571d843ec52a9a492086a953c4070911472e17d91caa54b041494f52a3893a141a950c7d90fcb211c3f2529f8126038a2cac6f70b294a0e03292828fb7019494f4753819e1d4c0a2473f819e1cfc3a18845106e1c9c3ed929f80f2002421e529d81ee4a6e03880e2a52707bc0449292a533035c186529789be16ec2d05295866e4762949c111066e4872948c03d013d4a3e06b830ea51b1cac3c7528b898e0194203843ea513019421f5287812a038a942c0f501c54a0e00480788e931d24067528180ca051293fc0d5061949f639587eea4f71cfc0674287850e0a5a41ac849106a1a4a93cc3a7164149de03282a7008201da8fdc3d1061d476603291fb10161dfc14a8013000e47628fdc0650e5e1d6c8fd52758dee0ef23ddc8230f7549ce8f98762a3c3006406791e10e191e4e40587928fa320dc3e85271850a49be12582f48fc31efc3f0526d87ba0c3a935d1a3236648a2934c05705be499e125827e8e831d040675163819e13dc8b1873ea4cb48ec1eb526386860fea8f5c24923d5498603280e7013601e492fc72b0e6d4976088814285670dd4159525b8b0a389292cc2030795495e04582b2a4ab468c929c2a90f0e21023d0c8490f4149461d383d2a49f0bc417b924d81ee0c3a925c84f0f6721243d95249a3e61db23c8c8230f21491e06a830ea48b468c921c315236948d607b9234a4831fcc3df873c8e771e4c405873aa47f0404187522f862a0e9c917520f811e03dc171920ea47b08dc2ea523b907a1f1291cc5a70b3548de4058716a46b0b8c18652338f4a1e1e4178786a393033c8e48078a3471ac436747b1a3461ec241ec83f10791d1e3a380ce8feb21243fa5231862a0cb2917c379245b0f4c8d4d1a90f6148ae35d85890df948a618a832aa44f080c1e7522586360ed41bc484b909a212c8db474d8e9a211c394522389c2038a910c4ed0b411c660798718a43f092413f467b80d21d143be80cf0cf60a6a3c6c2b5019e47843c6478b908a1e2a3bdc8370ef51d5e3b6872b906e1caa388c7110ead487603380cf0ea6052a90dc84d0f61486607083cea42f0cac90ad1b30d9d1e863d0832a8e6b211c39a5213a282203a908c5fb239f1a4c8e7880ea41f015c0595201811601a41219201056a48363bc920b908e1e32904c23107fd1dde03492008e3b07940db80cf013a1cfc42287328e33023c02780b28e171f84067871d0e9101ee3bb877f0e161c6439387df00f509be3a180ce80f709bc03d52078806033c21f8743240b20dc3ed52038efe202c3ef520184860a5a8ffc4070a6e110a3abc757028547f60888714a3f701dc0028142a3f302548fbc4db01c547d63a980ce8e2b1c5406751f3906e1d5a3a9c757106e1d0a38ac7150e8909be004843e84d721143a9426784ce09bc1358baca3e3019c02080ed23df01dc8f6c0cf2393472439351eb80e20d0c14f475990461d9238ac7150eb2050a8ead1d50eed47a60f68142a3cf191414251e5908a1dda3b0c8470ec1478e27285a48faf21143eb51e1908e1d028efc3e3079547763b48218835b02440d651db8eb2208c3be51d9828601dc8ebc75323ab211439351d38ed64746423874ca39f213441951cd8e321dfa143c77f019e1c643a342818502008414351cb84860a528e4c8450e7d471e0388249053d471635c86fb2387214c416c6850e431c8441651c18d9a1c7e41e871f10561a128dfc6b10e4a1bea8dec023006e09fa8ddc0fd061906c604881b0a28b1ac48a247af81c20f2a391c7230f5d46768ce87b084ab094c12a86a8a31b0e748c64fd385223f4a392c725109546e605384c2a36f1ac437e5195a32a1ec28dac32d236720ec8d8c8490f4146be41e871f0f8a0f4a392c72510721b428d6c6c70d561c0c1b586e2a35745d401c51a98e4a1f028d3c24b00ae0a0a8d2c6bd0df9468e39287c107a946863e087a9909a1ea23d1c7a307aa1c7c3e2519f90964676426879ea33730542bb8bfaa3330c4c1488338a32f016c1415195909a20e28c9c2310ba91fde42687f6a32320fc3d1518f814e08bc0ee518d845a029c0ee518b8cca462624984bca30f1be4341884b109a209a8c2c6bd07560ce28c1c24d04960e428c0c24b05ba0b0a8b0c41322c11b9e38086e6a2ff0e5c1c8517d87361bd2000c009000a00042648531087a05148bdc7dd22f3208c3ac46278c3a189c354517781b6037c01c5175849a093c3544fc189da038a7c0cfc11f0214c47dc517383fe16728b8c7030dcd45be36286e4a2db00d409c4805908a20128b5c0d301ba08ea8b4c6ab0dcd459e080916587da0c3a8b1c8450fd5458604a84e30935172e2e586f48b83170437a515d8e0a1bd22cfc095081a45722cdc59f01c2166a8afc1ff0b86137c2d0515d895a136c24d515b873e1bd28acc69922af0e7437a515584a20b0a8a9c6cf0bf6454641d8811909220428a7c6990cda1bd28a6c0ad0dda1bac281822f0986452e02e81e0a29313f428280e2a28f1ac4320866f228b1b3c37d914390724506426884aa27f04940d5513d8d6e1b4289dc31b074a0dda89cc2910551) (ReplayFast.packedGroup 6 0x124c2b293ad0cb14ebe38285cca75b19bc9d5c5830df14ea618983ab06754e9e27f918aa72b4e544ef853f13f14e963da919124614e8e15f917ea74302a425f539f8bca19624b4c3a314560e640d0838d0d360c7437a89690e0a0eac4d553718112022c9b8539d84620fe29cdc4930ac94e660d08566a72f17a401c539594564e4e35886d0a723179405886ed0dd60afc32f82f71e62124413e827b033a00e29c7c5e90bce00e29c6d37914254e2e1cb86f4a71348ec1ea5387845e08840715385a702270a9c1c08701160e7c167890aa70315f44ef537f87460f529bec2bf0cb54dee2498a04a6f315dc4ef537782ea076a9bac399131d4dce15f838aa6e325049b7c31506f90dfe18d83b506fd489e1c49226a50b023c942536d803e09fa987c217261e026a9b5c05901694da602d8284a6cf1cd43ec5365887e4d8e9578076a56307fc08192b08297019c29b883f22f6052a9b0c1bf01354d7e3568284a6bb17ac32c535b808610fc9acd2af00f14d060249340a6af013c05a5355840204740d453538cda13029a8c55f227d4d3e2a785cea69b026c9878218a69707cc19b81428e770bec121873a813f03ac02384a7013d4c263319308835b06a40d681250ac94d263938076a68f041418652d7808201da318c5f325ad18b626f85a2882f00d408c811b089618b431886a8882b105c20a86a8a68b0f7499f5343861e0fae1f983eb0de912e617484b8a4ef08fc93b91d505294d06132812ea67f0414187533d858a0c2a99dc06f040e038a99cc3e70de94cde01e84a7266b01e4999d25f01394cc6332865ea65f46841e9532d8bca1822992c3cb079a0e64992532b88e6060a95fc06f257d4ca617f826ea64f0dd417e875f0f164c9c00982b8a64f0dd40f78192a64b0c741c853238782038a990c20b25654c7e1058fc0a63b1a0498dc5eb0cbd4c662dc84f6a62f100c21e53158cce0bda989c11502a94c4610c809d261f1cd43b5530d89da1a02985c4e908954c262f2865ea60f1d3c39b5305a4fa13da981c75f03294c0601e80e70e754bfe18a8376a5fb129c04e52fb86564be68d892f78f860f4a97ac5b904314bce311844aa5e30514977d1db05354bb60a291790e254bae2b585a485db03541e542eb85da0bac37a52e987c21bd2973c773093a1092924c5af0a5a08649248144a5cb14dc0a551dd8fc64772971c5230261460e8c1827ea4e705149398194a5c3102c22552038ef6480a96fc403087d4b7626e844aa5b70dcc1e344b9897202da967c66705e10bce27580e285df0bcc37982eea56b1dec3f752a783aa02ca949c6650de94a4608881e50e6e1ccc39c91f30ebe1dbc0a18193042e0ccc1b983d1078d4a263028280a50303e425b80b6a4f7199c17a473b81361cec15a52618f920f52208c411081e1aa2901c1f1099609ba900c1f10fc547fe03b91d723d10d963d4879e86bb0d743508364a3e3480c21f471180e21c428b6c02322d90a1e03482868cf70c0c33d471d81d21c72385c4cf0e1501ee035807a909b079c8f842b381160aca424c0ef09ed211e04692a68b2b13642ca484586024a4a41fc4d123fd20de04392609067079c967482f80e64ad2412c1e72501208e2649288903f021c948481d85f6480203bc06500ed01f6032807c80f3019403c407f80ca01fa0c9c08903250a560348294813f021c04f42b581160ad20cac0890329065e0448196887f01ac21f409b810e026a243c08d090d10f6035843c888701ac221444180d6110214cc06905310a6e034829a852f01a414b414b80ce052a0a2c0670289051e03381468293019c0a4414380ce050a242c08d09090276043809c8143021c05042b981160ae2244c08d09110ade04582b6903320fc40e47ad907e1eb23c2c83f0f09204e41f88128f2f21243cb470f906e1c3a3fec8370ff91d3e41b874e8fc7211493d4709908a1c223e5c8450fc51f263e587c88f731f2c3dc47a78f961e9a3cec7cb0f391e263e58788902b20bc40f480d905e2052349c84d0d25202e42688188f7f1efc40648038f7e200a3f9c7bf0fe51f563df87d49013202c412477590161dd23ffc82310111f3e41187fe8edf208c3b7470d908e1c323b9c8470f9d1c6e42387728d2720cc34940198e36006238bc71700311c4e38980188e1f1c3c00c470d8e1a0062384c7090031472e03491caa3d3044403391e8a5b3079496c46e78d561b9a8b7c6ab22dd46060499180a2e31aac8b8449b812a126a05dc08f017502de04780b68c171ab4305429f80e20a7a151c07105450a8603882a0854b01c415242c381260b0a8aac09322a91b7e35586de82ab01bc0aa40b5811e02d2059c08f016502e604780b88c131ab4304460f8d5a183a306c6ad0c191b8635586e08dcb1aac37246e38d561b8a89fc091227d06ae04881aa835302440d441af812206ba96cc089021a06d40c952d78be200e296ac7a50f3720bc3cd525d83de01a419b925c889701cc22552d383fe16923dec5bf0f2307fc2d147658f221d921fec80b0f790fd61fe86ed07e91fa63df87e88ebf21143af5237804e48da968c4e1097d48de019829e8eff006491b877ea59f042c0a152cd81fa4b22965c03508714b261b4830ea58f024410292b2a58b03f418752c384da454a960c10106194afe0fd80e2a57b092414252bb84920a0a95cc0d501ae)) (q (ReplayFast.packedGroup 6 0x4a7a80cc8290d11403e3798fc983ba076c02a80b69f8b46049844f8d892613024dbc5e3136d3e1e375848d097d3e161cf866d01620bd27c1c42d086a00e27bec01f25953dee13482d29ebb0eac1ea4f5580b202ea7a6c09501264c6a79bc8111e6720a434248ed873623b2795c25d0bf53ca6409882a9e4f0a4484b49bb8e061b824dbc6450c1122764a3812b1139240e134860091f30254048856891ef0bec3f148e98aa21b8a43fc8e927f621fc47b857f13ad23de47493fb10fe23dc4428581136d23de47493fb0afe21fa472c4ff0ba922468a086fa910b025404788e490ff02540478891110a15f443f88e58cca2392474c57b27f615dc44248d18d021982436c66f0df5219e7c78f87036e3c4a04cc36f2802026443688d111d2240c43348e589fe12fa433c31b0d6e23dc43388e50a7e23e2472c8e50256261e19687a710861b42481c93d120615dc47b48d191a2199c1cd808f003a024c017828505ed234646883ef12ff0e6c4a8c6ad11db19ac37a48d1873622d6047809305ea0bbc3358f4490f320343d2486d813223b44bf900f06de50044a888d110f20e6c35b808f012600bc048829f116a1b3c4208787130e097433382f507ba0fb41548f3710da0cdc7bd81b503763ca24c3c39b011e024c98a497f86de50044a8809911da234492f496186260cb2468c93d1f8a261c12e89610252247c189832f0f4e210c468496187362326047809103bd02661b79401013223244a8493d873a023c0488fc891a344f42a0897e919322d435b891f04ca22fe1899216915f0ed48a2486d811e02447938f368133403c1628095003a024c01788c907da0264436893d20324c24141486d8126024480e4099a7f608dc04c43e9858e3d7204cc3e907e20f7c1f6802f053e0b1404a801d012609fc43688bf01320dd498488af20ad22fe2bd896081330b1400e802f04fe023c0498f7d115e1ab437a8669117e02647a78f2b066e3d52464d3fb11a23ccc16280d11f060c347a0809501264c2406d88c913761994501d31d0cb926ee43f818f137523262b988c914053d0606d80d9012a02442d185689e670b1400e802f1e66412c49e827f20313cce16280d101260244186901c927b023c04882c71e6521b6162801d005e09fc14f809310e62184436826520323df41ba905691a30dbca0093fb11a221cc430886d0d6e0994495d21524512346162801d005e3d3413f83e707b24fec04a809324be3d0479b837526124064457c8af04ca09cc46848af915e09a449e48bf917e09944954f4d8e0a0b1406c80d1061a0f3c1fd4f4181263e147a081b703763e327a0cf85011e024c78781b51e8123260478573111a232404c82691e99412e1628f889f9308c40ee4f7da0a63f2419b904a9ef73dec78281b71ef950069fd889d0afe279280cc09120314fee1ce808f012208a40ee4fc5873a023c049809105de0fb40ee4f83803a00bc13f4f279f060cdc7bd8fc5037e3c9a807c0d9005a055230dc61b0d513e0e0478091201e3e0c0df8f2ea0234d7c17b4f85811e024c0488f31202206fc7c2501585ea03441874f45803a00bc1424f37811e02447a28f369f231adca004f45a7f63e440dd8f449e6f3cdc80a540186761b44391c7231085497e016801d0271207e01e807924be207a9ffc22907f14ff611581dc9f1303441864f379f1206fc79b53fb836a06dc78a53f984a20a829fbd1d702854fd602c80b684b3095c12c86a8a7e7092415053f180d208fc38453ef89a6101c30a8442a7db185422053eb82221d4a9f4c30103ee09ba13bc2a7047e09da9f3c0ef20b94f9602a93e381ee0b6405b53e184060e240d453df8d721bea9eec10127b707f407153d982024f5e0ff80e2a7ab0b549e9c24b0585212e4258838a7a318048a8d1510d9d4f3e250849f1e2d4f363908840a6b34d6421e53cb8cc2199424d53c9820603d478e536389924d8c22053c7807a4f16250809ca7871d6439c809c832707b40888192a5c7012c97153c18cca196a9dfc5230a891d36291874d00f14ef608581111e0d1d363a68130a7771c34394475380ce1d4a9dcc05f0c0a0a129dbc05f00714ed62f693a78d921aa29cac307073619b405482f4a723080408e8154a3eb079c8fa8148a71b080c1c483c6a70b0e24161538387460abc1c5538187960e1c99242e985d24de607b80b6a6eb46443e25371877e0c741c5521181620782515c54f0ba1284e50983fe944f19c43424a1b8aa21b9a509d3210ba928162ec85fa938719c437d480f8c32202c40749ab8bb248424c7c5510ba1250638186f490b726ac42d8a2712821aac4c789c30de9263e33293849283022404583991282263c18a837d0f6e1e6c9c149f981f2141a4efc70306de1b8a4e1c701271917fe34785fe92d303e405b490b8dbe1a743054897841e174242dc85b10764e5242dd38d270a277c3328571140a124c42d841f274d216e42d8a1b14561ac40448571140a27e429f86cd107245043d98811011617e42bf85d70d1e225c32c837d0cde263c4b486fa90b74e5441d87970f664de450993811386198c356885b0dea242c4d5c8970afe277a485d37126e9216e515808901161c144d593b31216216c4c7937b874e0dea42dc85b010a0224043808b27220afc44b93090aea4dea9d9c08701160b3a9d8c0b10342077a9d6c6b10bca) (q (ReplayFast.packedGroup 6 0x5406044808b26dd53fe13982d0a9fb04a419854fb8462174aa7cc31d06bd53de13685faa9eb22b433386630cca53d4471893b12521e64134881329ee1802a7ac087011653d2a7bc421125d53d6333866311c624ec13482cca9e709a450254f18a4604caa77c033003e0a1239fc73f000600449ac52a781ea4a9aa76c33f054553ae12482a2a9d3126c98454e78bca198c30554e5819a11029e5d3cb0cb5538e34493cd0da553868eb8078a43f014c90f5313a6260622a6fc0f9017150be7e3942ea80b090ca0254dd80b604e2557c5710afe15f455754db8d7e1ad435d8e30a9b3041408085cea9af1b242f18636a9ab3cdc3005417824a505aa69c06d01e63f0214ac23f06020a529abc0f326ad534616a8605299f092c14147258d621c92a66c405093e1212a65c3cf079a0e541c854c9824a158c0d854c78c4a0a92a62c4e50ac21682a61c6650be2124432c4a5da9865314526826d14b95316132826914e1530e5188a4504e628ca1adc09500de0d6c1a982550d52106c01c54c1857e0bc240cc6710df621443d6881906721a3c30c480f8bb22814338880ea97f1a7434b86a3297b0954150525f80b202ca4eac6b30bb2497c36749cba97a27542a089caa97b150c29f89eca84f1854a1354bb839202d2392c7250df152660229498a9731de414b54b783820862a5ad1af0da552ce8e68296a96315840d5530f81d24c3aa57c8c110ba04ac45554ad8a361aa2a55d2650da552a609589caa94f07d4a52c5370289528e07394a183e651aa0eac1d50de9527e2dd8180a93706fca4d549d8116090c386549b81d20272a4cc1bf26213f8602280e91fc1525e2f18608a92b210436947bf8b1e1efc3ae54938fb252463f28486a91f511c99cc3ef2671185e3388616a91b19c41d593dea9171ad43685489a36a1b3aa43c53713d952161218286a90709cc198948190f218023bbc2fb0eed49de1539276a8ff009c00d8138a287468c358867722861be2a3ec84b234551ee3648370a42b48544b0547981a60c32a3bc1a1063a0e32a3ac26d126d51ce1539068848f20ec8d88960848b091c1228692a8e31f74902917904de00340a2546f8bc6182a38ec0890e3951b62ec85f8a8d70c0494a463fa3620cc231dc63f0d3a18ea7f0c1bf1fc151a61358142a8cf1ac437c546189261962a2dc66d0162130aa24c3a7236d4fae2038484a70307b49f553658f4220ea921d2430da54c1e13986009fc3027498381309f8f005c00393649dff0e64a2443358aa60cd250cc577125926ee7f088c0870b1b1c1b589ba866b516419a807100da006c0148eff214650d4153907328be44da19ad46100e601c403783350e0646b41b79459212a1b8c87c8fef0d8a519a19ac3350d8e0374038806f00da0db40c3835d06c645ac1e5838527010cd619a84f100e601b400d80291f8e11f43248647050a516c50c826d01a60c3c039806f20b63f2ca33c53128b94bee18992faa8c746c43e183d69f8f0cd403980711f8e518ca2c90a0a8c713c4039806d08fa1924a3189370a7a24c2a31c01b00520a14069830f00e201bc7e7904d0a62518a9adc40326b53f1e19a84f10d96034c039807100da006c014847d0c920a141878ecf28ce1324038806f01de51a47e385310a8e1f3c3ed546980e201bc0208fcf00f214c439687cf0a8d519e039807120fd0cd6a2c8334a8cb09b4826546384da27caa30c8cb118214f44624a1992c60a4450c545b922e0a4449f5133854e3b82890ca05213721e4195500187460d9a7f0c9dd0522255a19ad45b06de154c19a9133267e436a19ac06f066a400484d806f267e3f82869c7730845426e1b7945a9df3257c508829111950cd6a2d836f00e60cd4298912100e64cfc8694ec980e601bc0368eff1d9214c477e4335a8b6037484d833506de0db41e68ef912b50cd6a2d836f00de27f4a2d80dd133e0cd41b683cd12b60eac7fb4335933e516c84d836d118a256c49882a7066e0cd497d509b93fa0374038836f06da267c1e6895b0756426aa2fc6490509516e2a9945900de01cc0389107220243e47f790950a62516c36286c728bb27dc4ad82911189516e3718703267e42f2a2cc0df01ba168a77cc06f00da3b2419b8ef8a21f43e430a910ea8af285ca2ac57713cd514e03980710d8a17ac31e54518ce21be277dc2a71df5513e1d591a5289b0f4ca25c7c910a948461cf9210a89306840ed544781a60c3aa22c39507f5510e4d294418aee266aa1fc2a720a950f64f68577139550ee4af94398aee255aa1bc07300e250caa1ac8cb0aee2302a19c5e30c79404637890108fb71cb43ee87daa863195432b8636a85f01ec14b542d824604640ed542b872e0e32a14c23f284f0c0c14b5425887e033414b54238bd61982a10c62b27e5507e33f85eb0c6d507616d830ca83712cca0cc40d0935505e2af81b0a82b095414f541387321bd2a08c55b032d503e03381f50e8d503607a81c90165502e20d86a8a813034c068840d00ba00e2a03c56122c1501617d829aa807017421c5401824205529fdc39f03ba078408b81b0a6e30e549b8531b80de01b496ec23703014b2e03882a1005e038a92fc83b102217e290bc3950de945f6382917ca36711ec96e847ea3031a3c1975053a0a620342fd868b0d1e1b3c8d9832ea0a71e94420832f20971a34367501d83fa) (ReplayFast.packedGroup 6 0x599e1328b94accb09cc98382d10f3a205ab31c57715f159862bb856f1bad4ab69568688acbf1a24b2ed64d07a5596e7948688acb34dd4196565785221862b2ac15b02c2076aab4c4f92ad1594e136965186264482b27c4150895593639087c6ac9719c4b0453cda79a1a22b24d1d10fb1321664285770ade31ba642cc710ae232128b8c55306de45c2b23d6312c8b01640ef564384ca2e2ab20cf830c1158fe2b7963d8aee3772b1dc3cd071958e601980370a354dde0bd9376ac6f37942be8dbcac6b15dc2bc8c5e98c731c42be8c62ac6758cc2bb85791b4558ce6f1857d1b75375642088150c31369e29f8da69b5b36b46ea563183b6077c07a80b69bab37542bc856f1b354e9e35685e3274d58be217860caa5319a40569528ac5b1af437d48198d7a2062b15c3130d6e0ce2b14c5772c5135f62bb85711af9009604880252c3d58a62b88e10ac4f586c1c556258ade376ab11c6b10d6e1acc68156218af215bc630561f871a0e3c049961aac3b0244049838eac370c8c1928038ac330c0493b56178262474c10c51fd80ce47f2b0ac6430dc9584ea2686faab8f0efcae3561184ca0caab07c6710d05555e3349556ac1b1ab43349412ac1755841d5944c9bab37542b98d9cac131c7c8d15607a2ea09fab02c097059d5536aa68798ac070b2c3cd87c707a558062a9916eabff1e5c16555fd84ca5632afcc2730d6257e2afdc27325f5414e0949052abf3468cafbd15310761a3c3d0509b8d1a426aafac055016537ce2c38df29b5f15e42b78daeabe70db4a7c55f184e609b457f55ef8d9217bc35455ed84e609b458255eb8b16161c6ff55e998c615cc64255e18d461a7caf04b0384da2c0aaf3cdb70ae638326fcc6b11bf157961398afc9bf31ad46fc55e38d661ad470455e1853a1902aefc0e103555776352838aabb704a44b055d984ca2e32aebd5d7156e15e456f55d78b0215ec6dd55d584263d72ae9d5d318c6160453755d38af215ec53355d19bb215cc6d055cf9bba15cc6d255cd8d560c7436386a8ab974644ac655c999ae15bc66c55c786d253e2ae2cbf70ade2fe2ae1d5c30ade15d455f55c39baa15ec55e55c1a35e1b3aadfc31d072556f613995bb87564bea288c5111ba156e613692faab6f142c6fb4af584e609b457a4ad38afe2b4aadac5710afa36baad9c5710afa3182569c5710aee2b4a6dac5710afa36d26fdc58b1bf556c62b88577190936b62b8857d0aee36b2ad7c5710aee384a700c53f1c0156b607a80b2ab573c6429b8f20ab5309945b855a784da2c1a541c5771505202e4058838a6ff083c9bf55a58bb21acc8a955a386261b0434955a18a8632429cbc60f0c1610dc9cb559f87460f4aacec26d15f1558eab18ddeab3721e419855998a8231b2acbc5630d515656198832b0a4a17fa9b2d3652279561e1cc81a12b0d564e10783d6ab231acc367558f84e65636189832aaa0b0e64a82540b8832502aac5c3951281562629f85431bf5561e2b386990de956161ca831d077e0e32ac1c69f0acd2ac65589583155a15e455f55838af616046ce4ab18afa15dc2bf8ab0ab03015c05a557f958a16046d1557d9aaa160454f4abb8a822aeaabdc3132af136662a08d9898f714fc63d557984ba0caaabbc26d140949869308854959714fc5655575a2fe0e2c10181aaaae70dc40bf536586264d92ab8c0e1079937ce2c48df2aadf0e6c4a0556d83164dbaab5c56f1ad155a628080e2aacf0e8c37e55658d561c0437a5265a4ca1b42ab1c5411b99558635e83ab0df5557e094818b03bd55760cc81dca33b467497f5195874e468c8ca92feaab75144a96d52d10a155668cf86faaaaf10c44db555586c2554e100811d035555460958330a92f190ca4b54518d725142aa7c3c506c155368c88330aa971e7c19555498c7e20eaaa2c12b2a89551e02f8284aa8b084caa0554382565506a318960aa7f008c142553d84da414a989d313030d54ee18382f892831aac4a05539a6de4674914484b90961b42a9bc3a71a9554d627f854d0b9954ce3238638aa6310c4306552f80be130a8dac43309853ed629f8fb4848f091c89e4fb5862604ac8da913c9f6310dc13e860c9f573eac7da86f71f6154b641e91a2aa3f1af41d5951ea7bf19c49ef552b83f2038aa94c4370985549e41d91a2a3eb019c8fa552586d20d727c7cfaf1f1e16c47d85523830611a40bf5521822e04e2a8fc291103154760fc823aaa37092c1425519876a4894a88d24b0df539aea8885ad0b7239aaa8bc671115d545635886b71871544e2a1853d1901544673485b11d654d36074934ca75b19949d6524983d64922a78c04b29e152660749498a0231bbc80846178d72185a3edc0ef0fb54fa603493e8aa1f03b410c536381de4d8a0a5c1f50295105e27584168e1703bc38554d3811e534aa60c66729815276034949ca82307c4a08498f8456263a13bc04104ed4fb626b93eca5fb03ac97e5361808a4d829d8c39927614cde075933685670bf4159550d899e211a2cac1f70b2920fe035883e906f00f441b54ed84a653b2a68c05f29a1533626394cca98b0814a62550b840a52c2a4dc045293554261d591a4a97f082c1e644b981f212e2419c06710654e7e331939ea82f0814a0b461f8c3e52fa9a8c20526a150be30a942eaa0f06842b455058342540e2b386a70721)))) (q (q (ReplayFast.packedGroup 6 0x263a9b0c0e926c15d563359754aeef1b1c380836d11d11c560338714a68703e49a1547180ce51c2bbac523084d47c630a91f1284d5dce0f39300a6b3010c03c48258fb645e44128015000a4d62bb8d46324615dbe18380e2a79b4f34367576d825648c2bb5c66f0d055da60819222a7134e243675659acb25cbabb3c587234954ee052953aaecb0e9cb095763811e02542605761812202542b55751862a0e9c3d153258d3e1a8409340258732024404980d9264a0092b10c0f3016d57a6b1095e89ab35d446ac857d1acd5d7e3b08728aebb18cc354575b873a08c40f0575984160f2ababc6c90c795d562f4827b0c155cc6b988d96aea742241538ee6ad9f00e40ce961ea0034004ae054dba9b65b3aaacc3a72ab248a244bc583112e0f52ad9d5b318de15cc62f57518ae215cc6aa5741862a5d021bdc18b06f55cb6132972cae9f15f4587574dae9a34e42b98d1aae9b15bc2bc8d18ae970abc97f57498122024c1c8570b8dda0782b1bd70b2c6d57ae04a95eaae8f082c1c657458aee2ddaba1c3ab074e2ed2ba0c3a706f15cfe59c857d16752f7e5ed857717bd5cf62bb85791aa95cee0698308ae730e9461c56d5833e5b52b9bc3a322895c6e2f2860b2e365cd602f8608a5fb011c97e536d80664db2af5c40d00714c0608581448833106424d4e118bca4c026fbd5eb1bee162470847a38f460caab99c1c9039a06229d4c6bd27514e0629b9380ae63354c1d28d04ae5f0e9c1ea572d87a64dd491455b7891e12f2288c5112b6e376ab95c19b0acd5ca630a935aae1f1b24b8a86a8addf5bbcb875727807e01e2b92cb3516920e945ad572384ca54e293ccb3724f22c8ab90c265055158fe1329228ab5f58fcad7571f86c60484354571dae2a0d7ab8dc5e50cbe499c3055715863e5c52b6ec0712db94a0602c9280ae3308240c35717829e0602980d3010cb55c561908038ae2741fc29b8fceae233b6c29b8ec6966f0eac1da8b36ae1f34541da8cc2ae1b424c83582a71dd95c2e2bb97098af2369210ec19b043a076ab83ca17141616144fe570592ee261429e897cae07279c29e89fcae0307840ef821d03615bfe2c1952c841b087410656fd9a6248a463c56fb816212fab7cc6a706bd5bde1d383ab19515bd611585ceaddb5584b7686faade70e9c1bb46d58dae1b540aa8184a87f41e4a1f8ed48e7f01ac39f56f19a120ed465b56ef87565bb61d38cb2add7066c2b556e9874e0ddc92586feadcf34942c58d26adcb1eb442841198232046c35456978d625a5ab71c6430d8a18f2b70c1fd07955b7e91483a723395b061d58c28a86f26142c4897ca33f467cab053018cce1794b6f860b04f6182402f865f081a4c042738095073e1ab4b7196c10dea1c1cb7085e50d5a1b14a1b86a900720464a16812303be159c0ff9284adc710342738095073e126ca0d8f85061e034c08080392422045c0ee56e18bca5b5e33396cbad6e197ab5ac3a727bd4c062f286670cbe139c04a95032d6a09ec13e96cb26025b7c304840d09365adc36494372dad5b7e33385e50cbe139cb5a8605136e1a02b6ec06f01ba0f2c1ae56d7873e4e1c01c96d7033e5b6e05281dcadb320b43d253fba70e038c05293faadaf038c0cd859900725b5628c8566ada70e9c58556d18c7e20a2af1c6cf2346578ab67c6b31c115b3609a81daad9702c47c28493061e035411793faad6b0e7c17b82f1014a0c3a980d5030792199c1cf95650bca197c0d9827b06e25ad414f9300ad930e9497d56c799a215f466f56c5961e5b0e2be8b10a6030b1484b90ad21d642fc121830105c64b147b693011de15b0627380950d3e146401c94370d015afe59396bd8afa2c92b5dcc27076a30eab5ac4e72d695ade2738680ad5f0a446125503873e0afcb5796b70342540c1c7820b26495adeb5b96af0bca199c15f865f012a0e7c0588fb11f0a124417b827b061e034c0808039033a0772a96d52d28cd5ade15f85e50cce196c32f84e70936103430496b58c8a1a02b57c5e50cce0afc32d865f012a1ab4b5896b72d6a0afc2f286670cbe196c27396ad2d5e1a8404a8fb10922586c34096b98c8a50dab5bd6ad073e0684a81838f28b24c7ab5ac6ad2d6236b2b59c199071d5ac6333917cad5f02541cf917f071606640d080e30056126cb0683e51f095ab61cf80a5060e0bd2ae7cdb52b9d5aae00d802b00da01cc21c8476ad5313c410785d4ad4f0eac8a25481a9020caab52c1a10ad55a8e06a83cc999315c42be8cc8ad431ad4ae0569f8d9218e2b4ec3ab07a55a6e13482caab3b09ccace569984565a3ab4bc6bb0d7a33a2b4ad44b0df55a4e36287010a9a5a4632386dead1f1c042a688e49b6736cc2b885731b4536ce6ed857d1b655a3627f92b68a231434288568b8a0613ec0715689883e11ea9c1d38307a5426e84d85faad0f06841c6484b8d62212aa4ad4950bf55a162bb8b6c97eb15042a18bf4ad071a242db83d6ad030a24320567f8f2e1f0ab3ece230aee37a2920d24109ed52564069494acf715c46765679855e0b2ab3bc5711c1922464488826ab5f56bc6f2567596c215cc5c14c0d8ae23032b39c0ad03c1569e13995a6abcb09b4af255cb84e6572ab38c2732ca159be0c581daacdb15dc63c55a7ab4e2ecab35c56f0aee2fda8cfd19f2b1959a635d86bd18595536139954d05a1) (q (ReplayFast.packedGroup 6 0x14f419a89e08f47220403194570daa0374069806d126227ec19a85af13be0db4443899f061e256c1e691c9118a1f1418987a30f5a46141538ed69103515c36a888113f6037406989df06da0c3c1e691c9218d221e4ef836d133e47241ea488180c6162419a8ef890d33f7c29b90d090c7515c06f80dd0b46018c0388027003600a409c81b3287a162476483352ef2428c883816d208e03b44318977060249dc86d907304fe0b1417188371eed218e2c4884b1df11b5e7f790948dab218c19a89850d3e5164440856703164e6403186c7141a1b5c2d786d50d9621a4b819705244a1ecc3e1972e91031b5436b853b10eb01bc036916b28fe0602431c6d713961b5cbbc89fa8daf1b5c19a88631de91b5e36a886310d2018c06e887513f61b1c1e68a0d13fa0eac2a990e90dae446a43ac87510c62844031487580c6162436386c512de154c2c48a2900e201bc50a8a1690d3018c4d68335136216244cf48638daa510c434898510c521a6031886310d21abc36a869f0b06159c0c58881042621d4189898702520ccc10786cb00de01b4ab9487580c6160c35786d110761ecc8d888870b1225bc34f889f273221d4b6e48878d3e231c7c88886918f1a7c4fe83a7110d21d643a88dc910f221c9cc897c91031abc932486990c6018c806893090c7018c36a86af01be03743688839228247c436485a310c626a4a2889b090c71abc36888430f9221a443183d30d5e1b442bd889f10761ecc8d8807100de0e8c1ae88dd110221d634a869f273226542b392292c7e062c12e826d12264dbc510839f0cd60abca4782f090c71abc36888690af61b2441c91410d3a034c00d802910961c941d3866f0ade231c47e887510ba3f6448d886291fb1a7c9cc8956918f034c00d8029118e260447e8fd912370994184827f20c121a62bd869f129621a442583a712364e642b78932a3e3018ca1c91f100c61abc368883922825424a2a51f180c61b54a2051c9933e0eac4ad5171a1da18548724f038342282e1cc838c939f135c11f91f0910315bc50546d58daa273c03146d58daa272c440497780e201bc85183372009255ea28898c91971ecc7c84881a2e2062c06f80dd0b46232c50c80630daa1abca2a88811e060e8c1df86fd109e1ecc7c8857712ed220634f857712ae212c1da8977273222028b8c0df01ba168cac14f0380e201bca9248818af6220277ec07300da3bf430a8f02939f15dc2b789cea25b04ac4b04f91862a0de2465c8cb03ea286436a89851f2227f48969437062a1554357806f00da272c3688987107604a4085930129521ecc3aa88870ec208a40ca817f244a0da44ad512d80c63e444c2858314321b54357869f2732221c8968a0d062652a44e58986a25b01c403783bf2a49232e4658f9180c61624a2b49a580de01b4013801b1349232e36a8a191f22256c36489f713fa0da4038806f11963f427c8c9fd130a160c357869f0626272c3688f9110760ed48d894372732221ca548960a1ab0c6c19c4a199432018a84fc66f0e4941c630a87249fdf01bc19b8feea01b16244a54fd381da085c7e6c75700f13be62bb89e08dab1b5477ac9e113d715dc03146d58aa61b524c2c0632e0e16242c389ea8dab1b1c06e806d004e006c8b8836f2626261436a4a179fa6237250ac07300e2162429b852d14522374148909e942328b42c489fa941b256c2c4896e93db1ecc1bb48fd81be00ac4c088fd057e4f2a4d2c187030a2616114813892bf5584b729184926f0c54349490180824fc49a448cb80e601c40378fe906ba1854b9b48598ce23ff2031c0631195203e18d83a506711636039807100de1b24bab86a506cd018e2c68a1500c619bcb048a168c770e5c9b9458d926e1634039806f003600a419a863b0c8e2834142826d1f9a521c838463b8bc601cc03896e28b1b018c06f868080c726940318a15066a285c2c68a110ce201cc037863b141a19248069487225918ee50b858d142219c48e193df074618ec77c9475101d18ee038806f06d60d722c6c07300e2191c31d406380c62844b258a16827f3f6415f95dc80c7037c06e80d300e601c400d80290c7619145068a170bd619042d186c912be582403186f7076a26147ec830d05062404134906080c7285c03880730c76191450686b1234620e48a087a90bd627b432086c900c6257cb0486770cf221043908689107646c442c80d300de01b437e858d1dea26147ec830d2e2204fcb894fd98cce4df209fc28b054e03bc8a993d10e821a3c2ed8043067604fc3864ef592be0374039806d06e60c6c1e78339067614dc77a82a7245224da4d2c0d3061e3f6450b807100e618ec3238a15234620e48a089a50bd6257c36486409fb3034c1878859142243548e48a150d661b3c420872113963f628e4c07300de0cd450b867121ae521c7f250d59422034c1878071210e19c450b4fd99fb201cc037806d00c60a3c86a90d1216a3b6c7ee90d708da05ec2338673219e40bc86580ef03ce438602191c8a1ab18543424fd980e601c487090d50c2a42124d2c333134a0374039806f13da285c1e683ab2a12431429b8fd8aef3272c4f0853d1429570e31a82a08eff08fc3bf8294901f1ae440747db89921f6a9a9c0b126a553ee38294fa95a72b4cae14fb18cda3ec2a69c20b29a553061cb94c09f1b19947c6498f8e02) (ReplayFast.packedGroup 6 0x1bb417b57c785fa1c52be2c3952e915f0e3338f4ca2b719b48ad57c18062112aa11c0950126508ab2cc3152cb15ece047801d012600bc17797b305095efe35697bd8cd645f2bb1c66908625d8abddc31d2e915ee60498091063a45fabdbd1b12b195ece04780930cd65ecabdad1c728dd5ece1cb82f491a3036c04a809311a15ec60db8218af5f024c04892aaaf5b024c0488397071d4aae1ca838e907f20fc9559410af570c3c17753978cd24e5abd4c6690c112a5ebd48a970aee2a42bd4c57b0afe34a2bd3c0350a2e42862b590a10ac95e9655593df15515e8e6b4857b153d5e861cb82d90722080c071579f958a15dc56f579d8af615dc560579baf3615d42b88a90af372a542bf8d26af330e5cbcb82bb2c4d5e5e01c81a72c3d5e5624585970ac95e4e2f28035057e0c947ec930922fe139c0d3849aaf23024c04a9308af1f0afc1cb94c105ee03dc05a5695874e5a54b97578da7f2187c32d578b874e1e8cb97577d8d5a5df2bc4ce8708a23a22bc3c16306c11e86077935a8bff17fc3d051738ac245cabc2c0ef1d195e0e0858146af0308fc1538298aeff37a41368b74abe313942768658917f1adc45f55d9962e323c1348baa982b57c4aec8c14aee71484bb9577d85c60a02bbdc68f06555dcebb98c6d0d5a37343558f9d1ba15de61fd8370aee71ab45b58dcd04da31b2bb4c7d70ff15d7e1348ba4ae8f1ab46ef8b6f04da31c2b9bc1a12b094abe9578932ae2708c42e851cf857e4dc2758d1cf0bf139ae1818e949ccf14ec7358eb11ccd5c462d38506ae0f1f5c3e64eb18b5e16e47585705896610e2b81c4b726d55be639a809cadcb03bc9ac56e38dd208949c4c20b0ba1279635b9388919304ec0c2489d82521bc435588c9113a2792b6ec6e92cb7141411a85d4918f012c4634eab8a6214b475556578d920d9ab10c6672c2f17ac32d560784da49aaafbc6c12cad48ce9199720ab2f045ca855583874a0f4a1a7c2731f390956354864104aa0d3aab9c2bb22fd0d3e1a7829eaa1f09b47ce54ed8cd6182aa5cc4ed27b152a6b2d8600a91f124ca834723876a1adc86a87232345522e27684e526b9521e1029746a1ab0a4486a547f9dc642141539062a01707b40f8900a97c72f9c9ef8be2a8eb132426690d6a8b31bcc0ee5457806e00bc01480210732589aa2ac24926d1513608581e72c2d2f46027962095e72f445cf826d15e5510e1da831b06ed50deacb8390a0271adc3674f35a86e404c79a460f8cd2183aa20c6710d72461aa1ec0932ed150e637881daa86f06fc79a542f891e10729f8c69f2df14e4e6ca8d13076a33029bec24906aa0a7a9b9c4d7285d4d262989772a66b07a40788748a5eb1b04148880ea5df44ec1d2922c9e87512c7ae4f359e8606d479a50138376404a7c9cf931e4606dc7c55017837e06ec80b52e5972e2c741398b04a58709941348c98973b2e746198265177d2e76136826917394aa60299606a427010403c51f7822205128f8c1110329477e1ce81dca39313942b09418a2d7080c1c481aca24b15540d5425984b20b0a883c3010fc5436e20384cf087d428e01e807886f30c6c1bc50a1840a06a284fc35506920fd27eac2fb1fa9426e0f392a902851f5611f82968e7b1f5439e507380a60a1413f866b0c1141c61cf86672ac9418638085d4a08f03c497a50438bc6190c305502b84a20a7a806c4e30826112a802d44d27bd3fe694786809103198c4404fef89b219f27ead49d2971144e8f9870f0a264c027dcc4930ad53e767ce868b21353e76afb86ce9f032fb42bb8be89eef0abc32e480789ca126a2c7c58f032a1d844034f298cca250277ec6831e5217e277cc22307860fd2769c81510a53b2624c856494534f7c9098a0494330da411483f4942f153cb7a4a1580be57aa4fcc4b113f12846380854d0dbd28361cc838d0d36277e3329412939707e4048810323ed261e0fc81a8930b07f48ef4981807e04340da80ed032a5d7c03c434ba9da112cb27803706960a8a4bec1f50a5a4c024bbc4d5262d255e2648531262d24ce26784070879246e2519334920316bc0f5950e91fb0474a85474d807e1d32465c1f525c9231e201889f8a46108a443c0f909b612c405a8023093522062f2865a8f47232c3e146d7a1260cdc8744613854e240229ac26d2241091650c86d5048a1e8ca1e80630a6a515429d85890e4a19bc44045358a6a1b5412287a3287a1b5c29d80df01ba168c031817502f6515c2c4909f00e201bc03685890e4a221c7ea902b1da6184c7ce488780e601bc30a8efd20863fe47dc861381da20cc01f94e08a6b1b5412287a3287a14ec031948b1072450435a80df01ba168c039806f0626515c2c4922b0e4a19bc4408535066e18547fc453580e601c403790a11faa184c29a869291031ad42bb807300e223044ee86410bc6175c96189d88daf14ec031948b1072450406f80dd0b46220436b9456910314ec03180df01ba168ca2b948b10724504039807100de1624915872521f242541d1866f20e20d744b385eb0c811b5e03885890dae48aa431c5eb1fb11e8e0318ef90aa60916037806d10c6061443180df01ba168c031807300e201bca2b87a30d6222049c98839228250f42c4922b224a428c8028f8112ee0c0429a9071021607cc0a1824525dd22064e587a380c6515c44087a30b12))) (q (ReplayFast.packedGroup 6 0xbf48bc8f15028a080c9de43e7853e40ac124933f23760f9c98a581d9e264b34788434b83c63aecc3793f327f20a9478598611e1e0cccc0e8f2501160bfc7888f051e2661b41a1933f06963c74784983f01de07e49de8714b0df3c8c75d806503c6035430886250c5618a47928f1909ae61bc7828207040207ec78a8f071e120c1404480ed26b61d0478b920b30e261ce14f902b047a3c3c15982c5061a3c42c38c0dd01b238ec14e981d06a6054c9db8f0ab0df0354788830f30db3c4c78883ed07ba0d2c784586ba2f60522c34d8410541618679198611e21164e29589770b26619e3ff87dcb0cb135c2668f1908aa3c72c31c53708815086199902b1e1e0bfc045829f04923c2c15281e31e265084c0a817d1e323c7c26b85312fb603c478e84711e45508675d884d1e46135c3158f1886973c8c75d80ed1e2a078c032834b0666471c81582a51e163c3c31586251e323c9426b98270e56484a1a5cf231d7603b478a80e11c764ee47888f1330c23c94a108f190c560d2ac30c0d50c4a0c3418793f907364c52a10c1e3060a135ca1085371e42081478393bd30bf022438a5421a8e247d404580111e1e110c30893f8a7733c8c75d80ed049250849f98f190c22189479284d726b64ee478b585b85aa0c32a65c333053d04f61288f0f011609247858f0530b614dc790820b047a1844c2f94cb1e3604f4c12d8251e39532e14e825104a6082c95c856129954f2e2ae93cab0bf3c2c78285311e3e14dc790823d005e00a407184df09ca3c7478d813d30bb5ffc75d413d880e01ac020928b0e161f6409e870cb0b7094478782491e1600dc017802905fe3c94c2c931f1e4214dc78c86352fc1616617f8f251e226104a355857840e0552964d2c9205561561828f111e4a0414270929ab0a740ac78758518a62050c78f81e702f63c22964c0fd25923c4ac27d3f3054a6074785584d86a61aa420881210a35612e2638405090d6126203843ea5e307cc0338337001e09bc90e877b00260a6a007c00d001e4bc23eac2a70fa9611e0f381e9308b3c141aa8f14b083189479151d5a3aa01daa35c1051e3a60fc07280fd1d76041478e81011e1251ac78698451e326104150584582023c2407e8ebb03ce022c03281051e3a0394412853724263c8439387e305fe610e9868f24b08300dc06b844ab07f131c264983d9e36403478c546b8116079c17d82a724ee2134a35833309963c4c78a8f2130770f74a5f58178a6e605a975c20b0caa4baac1ccf1323d63c2a8edc015002e05148ed8296b06f025478d8f2308e23c7422f87f11e3160d63088680b06701b407e80e2b0633c24b8e833300ca01d4072818906920da41a28f0d1e2a0c040f487e324ee022c785982f9e1e60b616a830ab05706cc0d4582781160bf4137571dae3a6084c13982982c23c4ac11d4b91e2160860b48f12a54b0bec78892a51e1d5c76b8e98231e395c760b2806f0992131c2668f191e363c9404a8413201a6084364863501025c72c13c4c51c7606241a6834130463c7479184c9099a3c6479286232c9d608ec119825820a3c42c11c15100de608c78c84571e45608e26284cf250f4a1c78d5821812a132c2668f211e4a020c98f581d854e3c4c1a48f0ca76f10449db51fb86923c123f8cf1101e2101c263806d01fa11ac9e7981d1e421fc40f481e703ca3c547828f0702ce024478f931f26323c943f79205087e18549c883551e191fc623593cf01fa600407884c70b724c643f8876f23f6086ac0ec46b279e03c426385b109ee1fbc902981cb03f035c340581d926614dc2958f0502ce3c7ac0dc25104920e5c98a581987ba3c4ac0bc1551e09605622f8f22b0270fb4789581181de01dac07c1771e2560361a48f12b0170d0c7895809a3d23c1aa42c08b2909601e19998059e1e4e3478358038c2a135c902877b087e005ca1358019e3e5ffe0be8f12a52b4a5478257fd87320782bfdd7f71e255fe69fc8f0eafef058478481e527223c1abfac1651e254e969d28f90afe70b8c940461b8c42186a9bac39f014a078279ac3d326ea5842433cf3510cd54de5bb83a716754e4ea9b8d8e9aa34e4c6a883a51a055fc667f8d91074a3532688d7f1197e0ed468857f187560e9c65757efa7260eac1d38cb0afab5d0c5db8bc7076a2f9aba1d743178a0e945eb5731adde5cc27deccbd076a343a738c3972fa9394e7298fbd09463c72729c4a7093e3c6a722ce731ca639c4bf28e44ab8713acae157ed8d5a4af2ae1d5c30c6a00dc22557eb83ce14c40a457e982161c52be3c08b2f8d5f9e0e997deafcb14c4bb957e380be10e240fc0e7103d5f7e02a8138ae0b0164356840d2e095d1ebb98e238d56388cba3853d0a8231daba3ce230d565f7cba34e238d5a1aacbf197470a7e388c1368b90afc71ab4355853d0a825dfa72ec5310a563972755c52d2ee5392e72c8ea91c963aacbb957e189d6112abefc53f19255f769fc93f305ed5f6e3a994712fb3005421e57d7a0da425c1538ef0afab45fc101838aafa70e9c1d58cacafa315dc2bd8a3c8b4316847a080e2af9f338469883a51ae134de69b8ceb074a35ea4f8cb0d15ea2d524ebc57f0b0236824bdc44d0c1125d64bd857d12e927364e6853f0a8627c24e6c9cd0a82275abe6c095012602441c997cb8d4e15aa7a1cf432a115f2604780930dd6) (q (ReplayFast.packedGroup 6 0x184430a8f0d27e64a6c30f8f0b00c24fe415282a11e1e00cc01b946b27960d6c782484589920e4c9ad48039e323c5c06384e530663aec2648393261a18449ad47ed81da01e215bc2b703ee07ac78a8f090c53606491f42b78726135c03582ff0116033c3f1874922f21c9c3f08629056e185478693f3054a3c2c199804100ee613c78285372fb2232a15bc08b05fe135c03583930e921f843f18727056d18a603583930e921f843f187270c220ade941882284ab0e4c035980f08d63c2478b81eb240d064618682c50cde187c264843b1c76139414a8f1b25161f643ef920b0fca20243f6862910063c3c17f950d0e1619f415b8373076e064478a8f07282e0952401c2c509ca3c6c94587d924161fb416d948a8fdb4fe415083bd9e1e08f41a5c2ff05690a5630882531e1a0a94187830d07365f74335864b06d63c4a129c6110c2a610a0a9d4710879031e14a8f1d07260d2c78c81531e1a031c2658f210412082c1028f051e2a3c1c19b82531d7647a48bc8f230e5a0ff2129c34b1e3221140a98f0d052a3c7406384cb1e42082c78a82091e0a0cdc0ff8f09040a4ef41c985b923ae426a063c2951e3a0e4c0f183bd1e12031c78a82070406082c78293bd1e4216c41298f1f0a5a49240a2875d100615fc2a242538fda6172063c2951e3a0e4c12987ed1d76031c1de8f0902a63c3403481e30602033c3b78e531e0a082479085b10436475e06a83d1061e3c42729c1531e1a01a414a8f1d0726031c0f1830104de1dec19b829b00261c52063c2951e3a0e4c1a58f1902a63c3404480c71e0e080410182051e0a3c5479092f10a5a211622e8f1e8fdb0a5478e839302a63c343f6808900060034783820104063c1478a94e126951fb679183bd1e120a5478e839306963c640a98f0d0fda3c942288f17108a0c0417d8f151e1e082c32a8f2126b2394c2d89304908b0d2c78c84511e2e0a5478e839302a63c3403481e321c11fb614a8f1d07260d2c78c81531e1a01a40f1830304de1cac1fed35908a23c5a1dec2951e3a0e4c0a98f0d03c607ec0fc81fd07fa3c121c9c0ef01e20e4a129c61106963c6414a8f1d04a63aecc078f0908a6117478b8f1f0b720d2c78c900d052a3c7478d8e53080a13dc149d4910fd9094e1de81531e1a0c04149828f1e2a475c12943bd86963c641de8f1708a23c8a1dec1531e1a01a40f1804326b247bc393829104d61f8c044800d1e0e050c1008f0486970a5478e81531e1a01a40f180e109920d2c7828207040208240fd8f151e0e3c847848301011203c41379205077a14ac78f88451e4a60d421f84031e46119c78b4845852a3c744228ebb02a63c34034834b1e0a07ec78480f109920804783808903c6081c78a830104de1cac902861522cb01e4004843e877b054c786834b1e0a081c78a830103c608047838089052a3c740fd8f0901e201a4264826f240a03841de4845852a3c74264834b1e0a0804783808903c6054c786806903f63c2407882071e2a0c04137920504123c8407097ff1e3e14ac1dec44127da4fda1a5c2951e3a13240a98f0d03c60ef478480f1069614dc790820b040a0ff678a8f07277a0c0419b985e86970a5478e83bd1e12132407888251d760d2cc0043bd852a3c7426481531e1a603c0fc81ff03fa3aec7838f211e2a03bc29b884486970a5478e84c902a63c34298834b1e12603c0fc81fd1d763c1c78a80ef10890d2e29882951e3a132407885b906961d743f9880309ee15f42a24295852a3c8a1a5c1531e1a5fac1a59164852b0a542388eba852b0a5478a8f13268a3c4214acf2302a63c340f18301052a3c14100820903f63c1c7908f09011203b478883fd24ba1da41de525d82a63c3403481e30fc6135433dc4571e310ff61e8933e877b086c2d7846d1e3d0a560a98f0d066e078c14a925d02923c1c1028f210a5a14dc78f84551e310a560a98f0d066e0c040f180e10eb645e41fe91cd052a0a9c7858f111e264d1c99f916705aa0f447848f0f077a03b40458243280a19ec9fbc6110d023c9214ac1531e1a0cdc14a91cb1e163c3c78893b985aa4d1a8ebd1d700fd4a5632a8f0ea3df054c786806903c647bc0448f070402080c94a53158bd6195431c5295a52a3c528b2c3371e292cf632a8f1a87273c24c078eba8697078c103820304163c149de94a51e41094e103820330123c120a9c39302a63aecc06825282a7054c1c981fb1e1203b41008f07040e3c541a580d500ee1c9c3c59873301a0e4a0a9c39301ba036471d804100863c2c78b824905420a7c364835302a64eda1f3c62b05410e4e1c98b3d1e0a083c1f38180967b03547848f1322ca3c421f3c3e71e4a61a4124986087cf3aecc3283e700824ee478543e78696508407681e307ce01dc00693f687cf01941a581e301da50848ff91ef1e0e0c141018f1487276074129c34b053e40ac12998151e1e3c6498a8f051e2605f478f853107ce082c1028f151e0e0e4c1ba8b3c87cf0d2c815829f04a6605478c93151e0a3c4c0be8f1f0a62603c7848f210b5e2de42e783e71e214c567878207040208240b38f151e0e0e4c7908f1f06ea14ac59e434ba62a3c14bfa834aa62b4c54c0e834ab07f1d743f08440a62b0d2cc0a834b301e3c248158f0f01160a9430881e31e323c4c788817d1e3e14c41f38f1d01e2132422097db0fba) (ReplayFast.packedGroup 6 0x65e0078f0d0066065c108814b8296184415042119e2a0ff478c8109019e3c140cb81f50a6e0d6490e87591e4a1bdc4ff4197801e0844786400f819e3c14007833709a63c52007c3fd1e32065c7928615019e3c140fa853706b204240a5800f2439134e2698f091e220ff478c867d1e0e033c782835902120ccc78983dd271a3c3c045876301da4b1475d476383ea14dc3a944d39e220ff478c81971e4a18540678f050ec60e4c0a58f1d066e134c78a476387fa3c640cb8f250c2a3c440678f050a6e0d64314d2f10c523c520cbc0cf1e0a07d41fe8f190a6e0d6408481970ea61d66045808d167a3c3a33ecf110cfa3c943b18f0d019e3c140f6808907fa3c641ac8109004e00b406381970eb2038c0828f1d09923c4c9c087151e420ccc19b983b1e291d6633e8f25019e3c140f6808907fa3c640338359098a139c27687491e363c843f084070a6e10f233ec3fd1e321d8c7868615019e3c140848027005a031c3f4867d01ca0e4c0a580e31e3a3c4419b84df09b63c547898f211e360f7496d883e8cfb3c440678f050ec63c3433e8f13066e3c543f480c70eb119f61fe867d1e311fa61fe8f1909ae1d8c7868615019e3c140f6808906b20424199871502970ff478c80cf1e0a0424013802d018e03941c980e31e3a137c26d8f2102963c6a3b1c033054200cc3b18767b0160a7a3b1c0cf03164c940198f230ec60e4c78e8f11053e11c499f832106c23aec1f680ed1e111d8e791862504220ff478c8f250cfb135c0678f05011207b408483590e290ff60678f0507fa19f47868f13066e3c5419980c71e221d661ee83cc8cfb08441fec3fd09d23c840678f05098a07d426e8f1d072604241ac84e31e36023438a461b80f2001e003829a87fb605475d867d22f21cb41fe8f110186186a1fec3fd1e4519f633e80cb0c363c4233ec0cf1e0a04240a1461b819e3c141ac8109004e00b406380e3306603940808ebb1e12079c0a1871522f2000c3968078842300cca6540cf805a009c063821101c6033c78a8f111e260d141ee96a28b2b0d1478944d3a68a3c4a108c0d7019e3c547889819061d033e3b18f0d00d20474783808906b207bc06781970422131427584ed09ce1d2478c8f211e361fa42ad88468423033c090811f1c76084430d8f22843715542d242118d02033a0cbc027005a031c072839301c6138478e40cf823a3c1c0f787631e1a0d640848027005a031c79280cf01ca0e4c0718f1d09ba137c26d8f191e423c6c30a86f70ab6065c2958f1f042220847f7421187263c7426f8f2109b63c6c2ad80c30eb21ffc0ca85910422058c7844197a7de619c2ca40cf9e4a033c08e8f0701120d640f787631e1a01a40cb87490fd21d1c404821b1e42134c30a8f191e46403422b8f1b08a23c742ad94cd1e2d134e37b83591fdd086e0cb803526163c6478987631e1a1854034811d1e0e02241ac81ef04de1cac902816522ca3aea0cbc4d709a660f2067cf250ec63c34034811d004e00b406387670d3a033c26284d9099a3c8478e91490b45033e3088f251e0e07bc1d1808906b200d400f802700661d1c06788090eb21dbc33e86f71e42065c272948b0cc21bcc333961f0585065e0f78109004e00b406380e30b4a168c2aa85a7046a065c78483a704351d9e090811f1c7617ac3544763b01a48da1acc7631e4a0d64c20835900660a823b1c35900660a7c1828f1530160d62244c62f2eb90d6678682fb1e1e0c0478a898507120d641818f25018e122479092eb0a321692244cf0d05f63c3c1818f250caa3c6c1808f15130a0e2478383731e22031c016835930663aec01393dd1e120334084855b28221d8c3b3872b0fd2122400487ec930b3c3478880c7005a0d641808f15004e038c17d8f0f00660b0c18383ca86b3009c78692a51e3a0bec7878f1106023c541818f25018204240638e3b09da3c849a583cf130a0f2c19983211e120f441ee86530b625c7c1ac909b1e094d2e1818f2509ce3c6c2758f19080e13b479082fb1e1e0c0478a80cd02120dcc1c48f070ab650443b387e909114a961818f25018e1384952530583ee5fdc1a28f14a59307d40f58f0530523c22870c06509960e4c8704293806e112c8068f1b09d23c842628f2308b6117c2288f1f1d763c5c9e785ad080a0a4c42452838cde08f430885ef25060ccc364829d0c723c3422f830305363aec8f2872708ae3c741c983fca50700cc0638154a4bb192c7915249863e5784af7520783e61cac0338393304e3c3c39387d7001a00543f183011e1a3c449648ebb27f2184431a88231e3147be0f980670726394c8eb87270e561f5c1358143001a00544f78f252b863c642648823304e1844bfc51d7872601e2729c1f300ce0e4c0018009000a01040a18f0b0eba47cc9f987e10c22208c78c86351e4a27be266830504dd21160348f0f01161c9c3f18f1310073c540f98f0503d2058478445938e524d1422b84631e2a3c6478b830108064ee47878243293a04249dc8f0f268a3c54396876f0e4e1e2c063933f268e459c1e882c51e12495c15981e906e63c1cc15821684ab16c40f58f190992095479184731e3e19c42c942558b6207ac10785831e3213242788f2308e63c7c2e7852b0b2619e44f7825486b7025406384e53066025427288031e4a3c6478b84f1018e38ec75d8479108a))))) (q (q (q (ReplayFast.packedGroup 6 0x50a418191cd05260a1a129cf1303223c741c98f1100f601cc0308f2304aa3aec03280c71e1e022c17d8777239a094c07184c509d21d1c7908293a60a503c7824253812a235430e86230cc1065ec2d8f1083233c44791845700f701847918f1900f60d64792830f08c63c5c20182551d76118c78b804309ae10fc3f08731032d01ee03d8f1900c2031c78e81911e360b6c7878093253e4a6c786835500de3c1412a8ebb05261c2c18082528527079c0f9829285b73c6403082551d763c740c88f1b25161f7c8e6830f077a3c3417d940505b61c2c19997fb1e090ef6157819100f63c8c063861f07fa19820c8cf1d03220c3a1aac0c7288e4a7a0c8c07b018e025494d8f0d1e3201840c88f2501c601bc782929505b7132412a8ebb0726019478983dd1e2a200c19b82b7b04e0a563bd94048323132412a8ebb07260184032830303220a9c7858f1307da0f747848f1503d2616c7878845304e48148b24253b0323c520c8c2551d760e4c9b940cfa056471c17b407b80f60c3426282551d76019400780c7058a0644379830f05b60b947878f0b011609041538f0d1e26459c1ee8f0903c23c5407681e9019e0bf43a3829f0f26606c159871083230c3c71d819080f7018478c82551d7638ec1298f1d00f60c3418784e71e364a2c3f087313022010478582e5032101ee78c82551d76094c78e8e3b1e4a01ec78d84e51e420adc787941d061e064699c8f1280f7131478c806104aa3aec1298f1d07263f1c03d8f25284e3c347918481032213ba129c061098a037c06d80c706b24acc26d8f25061a3c8478d82c504a63c3414a8f0b277220747874253880e134c22187d90fba482c8bc87bb06aa0ccc2ce825302923c121aac29f20560ef2129c59d04a60d541828f1489a7003c0638762852b101c4e742938ea63c52030c30f00c20c320cbc7ed032d01863b38f0d0c223c8c063867b1e3a0a5478c807300c23c3c04582fb05263c8427497c101c50a4e2288f1704aa3aec96490e080c33c8c228807304aa003c06382d5253e0184222829322ed0a563b38f0d0cf63c741c982c50c223c8c12a8ebb0c2a132414a8f251e42134c92e87751e1e195416a8f1b1e160a9c02080770e4e1f5c499852b0aa63c7a3bacf210726095475d806501160bec12198191e2a07dc3c644d39e3a132421d8393058a3c8c12a8ebb0bea1cbc785860505aa3c5c23b8f0f0806022cc0c8f1527d2481478984d308791cbe153823f0082604413c87750e5d19ee79183591e4a185433d47678c220c34187839b0cce5f723b1cf130a6e47ecc0b4759af0201048ea475387c63c2239fc05324cd095612a8f2286b73c44c2d8f0a82a70c34162834a802313240f3853102a60044bed42559e22603c784983706b60954792435b88e23c74c078f09018e605439f8f190fe23c6a12ac46b1e2e11c478e980f1e12117c78c82550fe23c841ad8f1a8e7f139cc19471183523c1a0a9c1e70a62054a33ec4c925bd16760fa81f730890f9e791829307cd033e7898f1105fa022cc2380ed066601c406383490b3a3c1478e80cf23ea5f1c9de8091258e20bcad540cf820a031c26280cf253518a6789859d86660d241a18f0523de3c522c9c5e50c190d661ac8f1089a714dc0b48f0487fb189496543599e460a2c3128f0d08e23aec30884631e2e010c7899167268a3c2478a80ed0fda0c04393859323ca1f54785428b89c21a02129c33306aa4cfc78a83d124e9065ec098f088247041491140cf812a3c6c79184cf0cf500ce26280c70b4604eca4f400f818e00b4013803507fa3c6433e8f07001e131426a84cf09923c8478d8f1d0ac2126cb4594c4801f003c0678f08801f00b401380331e4a003cc118f20819f00cc7928759001e3c840918197019e3c141ac810903ce1d4a019c00f1e42048c0cb867d1e0e0ff478c80cf1e0a0d640848027005a031c78892c71e3a00cc78481e7104a3aecc1984e51e3602343a94033801e3c847888197019e3c140198f0d02460d641fe8f190c2a18a20cbc00f1e42048c1fe8f19019e3c142988f1f00663c340078f210cfa3c1c0848027005a065c0f381411e12603c2df84d31d7608447928f1b0c2a101c9588f1d10461f748bc98511e25065e0cb80cf1e0a00cc786859d1e260ccc3888f1507fa3c640078f210cfa3c1c0338359018e1d0490582530e7e0a2c78883dd271a0f1c7878373267a495a39fc0331e1a19f47838359290a0a1c787823f07123c2c9ea8f108e23033c78280331e1a0cdc2cec0cf1e0a0d640848715032f003c790867d1e0e009c01680c7011a3c6c27285612572038a0a5c5610b4900ce0a58ebb0066607414f414b819e3c140a5800f1e42048c1ac81090066065c38881f31e2a00cc3b344d389da1ef2108c4e522e5065e0078f210cfa3c1c01a80c7011a000c78d807909ca158424d87310b3a12743f985a709ed052e0078f21024619f478383fd1e32033c78283590212009c0168033018e3c7495884df1e12038c0f380ff1d76052c2988f1f0b7616742b08f1b011a1c420a5c3fd1e320d6439f4123804e00b406380e50726038c26f8f1c801f00cc0078f0d2996003c7868197019e3c140fa83fd1e3214dc33e8f07024a048c1ac8109006638ec465875d0fc2052c90e808b011a00447878f1b08861844151865706ae1aa20a5c0330295) (ReplayFast.packedGroup 6 0xe2a915c29d04b5488e115855120c1470e33891c328a1487635d83a724a2512c37e5207aeee05528ffc5d70bf1284e382839d1426134a8fdc4ff097947d638f86cea3df04a4b3751d98ce245128ebc6b10d9e475442148918ce222428eac7c92d39474e336938aa3031764afb51738c8e58028b2c64307093b4e2ec94511da6185a870c6810cb122464488682a13719c4221478d81161e327f7d1b11fab1f0c9284fc78582096a792d59b14093c8e136959b29ed3c86a5e83629e3f090c7ea4f1da3420ce278dc3ab20093c662bd8a568b27198c2c94f178d121c843d2473d808e108c39e809c9e2b09cc40891b12ef617ea436c5d70d1621b432d4f1384aa3c463518fb895f709b457d4f0f874e48aa412c4c910493c360f382189e170c54a4040b38bca095433485931f1a015c16f80b28c1f10c43074f098e0a485a783c36927fd1cfe16a873e9e0b13542d7852b087a5da42a24efd8fb21ca421e80c300f13aee8b084771ca7136c24d475792021d5c3f64e3ba08e474c9714de3821a1d32665c1dd00aa076a5c1c05b00ae077a59ec397057e5e4ca819574939f199cab74985822e06aa46ac0f51197015405a4847adee32e2422d6ef1a0920fe32f82f709ce506a410cdf71c5520262cc972a90071994a3047ff806e0b0a3f8c5f304a91fa602380e9036e4f0c0ca47d58ce23cdca7947bd8cce0afc1cb82f68f2720448d891810bf51dd62a986c70dc91d9e0a8831d2a9d0dde3e196210f660abc1bb4765873e076a3b1c8790bf91d4e27f945a8e8f016c02981848e235974342470b846a4d3a33dd64d0d0918a604a84e527ad187e37586f307ed187627f84c28b3b0e541fc4595840a06c2277c69f0d4e0d82269c705073a4e72221c5d91df90ff616483e7a5aa0caa1dec66b0c190e4e337888086b72dbc2b88b8286b3198c1608f8326590d563b281948683044493942dbac420b5e3378684856f04d49084293999615f466c42878cce0afc32f425589264cc2059c0b301f2462a129d79f0afe15ec6f14197ac5258946f1419181f202ca0a9c66d2df504f6352869d06bd03261ce83fa818f0164af54061811e0e64030407b81ee0b641864061815a5b3a019c48d001f19949ae4005801e0ccc09e8f0d00f63c140028061238e3c2cc2c9852801f3c4409e8f0d000a01ec782806101923c540078f0f30b260e2007c0c91e2a04f478680c700f63c1412a8ebb00660184072800f04a2054c78391ff0076010478582d504fd032603081051e3a04f478680c700f63c1412a8ebb000a033406480e5060a394c79280770e4e481ca344153a7c24dd49c2413d9e2601ec78282551d7600cc03080e5027a3c2c020800506023c5478883dd05f63c3c063800f06160b5c7918153066647fc78381e127c1054e1b886dd030104f600283011e2a3c441ee82fb305d031e00282551d76031c786830105f60a9c7888f151e1e3c2c78983dd3059031e00280cd00c2034412a8ebb018e04f478a98551e223c743148252827b0014066813c806701840808f10800b00140198f1900c2035c14384cd098e3c9478d841325e63c8a019c07b1e0a018412a84c909aa3c749e480331e4100160c880051e1a04f6c05807b1e0a018407282551d760a7c1528f111e460414080862b1e3a3c2478c813d104900167888005032201ec782806101ca095475d81011e12079c8ec8f1306660f740a9808b011260120a9c07b1e0a01840808f0903ce039412a8ebb00ca1f8c004c72700fd00160c8807b1e0a018407282551d7601941538f111e463c2c789810502020f7478e8f0903ce054c3f1826f0e4e48149ac81971e2e002400287150522208c2288f1882a701ec782806102023c240f3808b0112601c0a9419780c2039412a80791d75064603d8f0500c2039412a8ebb00ca3c540f98f11032e3c3419b92771e46064478541979e22065c78a825384aa3aec8e38f0b0082018403d8f05020a3c740f980e500ca40ac78798270e56475a0cbc19704a63c32108c5bf0421094e1298287b04a0182129c2550c523aea0cbc33300f63c1478a81f300c2039412a8ebb00ca49dc7858f231e2206460a987e30e2a1c9c002807882a7018403d8f0501ca095475d808b001a3c3c0a194d122f23c5c396935880f73c4400780c702aa01ec2ca8f1480f7018403d8f19001e031c0aa971d0666035c0a98f0d032218549fb419180c2039412a8ebb060249dc78581011e1207a4032935b1e2e3c8ca6882b71e1d054e00780c7301a055203dd821001e031c0aa806101ae095471d807b1e4a3c440808189069a0d04b2786231e4502662a085431ac901ee78882551d76003c063815500c2039406b80d301a238ec0808189069a0d04c18964f082a1c9c9418039007601e2030cf111e4601ec0c88f1d00c23c3431583e680c3064478e8f1100f601cc063815300c2131c943406184a6054c0cb8f0f05f6022c12a8ebb1e26064478e83931e2201ec039806100ca031c137877b280a0ccc18780e301320f74bd742539e263c44936880282a7065c787824305f6095475d8f1303223c741c98f1100f6019426284e909d63c847928153260a07d4782415381161d1c3c98152832f095475d8197054e0d6a0cbc1911e3a0e4c788807b00e601840638f1304a64a7c0cb84c509d2138c2758f0b1e423c6c792823f011a)) (q (ReplayFast.packedGroup 6 0xb404993bd2a9e61347f1411b808a06ec9e2402d885a18dc05084ef08a6033408d81211fc6014c01691c704920a8430897ed02be4df40b283530912146c2aa90ad2066436486480f105fa023c0428091099201acc2487d9240a1f9413792f309423dcc0f78f3c824310b431b91c704920a8431780a1019a014cbf6806d1f063f8c090970e8c6f092431b44ef849213bc31bc29f049218dc15044ef881a014c03682492bd60254bf691c72e2a54ec21892bc81430924029806d01fa4fcc8e3830d050a18dc172842d08623f0c0298469019a3dd47c591c7014209241428431085a03f418693f30c6e18bc3ba82e32fda01b4962873f07da08dc1f1815f09de3cb47ff970f094227344e44f8ba092057c8034f75a38e02849f98637041e1cfe8e3805304920a1421680fd061a0b9439f806d258a0da4a91814f142a45dc98e411b9ff6059487d40cd84920a7c050846908a6119402997ed049201b419980cd1f7e44d489185312f060a143ae860708621f84499912f012a57ac9de953b29ae0a82066c24905420334234806d0c22046c2648f750eba1f847f89345088214c4824913701f618a27bac6370c5e0ccc050846900a65fb4124806d23d20a147c597830a623dd48124f8b9eea3e2a08dc6370c5e0334050846908a6014cbf6824900da41148938fbb01f605dc142842d0c0e10c408d865f1f870254273849b277a553a7bac42d01223e0c092970e823710b4364813b012619549de8f832e1e44741b08125098e4c7c811900b225614b42ad85ad0f7d0336050846908a6079c08d91c7066603349fc86110c6e3f0c419875d23e61f843b690af224e411c0d981bf1eea0b7c38c50af8c2219547f84fc39f863eec26497eb0a6260fa066c469238e083c09d80a1019a4b340c140cd88a611a408d91c727e6184419980f103ce083c09d80a100a601b40c191eb1f52042c419875d0fc203347f890af222e447426397c69fe3132489846378d92114c02994d72bde18dc95d866d0bda10e208dd1c708ca114c8918469226a14c40508fbf26921d743f08933225e014c03680cd849257ac19097ed050a10c4a18953b1101028605091c70642014c124811b054102860368249142a3fc48e383332c0211a4229846500a657dc04893f30c220284891912f099e4a42050c0a1010a02440b88ff1238e0cccb00846908a603c4b1290fa81434fcc30880d9011e024c0488ff1238e0cccb00846908a61194066929122460284162921ea52344c43ee91792fd647a48125131888261242989130814303048578f75223a408c17e84a1036e445c94880a0ac4b079c26480110e2a0444812411b82364e9c1424ff182b205c47f8560182d605c481f55f79f060a12af7d5ef257b014c95e55efa9ae114c4db55e1802a109aae1c649202d56de2ea81ff0b9956ae14384e71fb1569e02b8284ab37090c17d82b4aaff035c06a85a2aaeb199c2f982bd0cb549ee1cb82bf24f5553e038803905420a7c28c93a6aa77139c15094190a321222a18d02b27f21b24a1841278a32049a9b3d2df26ce027a7e0c0931f8148060449200a79314b48fb47518ea24f2454d4dfb9bf63892a9ac39507155436ad38b1f29c309a41368bb2a9b704d40ec54d1aafe2ade2bf857d156d532e641853f18f1527e24b949ea9770f24b0d963aa94b036c24b85690ad64c7c3518660a93f165c2b4549d885656daa48d17b23ed3d5e04580871ead4a8697992a11265522e15f8880a4c349849ef4ff38a5614b47f9525f897e497c25e54858ae22b5a785c26d1e155206249800ea8e3062c3d1546b9e3a0f5297ac3a5265e4bd20c7cc5514ca063c61d47b1874a1ec41bc54698d6e522227ac4f50d11405e21892d49e93405c7a481b51e795186a878b4ca88f1914a375427874e48ea3d1c7a307a950862188592a83b0dc40c1541789ce126a91dc3d52476468aa08d35705dd503e9f68330a7d7006c013806d27d54ffe0b085d0a7ef5d54b20497b88ae25ea9f4d3e90ed94fbe365837094f3309453c812b194d4fb66268a9b025634c23a8d3c90ea14fae09c8184a7d347cc8fb53c9a7922aac1da8a7aa7c30eac1d38c24a7af5ce462653cf987648946134379874a0de29e5cac70af637929e4c3a7074a2a2a537c57714dd4f0e55283a7152d3c863528f20954b5e8c2bf857715494ef635283212c814ee61d39004a73b0c0417e9076a71b06d4b9753859bd615fc5734d119a225fc29c0c11f30ad4d6635b86b119d54d2e6fb8e1ea537079494d498183ca26023abc0430ead4d1626a9862802303c4008533d83ce0522996c48f2f4d4c161ce953aa5e7133c9f552f1893e612a975c7052e251c2e282870a8eeb0db43ba52df89924c5a8d3c2df234d0c260828308a53b023c94e50a381ce428a77cc54f2db927e626d89f892ef14ac4bb403186d23be2012c03100494ace36592b2a5b71c04a9a48d583a6235296ac66326594b2e07c9702a5930e64b6752b986425c7a012c01d00494ace35894da8f7f1efc98042f385e6196207ac0f526d54a9607a94baa357016c8d5529b81d25ec28fbc1ed23ed4a562ea86eb09794a1e0378091040245221edc3db07ca1bd2941c47108d6516a33ac6750d0949de2788688a4eb074425f52738bea192a86ac6c121a949b636297b528654976181829a9e0f0e747835237a7f2) (q (ReplayFast.packedGroup 6 0x153c23d86d188622702301c6d10c06248406e836d13c2183c49846038b1a01b4015801b005209fc4b78603236626262a7824492df19ac06e86d112420db44f08609086224c62be89c48da30374038806f12620e8c1b383110d4a25bc4c4825d06561e9c42195910da12626038806d28fe53b4b9d46d18b1a034c038806d13ba27dc35a853f0da220ec8d8832b061e0974a3f496f925a4b54218857d124d24c642c858d126224fc4add1af2b2124c642c83d30f8646c442c80dd01a601c4036830f1dc6421419a82a70655163606e86c92d72248406e858d06da21644988a1d2b821ad44f9493192b6248406e858d06da2164498894304da0f4c3e18967902246c4bbd94f6926321644ad858d2a1e5a84498495b924203741b688d90b1a1b240398071116723742f591468b1b037442c807100de0e8cb2b831d0b1a22cc1d388dc8b1b01c406e86c900e601bc1d196570d4a1904337892106da16344a1895b1261163603880dd00e601bc1d196570052006c490858d0c8a0a14069830f063a0c441b68859048a153c4b3826d0656416c7e5905f0f4e14c442189fb234627f24b3c989074e28824adc6b523e90cd6038806f06221a3480040dd81ba097419a895b10b224b4add89e691333dcc7fb4895862651a206ec92127de0cd444a80dd00de01b4013801b13c2154c4b740dd912a0cd44ad885901ba034c11d85a7124205ec10783d70f8a20f480989e1201222644ee4895866a01c444a947912ce402449688f3118226ec132904c912b26c419a80d300e224b44f0889520120c3c46089d913765192804c64728a52256434824490eb0e7c058866d05f121a61cf866b2ac90cd6434889510ea2484069830f06e2154c19a822b2d1e27062be88bc90d3225443a895b1242034c039807100de0c3c1b88553066a5a4c115968f10d227041488fcf0a6241fa4e0c57d138121a6038806d003600a47709083054e417ca2f90dc866b01cc0378063066a14f443448959362256c42c80d300e201b44fd830f118a24c444a947f28a627f412e89f70ce2467a44ac931118a01c400d80290c8e1924a2e89f3050a519243ac9b112b60374069806f00da009c00d8875112a154c09c8181041e08ec2d388989fdb15fc42e48998036009c09c80d3061e216403888991f320a44aa088aa91332264038806f00da52bc1488fcf1d9e420c085803f0a921fe43e7826b0e5a051455bc0bf00f1226600d8027027201cc038806f156e2264a574ab780e601bc7d38f7f0a623e8a44ac921112a05ec4fd80d300e601c403788d9061e22661488fcf20fe14c4841489590b222644a1806f00da009c00d95450272018c2a7818090eb256c43a853b12ce216406e80d300de01b4013801b02720604107823b2d262254aa1893e90eb034c013801b10ea22545128553061e04e449f812b1f4d21d643a86470afe226243ac07300da3fb423e887509fe5a4c55b4fed8aa6153c129496f827206024adc95b12cf0dc4490495ba8765a4c4b3895b0a9e034c187896f116f037c039806f0ce21a0445b49b1a7de2486122854f124126b60f58218924301bc0368921030d26a62a7806292a7153c4f546d78dae3fb2490c22b27d522de7f290d70a62437a42cc85901a601c4036801b005224844d689530c9222dc1878285287d254e50d8244924340244d4885901a601c4037806d116e0c3cac8943f107620e412e91b1228224844a9835d07464f7c4d84921ab1a2482804d0092231447635b91f4a2332164069830f217d4026069801b0052191445b830f050a2164038806d287d37562ec8dd490b321644d8499f90061a8c9cd499b80e601bc8044859848a267c2a78859133626b406f807300de446488e86110ce21a04804d1290a6e402288ec6b11352470433796090b060374039807100de1bdc2f586410d920f347facf731fe9446642c899b135a1ac43688839228244724cdc0df00e601bcb49854d13521a04338899f2252402429b91c290b3037c039806f133e266c4d69693223226a4340852b0a5a21624cdc99f0a7e266a88ec6cb00e601c4a9694510cde26a42f5947b0c814466b4991c31351445e11696daa22b1a9c31b911385820e4287dc05d2c89436615f93a3071e0c74a5f50afa0aa1b7482f4c0388625ea22f4c5e90492182a5facbf5180614fc5fc50458a862e9260acc152bb140d6048952aa04b3d6c07590b8a047129c02384030cfa5c1c21240a18a620282805c1f50a6e61ac9a24f3b810e023479d5007811247f2801c55d09ca1062008c01121bd3ffe078902e9ff760fc0a24ff18fc225da7f4d17b2fd53f5e26b84409f870e5c1c54fbf8d6a4d627ddcf7516d13e2e863853121893dd62be8b768023004481a4f739ee614dc29691129ee7445429891188c6714c49b3402da7e618cc0164f058a463c12319c2490c660a82796c5230096109a556c04b08065dd2319c0530c6527362958fe893931aa431bc5190c6d1cfe11587648c6f145c01c402d805a092402982850bc641ca319c24923cd18be336861c8c0f079c0a1402d88d600b2277caaf1559122629f854316f105260fe823a824342d42988fd6819b132426684c7223d004600890d68143135cc1f8148805b1194066802d200611940b29102805b014c12482850c6e471c12482a10c5e18cc05080cd00a65fb4036842d0c0e) (ReplayFast.packedGroup 6 0x287650e8a210942127c7b04a21a1de129c7b24a1d9ece43f425190f0942b49dca2d473b9eda00f4073873a942725844fec12913f7564c90847f5873e1fd2008c011222927de0088fc093e7004481a49c98022272231bc0110c6d27ae00891aa93cf0044a5249e1802252ea179c01105e5277600893f693b300449de49cb8022284a1acc01106b118a6008862880c3004403049c5802247e2063c011018d270600893b69377004450a41238022048a4d8c01127b526a600897a0934b0044bcc499b80225c3a4cac0112f2d2646008938e8b4300442d0498d802250f24c4c0112c4d25be008976e92d700444e54963802252e24a9c0112591252e00895ea92870044991493f80225a2a498c0112e2924b600893fa924f0044ab449218022586a48bc0112c3d244e0089396921f00447c1490980224072479c01127b12376008929e91b300449ee48d380224a12467c011270d231600892b09183004498f48bd80224c8245bc011258d038e00880e2916700448a44039802200e20d6c1ad0ad122c600880b12422516c9a989cb03bd22ae13685d90626568caa548a5873a3ca2018c0d5061a00c2437c2af0cb52176336956e90b3016495347f58cda02c417b46d1872e4362318c2bf2bba0a1a05dc0bb1eaa015c2c9460d8c1a0e247dc460d8cca124c12a865d0bd64c32293d39b291e1a8c293460389da168a2c6c39903420e3a1c1c0110cc6504cbc885e525260e0c0594527892609548b5856888871084221438384aa10dc1608383139111e600886371d9200e21c9d5072b0e1944a8242bb847a4eea0d4c0110c6101ce33d83d680e30abc1c9406f892619949cd856922b214640d4406d833a536a031c0112a0a4e6415d863680570d0c81540278d92112a00dc29d2d3d004600d801106de248200dc02711b2183401388ab0056009c306801b002201bc036836907da22c40c086b7062604a4a44402b934a0042014c705046e0fe200dc027003650d427f87f48037009c455858d004e01cc036802b003600a442c806308f223043688285087221d47f64063804e1634038852700c501c630180270b1a22c4013807100de192c364885d2cae1a9446e807100e61904337960890bb1b240398071074622ca42cc01b005209fc45288c10afa22f4a10834f119d180e2c6802700e601b430684770c0610c43fac9c11181180e30186b70d9e20ec8d8801b0052233c142958f114a21d4b5546d5a1ee424c30a910a8c1b009c4a988c08c071adc367883b2362217489688c08b1b009c46c432f8e0a0e74904424585222062013c0270489034e333865a804f00440138369004e0044382832f01a60e6c1a3c6670de9034e069807100da006c014830d04fe50fa197c07100de1a6c34a8362804f0cbc013886f0b1a258c4b58917068e09b4829458d80220ef61ce87050d5a198c37a40278366009c00d8139068f00442a7931a865f153c197858300224bac1a3432f8022153c98d82370e0a009c00d8139073a0cbc41d884f2026004451686bd234a514437c83a3076a289433783fb1322218ca3c432f8022153c98d801b004e04e41ce81290e0a46c41de894306260cbcafe826d121e254450e43bd80221c1411b85d50d6e0eb627893cc868f0044013801b02724c6a19ac39928ed037e264843c81bb02dc0ec40638c8a234a008c92100e601b406e836d0b1a00444c4806311b2233c469864b2d122752031c0290036248406e8011050a16341b680d300e201b4187864b28fd00461de80630b1a037c36a854f0d0201cc037801111a62374462955b0ce2266c295852d1ff900461de80630daa153c2c680df0d02034c18786af10b201cc03786cf1082210c39087c9068e0cd44fb95c107ae19c41d6820f0d0e00447f24347877a018c35788590d9e210c3e4883b23621b542a780d3061e01bc036894b07ae083c0c08129066248c412e8265132a53044894335877a018c35788590d9e210c3e4883b2362248406e86d50a9e034c18783470d421634037806d00360cd4928893f131a0f5c107818102520cc412e8265121219aca1583972a42073417c43bd9242037403186d50a9e16341b68a25145a27ec19ac58d01a60c3c45b40638b1a248406e836d10b201c40378063144a0cd43cf91b122821f0c1e983a306ce0c744c896b514590cd6031892101ba0db41de83350a9e3bd21dec58d124203741b68a2510b201c4037831106ce0e8c8028a2c866b216449080dd06da018c4a1858d144a1fd4038806f00da0cac196961104ba04a448781810cd6083c1eb87c122820cd41b383a327be28b219ac6a50c1a10c449889e080c71fd4301858d01ba2164038806f00da018c49f833511e620ec42187c907ae0f4c10783a306ce1a948d8832d077a04a42338180877b0cacb08825d077a2422479c6cf0d6a27da031c8592b22210c3e486b30c060f5c031860500e601b49e684f10b6e26a423b406380c624b42be9421124d018e42c87f52b22210c3e4883b23621acc30180dd00e201bc03683d7066a5704107832b065a58441d1825d02520d9c0c086a50a9e119c1de80630aee23ca3fac58d124203741b688d911a6149e35986cf10761fd446089eb12de01cc036854f118a142c4d88527083e15f423b84ff117926c6037806d025252bc115818092df14fc46246038c062304039806d048a)))) (q (q (ReplayFast.packedGroup 6 0x299c2c08acaa8bf517c2c085731529517e68c8575151d31be53b8575191929b66378a6d0ae229a2637c57f0aea31baa2eca770afe31e2520ca410ae228f254fca9f0aea359a86ccaab0afe35c26e6d0d91bae15d45604acd9b9a15fc5665453863a4cb44984d698d661ac49644d5b9ab610846b4538dae824e34918526599c215fc5454cc999924992a1ecfbf0d9d50ee1da93dea02b024c0479014a86b1b3c42194338f92560aa0fc093011e0bda9edc57f283d3d96094825d27b5377e1898f649aab377c6aa85791ad1383601e930e9bbf15dc2be8d5a9817300429f8c0a9b3b377cb30967695b738342ba8ada9b3336646ce54318afe29caa17cc012bfa2dda63dcc790afa31aa57fd66315fd2fb62bb857d17d92eae5d28577175531c62bc8d1694cf299c2b98a6c988b31ec636854118e12fbe2be8bee875330fc2bb8c4482830ea40a0833a93cb0e941bc81b513c9507e2b88aa2a3c7158410291e2a7f735ac2be8d5c9aaf355c2be8d64a7ef09b4ac653ef964e15fc51a4b2d965a15dc5934cbd997a15dc65b53eb88e6116c2338ed5216a1e848594b17962e15dc58853dd96a615dc5a653dba4224f6691f8874a78b28cc2bf8b10a77b0a4462c494ba8b6252c0a95381987e15f461e531994ca15fc6284af595ea27c41348ba0999b15f466652b183820f5a48dc0e712354826be692b080c723e403151178736445a08dc0eb0235464e0789318904b03b441249138bce244a79dc7052325006e2f7801a8c630e5c31845e78bce4822289c0891e750d461a893808227044c289483f907e196a3bfc0690efd26a604789a89237011c48d458f83e2163a936c64324d90d6604983588eb30a9c3ac4995af9a26529ddc6672f1d4dce1819372a633132498c4e118cc65c6a630c6671c212696bd689a4931358744c44acb8aea318255dcacb0a862aea9dbc6690c1536be6d795e6a733233c0ed5397875643aa712cdeb0aee389266bc56f0af62b52540ccd70afe15c45404cd799ae15d453f4cf799b615dc67b538f9a4e15bc6945387ab9215dcb3d4ddfacc2377a9bfccdb0afe2a129becd650afe2a829bccbbb0afe293a06ec54f045603725c6c577171917b62f684470856145ca1753678afa369a648cc910aee31d29accc670afa31d29a4cb0f0ae62c52991c6eb0dda0bc206ed41d03124e4404080830eca0372990c20b079d4c7e1719378a63b153c91e52cd87ae2d3291ec70524793ff67fe8b7099c71c1411b968c99b34b346718cd8a59b150c2a08cd489df2abc27785810aea366a56ecb170a86566255acab50aee15fc56e4ab59bc215ec56149d7a59a275c55a5123a24629a42be8a66a24715fc2c08c5e89df2abc89184ee98f7150c63d531b948a16045b152e9999a16045424ce58d6a1adc6724dfb84060f326f9cdf31bf538060ce803899c714fc6714de59bca150c7005149834a45242b486a7290d45260d2856a9aa35fbc6a84d9fab6a367c2b98dd69a3b34ac2be8d1c9b0b36142bb8d6aa27b4a7c8a45009ab12558a6dbd009227a36da8a4d14915814b364eb8ac2831f063c9e752c99bde150c71452c7ab4231d2631d63518c54af6669857d19c1358e6b183a51a45370e6e1857d1bd50a4e14985790aee331a95dcd8b0aee35c2958c39912425a1a953d2a7158e15f455c52a78afe16046d24a9daafa15fc2be8a9c95072a0c66c857b14fd4a7e2bf857d15654a469488cc70b0229fa948c57f0afa29f2800d79d2002377a521ca432fa22dba942ca470b022d924f6c9ed109d499666b8573198d290e2bf8577148548de93c86fa95c315fc2bb8ae0950715fc54145a98c6e068c2b543f98b5216d47a1416f82de05d41fc521f873e2542606d66b181a5712904c42f2f5144d689a8b6f0af22d728fed36d237a09fc28d917486bf0da41af516b80ae016c0f04a6f94de29a42bd8c70824f053c09a8126a2af1c148ab4db9a2d636e42be8de0a3f35b2c44051eb87f2174445e85d4947728ec5ae8581147928ee2bf857d1475277633589dca25f2e3c2bb8b728913122489743d98e0e25421a9c3d925d10cfe19f83530309479e5bb91c18afe292a6d3c5431b4d0f16376923682a305441e2835c9a4b34942a08d28a35f04d4b8b51ab88a600b4a194de59bca15046e94099813235cc29f8d6895972b2c55f4ab58afa2ad28cfc56f0aee37628b5c5770af2368288ad11506690a0e01b8023050545669fc93f305e145262c08d9ea28f58fc5c24dfb9bf6383289ec57d1bbd44de66580b723bd44d62bb857d16c144c6af28b14a25f2dac2a08b6ea2570f14071436386be4cec1b14a939526162c54a40a3897e15940518636a253083c932512785e2569c17a4d398ae215dc69c51238ae62af288fd33b030d29be2bf8a6ea233162ca245115a6fe3bfa87bc31d077e5554ac250ef885612f22cec3bf0b39437e2ea85d10b3222ca86cc57f0ae22b527f7cfef2451414e1b4854f139540d624b8564a03b0a74bab4127833e049a804c5790aee367a1e1c3c301c54006bce857f15b53ff62bf8a44827f0e5c09f4ff7857e0b6a7f6c4990cb13f061cf8f83816207727b9c12903161d92064c705046203227b2c12b29113d5689e8f2990861f2492849cb846224f44e592ea9deb19fc0714ec98cfe507c271935c945b06ec41b4a25833225ba510c5d91e45) (q (ReplayFast.packedGroup 6 0x44063891716462c8458491951669245e6ef86d791da031c3658be92d7d031e06386d72269031e48b866b0d5a23b436b86b70d96540c8be86cf018e20e48a083c90bca164ca73866b058a17d41b894db2cb62cdc91b866f0cb2167c2358ee6818f245c476866b0d5a45f4b2e95030bca164cbc886d70d6e1b3c41c9141073e596c59b923728fa19bc2c186592daa11e424b80c700ba571248bc9170dae3e0435b9349242a1484b004f8191da164ca7389171f021bb4115853b2af93e0636b86b711da1ab433191570d961b3c41d97910b2600448d88f8112c204a448b837110861f24b2390fb041e148496650fb8a7607845e897329f031adc36788430f922c345859251163d245e48b866b0d5a23b41cf86cb22ba59ea7b9c31b06f9245e33188ed0d5a455c48b86b70d9a210c3e48d592d3a573a48bc66311da1ab435b86cd107646c4bc885930022245c3d986d72e7e3dcca17857d16d13dce4578f5580e2510a52bc2af110127866268c49291a30ea48bc66311da1ab48ab97910b26004436b974f187e31e47aa8c508023455c1cc81a12aaa43ec48b80111012278236bc6d70d963e046d6866b0bca164ca7394db0d5a45f41b8944708d64dcc947943e8daf3e04476839f12a2377c52b86cb29ce536c36b87072a06164ca7386b7073e2544367883b0f6611acac48de51a4a49147b992248daf164c4768f8129ce536c35b839f12a21b3c6ef883b236219ac52b86ad0d961c1c23595890dae576c3b246d788d6119c9c8913307de0f6c36b558987e60fc4a1f4ddf91da0e7c4a897c90cd61ab4365917d06e2377cb2e94e70b2614ec487846b2daa1714ab74bed97da586a7c0c6cb11da2fa452b86b70d9e20ec8d895fd1f021adc367883b236257f42bc857d17f12fa633186ad22ae2fa252bca5718c61b2c1b885e529ce536c2c9866311da377c29d9589073e3184a23846308d650fc7fc923f00f619642e791c903b956263658be89bbf59ec5f4c37129ce536cb2b4a578cc623b4356915718c529561488dee92ff1adc6ef48eda522562489186b706261b3c41d91b115621c1452a88ed0b0228ecb08897f17d123b652a958915621c1435b86cf107646c43568a3d11da295a52acab10d6e1b3c41d91b122460c4cac4912d0d5a15f451d96112f7a2952614cc290b022982a3bd4770afe5892ac4c593086256220d6c49310060a1c87084ed01c206b2b31c397057e20faac4c5932cc64eec1e482c529ce17d4365837129b6118c23595891dcd4eee9dd80590f7959ee16294e70b2617d4233846308d60dc4a6d906b212643fc3978eecacef08140715663acc659d632294e6acdf2da42b98b8a94af29a452b95fd14fd598e33185e52cde59acb1186cf10861f24b31566fa9ce1b2c1b894db2cae28eab35c49310064384c0f84e124bd598ea3c8a9f2d3a2a02b30d3f9249d597615e8c609fdb02940558ef51fd93b9e773908921ce1cbc832565b90861f2459a8b492b062d6aa9bc6f503c208ac3834b65944e2d927e3cfc7121d270e5bb8b4d16e654dc4e151f98bca539c331846708d60c2c89993f923f1595ea73859308d60c2ca1f564faea641923dfc1f50f7d59166f78deb2c8a2ddab26c58115215916a798c00ac830af441f5635924e130ab14c9911391589e049808f01a25eaa8e5d1cb241b4834acd562594ae15f452a561f891a038ab0dcbf90af22fa298fc057263d2dfe5bf9674ac032d742b98b6cabef0fb4ae8c8b30ba93f1635186588bd3198c15194db0bd12dfe2b7857916bd290652085750afe2db256fc48917222dfc29e8b7495a305540c04ac595be2b1429e8ad099af124c7e24adb99ae2b6aadac93f097d561e92c96e103b90896376854f2b0e089220ec41d007152be32d865d0be2126aa56c4112959107631b841ca2ef06a48bb80389fdb52bc04981a91fda00e2112c0e3044a437a6d8d5d10ae215f46d853cb89da4382570cae1279551e6a3c857f2b69467e8cf857f0aea2fda699c3792bd644ea692cd250a7e150c69955ef8b02345a8cfca570ae229627dec5771a81343e68785771a1134a62be8d289c1f467c6f0ce0f0ae2378269bcd372fa63ef2af5c2af2bcf062c78955dd885e00e24ebc67113ad57662c195c98cde267aae2c8cf03c156d62b88ad8ab430e2c1e6838b04060e42accc707119e0772ac4c7510afe552aac3c54f0dda596aabec4630ba919362f9864caadf5c649895569aad20ed41d58d06aad332941d38cb48c9b06a43268093295d558e47c86370acd47ee2158665092247eaaaac1a10a2e12642b551778ffe382a69bcd471b160e9467d464d8ca619348bb48479a6e211c1da96f71a15107624c841caa9f104c22290e0a8f751ec6ed857515892a7e9ed8a9eaa975f3caa2d6f1074e0eac653554385864cc2a9dc7010dc5496e92d8e18aa5703848705523858652ea9a5c6b9112145de2f894af22ee1a02705c491266137de2f8866090430fcc8ef45859bee20849a585851c15541e33382f8a9db12449845373a832438284ec2a726e53bee8378efb2139536e81594c7110152eeb65865aa97352bc34096cb0be245daa57c65b0cba02540d45133a10644cc82f54a58c2a408aa42c4df0ba151ee2bf94849017202c3675479958e15d46ee547794ae16045f454699ad614fc6ba54658c6e2b2e4678cca94cf) (ReplayFast.packedGroup 6 0xd3c5e2514f815e10cc7c64be98cde003a318c66f10c5149e24982870c621a8c2934a51857e18ecad593951285293652691a3107646c45418a6f27ee290a526cc0b0cca29348be86970e0a0e6c8a791f9234620ec8d88a8114da4fdc5204a4d981629342f58be914a215fc8d791ab187e0d3c5e54a51981646548d58a5097d31994784869917d247e6401939b0cde5bfa528ca512bf2298a8d5d1a310761ecc45794430cde0abc9e04a4da34620ec60587b3236246ac526857f235e46ec4b0834f037a48945e551bb98ea545c61f51af98560d3c9bc51ab8cca3c2434b966b17d32fa45364a4da32a17d48d5834f149946ae539951714c5465652795f914c129365278a4d14ba22fa8c0c2bf2b4144f612e8f9ca26f20ec42191b10f661f249c650fb863a401a84fc6730c314116157969aa00f567c31d4f758cde5882773c5eb133523263389180867b0c4c4b0833d02522322705c34f1835317ea28852b0c2d2fbe633858114e52fa61a7919e8b53007c2d448b1873e22c2366c5ef0d9923e62f88e0a8227019c08940a381a2028a1c1c6ad0705183623591aa8b5303642d4447991f211e2293c60d0a4d2dbe0f6900693cf035c4f349d9863e27623f4c1e50fd126a607b89a895bb192c56e91bb217d2d865f4913495bb192c56e44d384da22fa1d6cbef22450bc61d682f109a62d84a878f7496c3543c5b44a4baa1e2cd4525897f16ed0eb617880111b850bc61d682f109a63b9c5b78c5f0aee2d825b7c5790afa543c5b74ee785e241121d6c3ad1f023b9a822c0111b6d3e0633394c10f7a4c1404780ab144a250cad586a5035206749d142f1875a0bc47734b619a36581c5b04f21850e56ac24d4bef80222fbc89e4ee79dce2fbc2694ee7802244f262fcd172c0e2d725f7d50f1475134e2698c7a95ef0da42ce44d389a6318a512c2bf0c624aac09f84e71449134e1d6912305e3414cb5886970cce468c420872105e2134c16d94ba89a708c41cd82d92eb6077491384d302ea48f445b92ea865f199c15f8fd91ce23bd4a5d42f1ad62199c1cd832f019253041789227079e4ddcb7143ad875a2fbc63d834f10f10eb61d68bef0022317cafc8af72bf23b9a62fcc631bbe0ccc62f90449b63319c2108c7498bf468c41d881104d253cc48185a710821e1c3cb8f2118be147cb0482cb29c64954156867710924ad4a024c0b9b6228ea5f7c01117de370a5f9c68d105246c4b084bef875a00445f7913d234620ec8d88f811b3e5cdc68e963f18ca15f463943ad80220eb48228d6890f32fcc2be8c00875b00445f483ad002241145bb8b0717322da459a8b1f0842302c43c9306a08b3e0457b95f92d892bde57b857d15f13e065b1857d16e10eb61d68011208a538484f8f8112063f1c210834f18d5427e5e28bf318021adc21093d0a08b326c67f8c212bfa1e9c42190129f8f0d3c63c4f81901a2104367834f2a290eb635883ad26393c86134879709560b4a773d50f1bbf2e942be8ba297df2fbc5fd4db1aa1e448a6b4cb0717320d3c58f4add854a5f5a3c9c793182a33242a18add2c8a57e457c47938c02281496392c9234620ecafc87930a462ff2664cc1504d209b48224c0b960e2e64ac78b1e97d336dca878c62966f0a94a3f4a179cea39f41538e3887b319bc38f86d2818f19aca234011acea2cdc0638a17073e1b2c00883d8942f164c00880c7142e35a436788430f922fa46f2809924a234925f4c6cb0022031c3318707166e1ab4a094a17818e00448fc9134938748fcb854435a90a1752008cb37045617942c9979129ce198c06380112566270c367853b1076210441c879723621c848a08be908c611ac36b842d086a285c8d786ed0072597466495cf1816165c34290e10cde22042b082af2c0a0772664c5832a5a51443378db126b219642b0963102520cc4922973f04ca2f4a5f4c53b166e164cbc894e7002211ac2168435235e00e42f285932f22198c18e8cc89387031c59b8593002208ac959979129ce1b4c42088390e4245046ef89c32cba2fa24e1c59323f2270c2be8b6516d1377e59b85e50b265e44a73866300220c74233846b085a10d48d7803919933f1c12894ba97d3119c23591af121d2dfe2858936966f4a9c4ebc9d72c11245e3518f20907f4dc4ac293f9107d23b6118839d226d20feaa9835c8d9b0c7c91540c791da17942c9979129ce198c00886cd0a76245c41f846b288e031c11491af26e652ec48782bd2531031e0638be9091234945fa8de518c62656132926a907f164c00888ed0d9a245ca73846b0a7612241148369030e427ca1f46cd966e2654331839b0b261794a739447122e2fa441f82d9055e5904150950308d6119c47692b30d9a2dfcaf4970d07da332409492432e99332641d87b303b2062c9b7974c97d3198c2f2839b2f222544a5d82bd05b2243c0cf8820966f26541cd859329ce11ac331944708ce23b417893f9226644d24cac99529ce198c94c859308d6511c23388ed0d5a4ce434091352f1a5c324cac8ed132a36b2063d791077e4dc416080c6932b164c216843529ce11ac331944708ce23b42f28011132a2cdc89a4995872a0efc9b882c113292cde89991552975245e55888ed8b26539c231931c8daf119cabe40c7886a10b44a94011818e0a4c0638cc90cc623b435691570dae318415797910b26))) (q (ReplayFast.packedGroup 6 0xd3c6424479adaa11e2280c501237117f6320845b0c7112260ce96cc8407080c10581dd096615a21edc665091a138425e43cf888e553a19dc5f5091233646228cc9117d01b608982290bfa01b433681130162477c1e786970676489c1ed8f848f2720744f543cf822617f403680b123be02441ce85f50676080c91393950fea0f3c8b58285049a0cba19dc1130bfa01b49088129109617d419d84892a7a31121ecca2524f50cee90880b1058a0f440d9833b2506161c1ec87930cda4ce47c2887504964da23c9ceed106e3da22c3c46708da516a1ecce37106e390219dc33b221240fc8758f6d02e607a4987803d1de10cee0b881752092446c7bc8f0103d2383210ec33b0aee08367e38c0080db044c114821d0bea0a042fe86651096044c365806d0d461a5c2f5865715920d4c32583a315ba41b46b48c1528fa161c898406d8bfa199403681079e9a2342036c113073a17f4425821d0c0617d41408665135208341ec879313aa029c280808303c201b4b1a84bf020e292c2158655281224844c4825b07ba0f6ca638e9e8f2717d4b1191510f2508361ce83c10332249cb2a859b04190f66089839d0bfa26a410e8a5313aa029c03683d91497530c52593c094a717f4089839d043a26a4b118aab0cca029cc0f94bb00da530c525c2c10071275677a8a9a924f49fc1e083f4843b212c2fe811310fe087410f8a4b14a617ac493421d90fe212c2fe8113073a08742f985eb135245dc09a81db033e249a4d4c1372ce5087643f85fd1096044c4d489d5043a2a3490c932113c926a642584891bca3114b038d24843b26a443f85fd0bea0a044258113073a275440182550cde19fc8158a8d061a3bd44f28205043a160ca968d6907ea4ddc0b89132951b124c33280a70a0212fa4d4c84b2c461b3c41d87b30bfa19944ea84931006095487084ed055e13842b4918b0316107c4d4834f26de2a3232bc39d0d4a5d242f985f100c2254c8a585f30be21a94332953500c2195c2604ac989265a92555ca9b0cde47d254dc6652c3e1962301c4931006523c8a48602951b2f5cb258bd294a71a8c332849327363ee40e4862d097d292e089822d043e212c2fe89d50cca124c40182552a863bd44fb898d004243840378569281a3e1a4f2c6650926200c4f08ef521c127564ea83a92b5e46ac9c349e18926066c2b44927924e27561a78c0c935327546484927ab5e56c48dd938690e708c405891df040a19b449e85612b69212e67185fd85e209747ce85fc903b00dca9f480fad5a250a2fecc6305e244f417885f5022608c41ce916b050a092c1278037127a09740c795150d9e569441d88110cce5ac4aba86010cbe5ab434c8db109ce3bd4404849a8aaf48c48f78f9086f309741d1835590da17ea19dce0b192906e695a8952831f0a04178418da37e57644254141883e17f2089ca4b1816044c0a0818d069e063c45f825d037248520c7cc0b1496044c0a0818d0d6e292c367834f10861f2441d91b1181622fc44a825d0372063c89681c11eba2f6a0dcc397057e53043de88f9011e02bc49089892ae226a20c7c34f0d6e1b3c42187c9176a294a0c6c6b70d9e210c3e4818d031e06e45d9852718dd06e636788410e4220ec40886650d0a4954344866f092613c440189e10979063e35b86cf10861f242bf969d18a10636532969d14ed05060898c0b235e0d3c0a0818d178a149c2ba8cf4831b302c5258113235e0d3c0a0818d234620ec42191b10f924de4958832d0622401a0c6cbb70a4e15d465d414194960d3c6058a7b149e2a2c43982bf23463e7447c884304ba1f2496641139496302c0dc82c5031e0d5435b88950d9e20ec42187b30f92050408989e527da07047ae41138d6e1b3c41d91b1225a20e43d48895117e098c13a8d091ae21ecca8083130d6e0ed48d59443244a58ac19d85d72b36063441a81130f1d050652586b70d9e210c3e488390f5220ec3d988bf04da225418982c518161d44b15880f124e34cc89d8379103a1764ad185570281249eb4e8a9a901f1adc367883922822aac546880f2f490d560c78355107650f21aad43d23620d5442187c9124e2b2489b976d19c12b262bf8ca693c3107c8ff492786aa292c3a883d286ab292c6628ca314f649140958cb6831f292c60595150d9e20ec41c88430f6645043e48355031e249cac18c430aea298a493c4931a663134b538be913c1063e62e8c3b279e063c8d5818b1e210d5652595150d9e20e48a08c0b184e30e461283a7289245142c1866f133e249a0dcca4b18164654367883b1072210c8d887b322821f240dc834f2faa0d5444a8ac907aa07045dad69d14bd2b265f38bc717c6203e2f591aa86ab2f145278bb7271a2ed20dcca4b232a1b3c42187c910761ecc60583551592063c983880f06f20e940dc83d4a60f292c3a895c095931ecc98c8d33101f5a746264355984e30e49288c2482832a54564913b06f2203c0a0959b021a0d52966c7bd200e02bc49052c7aac25764a84418f831e317295ac2c11311465635886b7232a545292ac34f18dd249e5308575185d16a62f586650a4e453c249932d001e095415e80390b523bd449393a0a35f29842bf8c2a9497292c8d75237aa1e2902526c66d110a45f434d869714a1292e5268a4aa457062c157837ca42b2f14600897f14bd46be526945ca32b) (q (ReplayFast.packedGroup 6 0xc3496092993066041401497372e1623449b9815d08ed00a69b891cf0c3e0efc1ca82c101460a841b4813d00520dac41f966b2bad187e1b483bf0c3d10561df93710582028c1508369027a4fc48e7858721c2159494c8a19107d028e9b8831d2f8a473cac283bf0d9217ac05183690ece43dc1b08f07033a286411486e900f60c3494c9833020a1aa4b85851b295a057420a847695ef2e5c96195ed1761028e2f586c9063a5f14ac281a50146125c2b180e30d521ba457b40a3a39e0efc1b480a30c3f1bac30f8af70619028e1ca83bf06d200a418e97c526e20b049669585034a5cdc9a8935d1dea08cc1fa812301462ac2966d585034a1b2418e85eb2f8a1aa437786e926ba3bd457bc23315ed454633185e5201a45447084b97972e4b0c60f52b784162372474c70111d146b63629614a33b10dc2c9513f8cd22644b1789529ce346749184a518bca3ec435683970a4e0afc7ec828729da2484b5b93a314a239c48c0913f1dcd16761c7838d0ca25f2a1b5c6c70e060dac2ce91ac878b1b8cb0a83c48dc31b1437052b58cd61794a8182bf0b26598c12a93baa5070994add5273adb258fa919c25d05e147fe14892332bf947ee356938aa37f09b47f74f339e2a3cca5f9d1f517e61a12409c26d05961e648c888132c221a3ca7b5149a76e00427f9d6a3061d3c3e3e487a70f724e326f9d1bd26da577c24d4ac584fa09ec01c4abb95762b12618cc310aee30aa682c05f27ea560413d84789a0301ac04684cf04dd2fee25387370fa24814201867d084a18449394af58dd6130a4f8caf513e2315c1328be08c1b18344db4a8997f656a4639496d811e025425f45858b0a01b405345899c3633cc1488b88814f3fcc6f98e0680df01bc8df8cf280df47fc544925b1592124c332896d0b12330c8ab806f0d2e166449f80a699f32b2430141ad8cca06b4b354ce9a7461a94143484590aa3c3a2c4c3d1108a34146598c372d8e34042c191fb19f216246744d019a0230dc18a96e90dfe0abc42787b32bce5d02564c3990cca124c564948f22921a6435185c1014d496e67c857719bd47ee8fd806f198549569e99308a44f10c42f295570cd243841ed939ea43319a4a985215872e179415f8fb111f224848c051ff8afe337a037c70513c201ba8fdccb31a0247fc42791faa3ff0c543d997412bd65bca8fdd6972dd934063378671290234028dfc57119bd46ee16a8280894b129428f8428a36f131c24f884891ef022c47b51b584d61f5c29b84d52fb2529a7f9cdf324b522667f98898a35f49e4b9250f98d8e54ea26cc4d909ae43e28d5c0e72df21de28cac66321d51d162768744a30f423426a90948dc3190c370441d879e10728bbc67f11014546322900d079e5f849cf514ba47e0be215bc5e7056e244a0bfd32b02fd244ebaa803904fa244a89ec6710d7244c62c191868a2315f46f645098a1235a4288512d8cd21794b3550ef8afe37a24f6c9ed0df543ae2f294baa143124c85050498cde40fe2f288028eeb19243ba4f7995ce3de464d4fc7885e10dc4984f79825637aa7b4c6670932161c23c4f658c96418a41fc83f0d9243da12cc6651006124c35186970d3a096432e4b91972215dc5ba4f5d9e2215c478cc26d2ebd3c062ba8a3c86b70d6c2b796849b0f13c4a544cf5a5764f743ea8bf99ada15dc6c34b0396062eba52dccf517f215fc52d4aff8bea30542bb8aff04d23c0257fcaff04da2eaa788d1312bca09a45d44f0184e62c42776c66f2901390624684bc9c6f15c470d4e2b9c5615dc6f844fb8cca035c24684fb24bd383621980ad1f19382e24893529927324c2bb8c769b1335bc2bb8d888b3b0c741df97870b3936c61ce82291351369e18e863a9b33324ca898c769afb4e6c40182551f7255fc10289f69ad319949cd84930b0d34966d38d988323124c8c58f8d2a8600840c84cf58aee3c6266cd7451725306e60d8577180108766be821c999359b464a4af58bea2bd2172c66d05ca0eb2651c2bd08f1317e102814a984b02bc219862e97d353bca6e4be388c613025e3c81b109e317a5dad7612f2a038a56ec22b256d2aae3328a9b892243ba468c39911a10cee0d48802841b46c43d98556813301b408985f501320cec29d820d09fe06340a984930cca294c058839f04565bd4a77828503ba093410281b1297e18ea529c0ad2a5d083604c84ff013247ec089806d01320cec29d96f5110a08ac2ea86ed1352294c089853b2dea160c8ca86cf107245041064a5383722484a4383cc841b1b2c03683710616294c29f820d2a9646da529c3c9108e42c2512c0ad236927ae0749310867701b40898a2513d61b2c1b8833b2211289603689eb06161b2c1b890ba93d7153c04c49d586160dc485f4927857a1fd2053c665097e196499880a713ed212e0ce83908b0f4f2c32c4247892200e20c6c0b1073e19949ec87f510ea48440ee82bd267e045c18784bf2812130a04cc113031a01b4123892701321b3a123c113031a02c4365806d06e20cec884824709263e342308152867702c4162849d0b0e4a0c7b4881f1dd9091e089818d00da4e1c64293651eca091a0c6c33b031a212a493c6b719b10876ab58d668133210c3e4883b236202646228a1319b1063603681130c0608740c695450aee34da301c39915921a8c30148d193521224525484b981a) (ReplayFast.packedGroup 6 0x4fdcadd87a5101a1804b9e8d5a878b0ed41d58d0e8743199c1cf82f9259e02ac6514355981a0874ad783a106aa0e8c1d58da7270d0d56ad781911b5a1b446ce80b10cda1ef415f825d07a61f0c3e0881122820d521d0c6ab032230341cf8dad0cda1bd4ad780b1043a0e541d383a10aee15bc1e990050f8e376439086850cde06341e29620874308746068395032236b4ad783a70d560e7c33686f50162063480283c51bc23dd41d043c5873e561c9ea90b10db643221d0cc0d032236b41cf80b10cda0bdc7c2825d032236b43688d9d267e516c20f94d4872b34e49c74383982e15dc5fe4253979615dc5e74191832219bc5708ab115a619c4a408ab4832306441c190010226094c5708ad315062ac43328385152e562c552956110aa1f2457081912d3a2a0a1c2c6bd076a0e821c1c19115062b8435e8ad315621ab43348383070a094c3819217152e0ed41ca83a18df6213c3d994432bd648921cacab120922b4a1c2cab115a64124570819115061af48fa438395c206445418ab115a62a941d5838304a640fc337914487072a940c88a8314de2b841d58ab10cd256ec802825d20862ad20d3c0b30bca095415e93ad086e18da0c8c19107060e5480041918322094c5218385034e40021c2c19104a62ac4334838515c10e565588ad30bca06b21c1c38314850e165588ad32c1219bc249935c8707064412981a7aa1e29ba0c8c191070a069c5708ad314862a948008ab114de09b47f78a970a4e0dae140830b20c5064635583831562064436d929283230e540d3900107420dac0c88a6e8743290c52d81a7200209a4185828120a90e565698ab10a4e2ac4570885d154a069c8008a43152e46fc53741a794862b4c1c18ab10cd22b844a08aa52ec60e542f39557156a40141d193c314de0c741c68c9d034e244c52d43958d560e0c55886690dea2b844a08aa50d8e190c36c86db156a40141d193c3063a0f14a7c438394de290c1c18a5b072e2a5c1ca83a10f92494457043a19baa09b48008ab115a620c41d04dd58706296c1cb8a97072a3fbc570438387062ad41ca8c9d1485353e1328dd4993b0994558849d1a9e400464e8dd5905220c46e2c79723621f24169961106620f4c1eb831903d23f842bb94989a9f1f545704c9d95622b4c1d0d0490d090e561c18aa507360e5464e8a9714860c5452d8ab515622b4cb0887a5101a53cc896900087070e0c552839b072a32745708a9714b60644800916504a649ac1328a4283232a5c52d8ab115a609cc91487a5101a290c48185fb083e175c0c843838de62b4c558838314b60e5c5378a9714860e847a68ae11a9e46fc8004d4f8d921bc437985e3292e410c7e38fb104f627221d0c6f30706296c1cb83d104a62ac4569849326ba19bc57093c322890e0e5218383058a0f441d086c91a9d36f678a8d938f8620a4b414383858a0f441d086ed0705353e53790012a1e094c78a87830f865c841e98289074657ca1c1c6c915620e0c5694c9d873a29ba528cc0d1b3a087464293872b7a56ba50cc6c50dbd20fe24692d1273d1b461cf86d124223e0c08b883e924f054c45b8564907f20fc2f28fb12f222b144938038907f10bc70546d1873e1b443569293056e1d9eae187068da35e44356839f252602c433585cb1f0e233a15bd791056e17947d89791073e1b449088f83022e1d9c3fa8593057a57723b3d7910c0a382c56246d18cd61ab41f5822d043e21d43029353138a516a15bc229056d1446a818a50882b10543b344d98da2541220ac83f09b2353c28884151b8927f63e489fc9133226409492f924612266058839f2422077c107947089b338c464e84d91b260e9c1e987c30f664bfc7c8818b055e286478988989b630e9c05892510f8646c43d992312abe3e425cbc6670c760afc35294ba95ef19ac574c2bf21d5226644c8e1a89b31d9c41f84d9143337b42be8dc4907f20fc71348998ae237b241fc5771bd91d9e574857f1bd9136638282312d1910566f68ac91c6d0fd607691dc877f3d3477a434d91323fd2123c561100d08ce3598dd52b2102ee0459328814715542cd4029845a038a002c02926e20b0405182a1239e091c2fa86ad0bca198c3b3869f0d5e1b3c8a888410f0e0d34b9b8d6901760bc413f805b00be014c01d823304ba0012119c5870ac90016ac281a51e124dc418e97c5077e0f4432a94c5092e038c072836904660fd408284151f563eb47c78faf000a129c6de4415882a136487690411de63dbc0fb81bf1fa5136620a84d9143220fc8149039206e529481d483f83d606fc41f4a199ea23d8c76097291ec120fe10b8fd30eda3ba476882ad300510568808f6b21e63bbc81e81bf266d0d3612386630bca1054a9893710582473c1df834d06d220fa20ad3710582028c01482470bca198c8e7958505e24db41a681ab1be654aa1a6c395045204f2123c0a326e20b0415083bf2a4a00a48e7828105e2028c332937105820c74be29585077e047450c869f0d3a0d346b4883f082a36c41234a1981464dc416087678542571a014c0a3239e0dac01486ad0c96187e1408e7506bb2bdc972413da2d609fa018d19d227d00a618e97c5239e0efc1ca83690062187c37a8415005228641fa883f0466125c0714029863a5f141df8369239e4dc430f84150146403432a82c1054204f41ae803100f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40fc33785e500de5824342882910621e5c3e482cf24a2025c4e18d8886bf095c24981910c0614241af922707890d7e129819104ae180c3ea835f290219bc79983a88a13351c2bb8d3086ab0d54642435f8322095c70786030d490d5613282930d9e564434696110f4a1e1c3cd9721055a0b2c1699405007a46aa149c26510763714421425784a644d412b826518c5095e631825300de35546d6819104ae0a4c19d89131fde58da19dc399063a068419a839104b30e8c157960284af094c0378d55226a36b40c895fd2d924bec3d2891307461e6c1cc81a12cf20e3a037c25700de096403682931b6e16d4008425984ae094c89a806f0d9600145378913107646c4b1f8c6284af0cec037819104b2094c162860304ae167466c8b17069e49ac5c68a8884af0cec037825704b20d5477696088677555c12bc06f04b23d0412b81910c06167489786b30cca124c0cf8e0d035209543678587055e20ec2b487b303164dbc58b42578322096403782572c123d04337819f1c1a0cea12bc25700de3894129950f04d2569464843559c4a543c664425784b241240378685105620f412b86d32b224b2212bd60900df01bc649806f139e318a037c25903220e74037835504ae0644b19860314850d5612c806f04a60d54b19903f0cde49cc5c8435583220e7412bc663128101be037967d032222946db406f832209641ce8355128258cc5468e0d032209641ce89412c66067c7a081a910060954337819104b20e744a096330926094c162860314860c548aa86530586095c28496eb13c21a7c105835f1c560e140374509ac66094c13983bf082a38ac28486b913551a9669685771a8516765a0857716750d561aa86652c650d56375825304b206441ce88a506aa00140d0859d07260a4c1d185832c6e469442791b12bfa44d21aac191114a094c1398913062a3c5489091350f0620a46dc86850d8a17ac154866f051254ca15bcca70aee32b212cc35b190a094c13295af056e09640cb42b7939e36b212cd26b117e0e54002938684a72034352819704a606441aa8259056e2b4c6ce46a58322094c1aa8259016219b415b839d0926067c7c681531e82249c27089c10dea1a9412a88b71041270634c86971af922de15e9546904319b42498153016221d49828821116e2792352c6a50d3a17cc32989c10fe9249e0588f8d033e124c40195750d461a9434b869d1f72249c4e09506878b3ef469542598322203460d83c5181a0d5430196090cde09624e7c8a5032120360c88355114a094a1aac25317da273cb198a6f107646c41aa891318c648cc91445b584ba22fc63143559b5a0644b9b806d2a0636da129c19104a616d46d684d90b6a244c1aa85b514de203441d4a6fac661b3c36986b51a4a4d9c2bc8dca93fb077c157956c901b46c4b198c63245209740088b6089b3068415f84d88b6b0d542da8253032e2a9440681908b6b27f41aa8253154a15dc2da8c512a1e4f724fec35504a62a944fe80990322362492d8a6f24b636240cb8191073e06849d88c931f0604a4107954093fb0d541298aa513fa362455a8d451506324a55ace2b1b1206441cf8db1192527f61aa8253156a27f40c8821d25761c1cb04915b0cde1a5c4014ab5954a0c7415f8ab495a73214a87835a956b06441cf87f5072209740d08f9d190927f61aa8253154a27f41d4950f168127f61298191156237944fe8c9495633ca48d14aa583221b446c2967d154a2ac45698d41156a323a569c1910da236741cf81a1066a3e0c71283a3041e48ea55ac1910da240244fec6d3248627f44214ab1954a06443688d851b3a33dc3018d4114b6323a552c1910da236146ce8577154a33dc3018d2b14b631ca552c57703221b44b3e8d851b3a2a5c36994b510860e8c3e4833513f634ac094924318e52a5e804967c8b6b16d42d9c5b70b6652aa2dad4e30b6a4ab21bed2310f3e486c18a839f0fea0abc1be97710316083c7c14a83ac66065c0c8839f03424ec419a8f8302520e8c10783d50f8646c4198826d172129be5218c9314b70e9444c4a439a5e15dc6a2425386aa0f140c88c0d17da180c1298bdf18360e9c52185832b924512521c355078a06446068bed0c06094c5ef83a728f90f165ff857718310e0e427820f04190d561e28bdf06aa2eac0c88bed0c06094c521825d15fe466c334904307064ee460d4a4383222fb430182531fde306a4e1c8030cca124c7c684bf089a0a2c3239756833f067c28c8fb8878b06441aa83c51e8202c40c686d129de20744e1803900be3e324e1c191078a063412587f0903309b4add480d816206342498f8d04ba054c20f8d868db333842bb8cfa878b44d40c896370db236dc33589c305262034a4b8db905222064a8183c4901b58dc4e182930322290cb6a85831019290e36c8a5b1b6d270e36c8db714de064490f8f4114861a9419089c30072296c53781910cd6525c7b44a5b9e8229bc48749c38cd60e7c055827d1385290e35586c714de487c335839f1486067c52d96290156270e2c982f900ba270a537c6492ea9296e13d827d2c51290e363839f0d56290c13d8b830bca2722521c64929cd1b6689a86d92c6e06441cf8c6304da35547f7891303420c7415f83909227244c6948d1a922715dc63846d9ac6e44d414986d918c52036a278d548b5716ac34446d984da) (ReplayFast.packedGroup 6 0x57476892130202413c98f907882bb42440ae908d099202747a881d3205201bc2d381b301e205cc2ac909282bb05742298ed082bb02747a881d32052073480d81e500de169c0d9909101e208643b887f30eda1cac909904f02024c7c22890be82031274259810109ed027603781b30b4e027484583411da20e54814815d2122039c85185090e5a42543b789ac82bb057480d839520520d04768809d211601bc1e384ab88c2424a1e3c09101ce06cc2d390a30e5a1dbc10c890103d2425484483b1917a41e20aec39520520d04768806f0b4e057494d43958682027484581b300de071c110823120360e540f683b10b86171c84a909327921d543b091f10aaa156c2cf908e87633b440738065010e424484b83b103261324228908c87633b4439390a2832707b4135875f0fc647a40c983b106660dcc1e39088868316d4255909100de0274845834102e6424c0d985a708a64234264855986aa079c7868531028a1da2255c09d08ca422a1a0c0e9019708ac814409d813a039c07485b51da10276037809d2126032c7e881730366169c76893372122171c8148f0d02bb0e143b640cb813a0574849409d813a3f441a080cb087b406c03785a721461cb43b7929b02ae40a21a0c09d1fa206cc07e82010682129c2519091138a423a1a0c0471386032e0ac8ed0813b011c0d9806f0b4e032c298852d211a42541a081c720523c343b58735013a12742519407211d0d062748047036601bc2d3901b03da04441a0849d013a1ccc39c875f0ede0654786855525a640a21a0d01b022207b402381b309560274399875f032a15548b08559211d032e037853b1396011c0d9843d0fba1ce406592fd013a4234848849d0946423c8b085550ece406c0f683408ecf06cca0381c7212a40a43ab8766887b06cc03785a722f21dbc8fb8f0d2036071c81440cb8806011c2d3895712ee10f484890950196170c814934d058a0c2483c49c3a146039c99949c1988a36624b1c1152fbd2506768807d214642fcbeb920f1ea1244e2508f5091e74b1483c41458fae09ac21e80150289203607880fd11961274259908f098e13dc3f7872b24262032284c0f1007a428c394872d0e6a1dbc04e93c72536127428448b788a2425a452c0f10fde1cac85192131ea22036827920f20f101fe768872b214601fc7a8880d217d2096a4892de904303f424e84a711963d42406d2352fad1e462cd85551da25b9439387cb299a423c27287912e32168a186c0fd061a41e23dbc1731da11e4eb72849f080a434c394476788b23b4239ec4df0a0d1b66bb485468d4b14c4329d2af214516d60b5902885d339e417484bb87d641e2174c05909760ba483c44a99e8a1e4a1d4c1631fa10d6e26684cb2132258c84a4257894e1cf2129c4a724824bf2028c051027108762988824832f260480d40fd81fa0d6a080c4c7211d03f606880d702020ea407e8ed1007a094c8498101043a42442dc87ed0e521cb439887350ede1fcc94d901b04ae422c0cb849d094212a20cbc21d2122039406a949b013a13dc7cd84c7032d095e07e8ed104a6424c01e87ed0e621fcc3948735043a42442dc810101aa129c97e91b72936095a2cec11106a90e96298835582b23f420dbc1b70aaa261480d425381fa04041aa80d101ae094c84683a5075340a44799078874b3d44768821d2122132407283850eda1fbc1d2908b075213dc94d849d0942142680d84a9a392423a1d4c21d0b6e42421d2c1c3266d094e22d909682030874848909504a616c40804253a12a0d541298f50820340a40809078872b055c7e8425384a6087484884cb01ca0e143f784a909ed0e1639590a286b73d441aac0f720f1095e7cd8197832e423a129ced101fb03f483c416782ce3f4210ec10520f1065e0d981b72036045ca5841919ca21bd2037c2570cca065c037825303220d54301821d2b5e0eac35e83851b3a3c6c1e996131c1e1f0c33785eb06b61e5c822865a870b064412b835500de1d9cb06435584ae065c0378355072a0e941c292bb1c4a34cc81f87b70cde20b21d2c3a9072b0d540cb806f043a56bc1ca8d9d074a1af497780712c250d5603781970666094c16285f506aa29421c2c4930cca0ed41c2866f133e19742c182af234a492ca21435586aa0ea60cb825700de343c284969d28964b1a1aac19704ae01bc1aa92bb074a48b46994355832e095c1c2866f0ce2267ca408355056f160ca274197832e30c40cb819104ae094c9c38603056e0ea4596972d074e1b621d4c19700de32f21afc4930cca200c6b4858721c21a642b484e124ea4a4a1aac06f17f1065e12b849d00de094c0c881b306be0874ad7835b07520d540cb43a986b6094c162806f06160ea41ca825703221aac4ef8c8504ca167414090550db60daa2cec36d0bca57341ad8253190a09941629055237a4db428d43c59a9e1a121d4c06f043a094c1d3972d19090d7e0c882570c0601bc1af8cd90b3a4f7492887c70f821c848a086852d6a19bca40912e86bf01bc12b84930cca1274129835f07524aec66482652452353c3d286850f3619bc7bb82ca87530d7c0c8825704a601bc1d483c51b0a09a467a94810bd619bc12a8685055e57fc41443c5833e199492883a70f8e597c39084f10d0a462433784332902193440143a98322095c12982c50c06124c9849155055e)) (q (ReplayFast.packedGroup 6 0x3e6c086929b0ade1fa22dac5b5040a158494b45b5a11a01447cd80fd212a07ac1aa93010f6d16762ce846f1da116762ce908d00a23e6c07e80ed0b6a1c9c396876f0ece06cc0df8f51110e158484a91b50f6f3f4410089c48ecf136c07e85070b4e16ec10c81eb212916d607680512e4e3e6a2cec0511f3611bc768803f01da3f342378ed101da01447cd901b03ca06d410c856f1301163e0288f9b093a12c4a4d8f508ab303f44e245498aaa167a26ac20f00a214ec0c1437389b6169c07e837313e640a220bc8d920f10dce0288f9b01fa07ac07481bf04321db44e291f304023f4429b9300856301447cd8045010e135403585a7021a07c40dd83a52126171c81480e925364d348ee876b058a1d840ca92d90aaa0dcc1588e530ffe41da1d2c0511f36043426a852b0b1e15542cf908b06b725dcb2492e286ab14ac29b81672125027645b809c82bb01447cd820903fe08147e89029203606d47864157ab020eb204ec54f01390546b72927d236d052e274814a828b0234263849f22c50276028809d087a061204ec09d02be045684590910b4e03f476896e50e621fcc8db908f012a138c95f409d80a210f40c44051813a051484580511fa204540a8909110420564768835b06a905460a880511fa204540ac83a51da1054607e809d00de13fc4658f510e5a1dbc0288fd10b4e055c814929b250e406a028c151211a051484581732126027403785a701fa014408b901b0a923b44021815d2122115c4a087270e5a09ac3b793c9212a13fc2e188cb20524a6c7a8415d8a923b440288151211a05148458e7902ba133420b90988a930544284d08d087b117c84b41b788b24232028c13b013a06dc21e80511da110f60b98075030d06de0a2908b013a01bc0db90950b864244410816b1da20d6cbf38f50836f06dc80d817321264f248bc872d074a05ac76843a5813a428c1aad7df1ea106de0a2908b036e42541aa816b1da20e9484884cb02b90e960a8908d01fa13744f94355836e05cc09d8151211a01bc2e78459030d06de0488151211a03f42749676835f010c3f64151813a06bc7a8815112c63f420a8c15101fa02740d78f512bea19b4037817321260514845843b0a6213fc84884bd08ee209480d816b022e542c9a741af82a201bc1aa84ff212105460b99093028a422c04e80fd11963d441d2908f094605447e881591da2246c85186530e4e14ac3e58157212a4bcc8148209036d05461d2908f099e03f404e88cb1ea2051484584a3008e100c0b9909300de169c298931725421f643ee85550ee645e43e7842523ee152480d8113022e26140a881ae874b03f404e88cb1ea20d54848843b02e6424c03785a7087a3f4429883a5230e170c81485092b2e406a284d3e9253510f60b99093028a422c04e81591da2428c39387d712ee425447e843c874b02740b99093028a422c03785a70a624c5c3ee91790f9e47dc2a4901b075a045ca6e435582e6424c0a2908b013a01bc2d384c9104203ac0ae84f71da21fbc0ac920512ae3f420a2c173028a42442328ed1013a4b2c7a888b7211a017484990a30e4e09ac09c8115022e3f4480d853123ed051645b908d02e6424c04e80fd09920d543f787eb0e560e9484785091ea2428c768815902d63f44814853103ce0512284c4b311950d5645b908d0ab205cc84984c909e2017404e806f0b4e167476880ef06aa142427b8f51211e127485184390e5a11f43b787cf0c0a0eb42a4852b0a6242547e8824702ae406c94d90288b3b05cc278806f247a23ca2acc1732126132404e80fd081a423c1d287ef0a123b440b5842b20524dac48991928a1301bc2d380ef06aa244c27b43a582e6424c04e806f0b4e481439589330a620e947e88ed102ae428c814880d1ea10d6e85187310fe61cb43b780e7013a01bc2d384f70996131c84a908f2a16025480d907925360d6c8144355813a4b2c84880fd119601bc2d380ef02010d0627480e282e7153c037415d813a01bc2d388212dca49f4424409d80de169c0d9809d1ea2074c0e69029203607940ae908b0682424407882190eda1cacb728ed106aa05cc849435580de02747a8850902ba422c1a0909103a640a40e6901b03ca169c0d980f104321db439596e51da21dc43f992050ed214ec2e783550ab242341d292de8ab315648b084f7093e423a1aac15d21160d04848809d1ea2074c81481cd2036079403785a7036603c410c876d0e565b94768876b0ec215548f883548ab3133426390990ab2423a284c15d21160d04848809d1ea2074c81481cd2036079403785a7036603c410c876d0e565b9476887710fe61da424e85090b9e4a5427b84cd21321566a69865521124c9c83b450982ba422c1a09091013a3d440e99029039a406c0f2806f0b4e06cc07882190eda1cacb7287b686830574845809d1ea2074c81481cd2036079403781b30b4e0d047688043078f03b47e6821886831164037908d09fe0574845840302e6424c035809d1ea2073480d808903ae015403780fd1cf202dc83c84b905c64f8c2e0904f20ee4254026824112ee1f642ce870c82bb02747a881d32052073480d81e5036601bc0ae8341072b119476843418b4e03b410c876d0e560d04909904e86835fcc83c415d813a3d440e99029039a406c0f281b300de169c84880f104321db43b8872b0fe6) (q (ReplayFast.packedGroup 6 0x42440b390290b6e074484880b921165b94396876f05ce059c81480f1012a03f40ae80e285cf059c81481d1212203c40288f9b212a07ac2d894b7042302e484580270eda1cacb728ed10e6602e4845876d0e565b947689205212a07be1aa92de83a3059c814802708aa16720b3c02701fa07447a8816709b612c420b41678172422c04a80fd212207bc768806501de5b943938167211a138c071862913e607f484a901b2112132c90081f1860a4e7432a909882cf009c1d4802703e202e484581ef1da25b94393826b01fa529c0b341f180a23e6c08583a883df05e401341d180a2009c05c8f9b03a2406c0dd81791da2422c02589c3093a16d20e8c96b004e058c7e88211212a01447cd810b0172422c07e9091032e423427189f2832f132408ad4a70a6e1d743f093168173009c04ec467212d009e08a8197004e114c8454027813a06cc0cb841309c60454013901b017242540f880511f3604340f78f5121264b8c3a5826b0ebe25f40ca8fd10aaa126c25890911c76074204ec19703de3d4408a804f01724254013901b212601447cd80fd016a12c42599091211616b429182e70a8a152c29686cb013a3f4455d815f036a40a2173c0511f3604343fd87f923a209ac971897d036a0b9a0cbc1ef1ea2045402780b9212a424c0288f9b01fa42342958197016a127425884b32122422c96f9707118d065e05c90952126423408a80511f36009c80d810d03660d6c12b908a822b02e484a8027203607bc7a89093090203f40cb909120f2136c25885c7263e423408a81b32e220e9208ac52b00a23e6c96583ad2116148c36c8976817301447cd8027203604340f78f51212602e424e84b10966424484583631da25b9407787290e9a1dcc0da88c7205242340c281150f210d8e05c81ef1ea212cc84584b12122127484980511f3610f484688c70f9a1f443eb87ef12ae464c173cfd103a3057c81440b989ca01447cd8027203604340f78f51212603f4173908b03a202e405b8bd10366008c76892e31bc6126c3a580bf0aaa4c0a0e8c0511f361394013901b03de3d4407e83630046013c24d8ed10aaa26040e84363804e07bc7a880fd016a014407e86290ec90b9e272802703de3d4402880fd1cf24fd49b5839f0eca0d1c0ff85c50b4507e62e1850683a318a481441b182be3b42013c09501fa009c84a84e52ced00d63e887ef2325009e01a909103de3d44849848100a23e6c2d680270362072481481eb01e208643b691f30ffa25f47e88201095e025407e80e28363009c0f78f51090200d48488197212616b42c180511f364d5c259908b0a462afc2e7815f1fa21cdc284402783de3d4424080352122065c02790930b5a132c04a80511f3603f40d99357093a12cc845804b0a4606c427b87ef240a1f443fe8977084610a42a5908d0802044c271802712620d8a0d8c0352122424c240819700a23e6c2d684cb01e240a40af8fd10a5a15d43df41979da203bc0cb403583de3d4424080fd1cf212c401a9095036206cc9ab94df1da2065c07690792052199c1f582e70b9654720d8c1b10ac639e407e81ef1ea200d484a84b121261564b9581f926ae4b2c8148ed10eae422a0d8ce7901fa07bc7a88035212a12c426d909300a23e6c443941b22c2126c0e4908b211a10047829028806b12c42b08205048e221c01a80230be207440d880b70cce3f642e0922083df07bc81484bb212a01447cd81bf008a424c26a82090ab107be849809500a23e6c3b38ed101ce428c1b9901b0376378c0f780450a92422a1b9c76709020dcc84a856122be163a3b3c58f0e7311c484b473792fa45ec4bb458f80a23e6c0e28044897712041b980511f36424c07481eb037e16bc022821908ca1db4845920512ee06da1b9ced101ce065a158c4e922c212740288f9b0b4a057410281ff04161dac3b48771203640a484487350fe606d42c79327212241dc32a84f7099a42620cbd093211e02540288f9b1da200fc07e82b1212216b426580790e4e1cb439887d704d61f3c3f9897d09ee3f4424e84af06e6422c4bb908d032e4582257c5ad211e01447cd84e3211a14ac290854486e7424c15890910b5a3b4426580511f3600fc03c87310fe613dc24e872704d625f47e8809501fa50640cbc55501c601447cd81fb0402065c81442b19da203f426d82b10a0e01447cd803f01fa39e424e84b1095e3d444e181b3037e06ec814901b09765472158c4ff212601447cd8ed1007e0ac403b87270fae0dcc39b908a86e7118c84b42b19da21ce423190bf2fae113498f908d1ea20dcc158901a8e73424c0288f9b007e422c03c87270fae1cde4bb908d0b8f115c84b4425a55e01e2022c0451da220dc186c2c506190116022825788d6425a0b3c62921290116848908b25fa1cdc3a793371da201447cd80450b8e424c12b851d02ce04bc212873388ba4232212d2fd0e6e1f449028733094e021c035840325be19f421287090d7e098c18b89aa82cf01447cd810b02cd095e97e87370e9e03ac0228257002a04c22e3d2fd0e6e1d3c075852325c6005412b41ef80a23e6c0dd810d0e4e1d7c0f781948b6b01447cd901b03763b4407380fd21164cdc6f190912126136c20bc5c70a0d07be0f881ef212a42242728416895b127425684b10b1e422c7a887370e7247cc3b78767203611642da476780a2) (ReplayFast.packedGroup 6 0x40a404680fd0942127c7a8908b00b203d49fa92a50366406c0f6801301de3b4483c817905b20b8c8499077209e14c4000824125d9004e0f680511f36042c846800b2052009c84780130eaa47cc3b08d01032a156c84a81ff11a613b484c82ff20f20b6483b401383da01447cd810b004e423c84684cf00d6002c814808d2602529c2989095212607fc0bc8ed1007e01e417481930e4d002e0058013212216c40788027211e13440288f9b006a423403f908b0096101424f815109ee3b443f7845d0fa2227c849407f806a22dc84640358026052c7a8800b212216c407881eb004e423c07e840700fe422c01a90930a56037c3ee92050ede1fbc080904680ff009c84784070016004c84885b101e2134424f815109ee3b443f7809b240a037a01ac01302963d4400590910b6203c40f580fd08d2119c03f876d0fde040410c40138026422c013908f0016023426881eb006a024439c8ed081370d540054035806a002c2e3908d0a56059c8494035818200d476880511f36004c845804b004e423c00584d100f21c9c39687d70f9e4c5c8468455212616bc9df4035804e423c009908b080a002c0288f9b08b211bc8468f052125004e2558013001607ac0288f9b0b5e0e5401f83c6802701447cd81b3037e4b2c7a8400b804e423c00584cf098e42348488013089a422a009d095013a009c847800b212601447cd80131da200fc3f687290ee6131407e8523080a108c25184831ea2260404781ee8027009c847800b099e423426381d08017004c84c8035211207a404e9093212a009c847808d00a23e6c07e800b1da200fc07687ed03b21ca4396939d0e6a1dbc83c89f703ca05741028f510b72406c16c9091036a378c940908a8017004c84c80352112027484a820f00a203f40f8800b01364e740c189f6801702748498027211e01447cd8067001601ac7e8908d036e4244229908b0a46127c0d541b780d606da0f8d095013a083c02880f101d242447a89079011e048c0c1c2090305026e84a8013213213b401a908903d202748498027211e02340288f9b01fa1d043f187350ed207947a8808f013606d40f7d6772035026e0f48027211e02343f18769208e026a0f2c1e900a23e6c0df814b26c2085c162907907a20c220ecc06503c9004e0ec8f51029601447cd80e90026422c01a9089060a07a4013908f011a1134846806b0e821cd4186936083b300d4844830503d2009c847808d00a23e6c0ec8ed100ca00fc07681e5a3da1fb20ecc013211600d48448305013a424c229908d00d60764232909083b307a4013908f011a03f407885b9266a47743f98101836604049b54013806a422418281e9013a424c013908f011a01447cd852301223b440098067001601ac7e8908d0356127c0e8c459212106ae013908f080a01447cd804b08461f343e987cb0e8612140988555036606d4aa9901a8027009c847808d013a424c01a908903d20c140488ed1002603c404dc7392121004e013908f011a07a418280911da210140288f9b0a46012c13787410e9e1f449058423093a128c7a8804f26ae2f440d982c525c641e400993e3069641da048c06501da47b40d74035813a083c028818900a23e6c04e90930136422c2919095004e423c07e80352132534c4608f510122128c7f0810d203500d60288f9b0136422c0259095041603f401a84df11ba41dc1078027211e0bfc83c88bd0122023c80d81d910ce3d4442b84a30e39026e01a839501da01447cd803f212a00d43f687290e6a06ac7a881bf01360b149a390788357023c1d84035813a424c84a8027211e01447cd80fd2122052c07885b91ea2023c4609099006a3b4401f81510fda422c393873100b21e2c3f99079020202dc9f1931f058a41dc8278241069500d60a58f51013a424c8489095004e423c0288f9b0356423412b908b093e00d424f88c6835703f4047820b0681027604e9094829701447cd81bf0089027604e814b013a422c013908f0b4e16ec84881511da211cc84b414b8296059e23690968297422c013908f2122425c2398ed12dca1c9c3e580a3299902e639387cb090d009e0288f9b004e059c814814b1ea206fc022845502963d440b3902900a23e6c0df80450172422c02580270b3a127425689c31da1052e0b39029029642540f581ab096242440a581e5036606ac258909102ce40a40a590950b62132c0e8908d01e2127401384f708ba2294768414b83a242340b39029035612c484880f1004e01447cd814b08ba406c76889810aaa48e415841e582ce40a40789095042216c410c414b840a052a0e8c0511f36059c81482e7203606d40f2808903de07440d584b12122025407e835b01c6082c0f8908886b7132403580f10b6e4772173c1d118be07be0d584b1212202e484584c902ce40a4078849d212a08440f585b1043213dc0d987ef114a48140f78ed083a306ac25890910992059c81480f1093a01447cd84e50916425410881eb0b62086427b81b3036a1fac80d91b52aa63f420d5c167205202e484580511f3603f40e8909101e20b9c07084c509c61394273908d212a084484c81eb0b6208640d981b526ae02d480d8ed1003e5b949ad81ab0e4e155440286710b210b9e17380271cf20d6c768935717a20e7c1b185bd068d0d8e1ad8ed117a24d5c173816700a253143b2435b83a2)))) (q (q (ReplayFast.packedGroup 6 0xccc140906313e2001c1eb90330f8a1f1c0b6816102ee20f43908fa91fc63b8c367804902161ad40a391790e5a011403b80ef0d11011618590bf206605847f18371000e009c140906313e20114308833302ee3b8c1eb87c5107a1b3c35a816d1f52042c0a3875b239a5e048428343219207cc8f980670f8e1c84602826500e61a2449d80ef13dd01161409063008a0f5c3e2883d0d9e1acc60e9667192d011619990bf008a3b8c0b881651f523f8c41981e723e61db40258b950d664f340e0904680970a04831804b183a099464b404ba17e3b8c0b88fa902ca3f8c419875523a245e408580670502418c02486b32b22210441c878705560a340258bad120e0ca438985df0d26143c544404b83824d02022c20f217e0a04831853b00ea019402080ed006a06047f1812903ce0114144834327f24324854808b05fa012c0288c970d6647d433981d880a309041328c1d0d665644a4488410f1a1a3c40a909e80972e5442686b30ce647d2022c07528fe42145ca94a112b500d61998349068a4214b0c90c8804f001c01389f10da6210c3e483d7296a07a442087210f0e20ec3cb94e30d0a16dc2668305008a4ecc01a806912725c84466403581e200d2022c0f1120a241c01ac04b0e91009e140830b02e6417a003c30b05020d747b2806f004e0c2c82a83710666184401a8bb1160a2f94488890d1846259c3c187c310520ab415483d707a61a1434480ed060207a433b89ef03b21dec0034035861641541b883330c2200d45ac8c5b1e2a01143c1882923ca0ab4344872701de5b94b939482806b169c01a88d7163a236c78a8f330f8620a45cd83d707a61a2433c867703d203c499a804ba3ba1fcc2c084f6806b153c82f85a70666184401a857f0a9620048e68c77008b3c544098783280a0aa201ac5a7008a3c544098783055a022c0328034808b153c82f90631cda251c53a8c770ae215f4290851f191631a47ca905929aa17b402e813508a219bc9248038806b3c5479988130f061f0c41482ff055a0f5c1e9868901de07a426691dc804f0a041ae830b20aa0dc460f8c991b1e43bc5728e2f1fde37a46a585710676385a009c99b2829002e5bb8a5519c10006000800b116e422a005c013212601447cd800b1da200fc0008027211e148c3c985c72121004e0058ed10002009c8478455089e424403f908a801710f4000c00b205200040af8ed100a23e6c01f8045006a06cc0098027211e4234203806b001640a40468e790ca624cc77e8f510fc247440e48731203601f4086870d025e41e412f9343209e015c25c4045801640a48488001008a03bc0d84045804e423c009908d12661f84398800b205200040288f9b2e4e06c201ac013000242340059029004e423c0288f9b006a42440af8ed1007e03bc21240358026002c8148001004e423c846840700a23e6c07e815f1da2058c01f90930ca63d444998efd25961f743b9908b0f9e231c291849d02ae151a009c00b205200040fd908d006a424c29590950096026c84680352126000400590290026012c0af8ed100a23e6c01f80fd03f608ec294852f004e423c20384cf00d6023404880ef008a422c03c85410a7a1c9c39487d70e6a474486d805902aa4e4400f810920361c24099811b0bc20c5c7a88693106a03d4ad6879f0f56217419e8cde80b34234000800b2052004c0af8ed1004e423c0288f9b007e03bc03c87270e521cd43e584cf0122422c203814f00b23d4407a849d090d01660059029000207ec8468027211e01447cd811b0942406c89292f28097423401a90930a564254009800b20520004013908f099e169c2e19091036201160059029004e423c0288f9b007e03bc0a8807921161cc43f984f7093a128407a8f50806b002c81481630001004e00590290002058c0098ed10366002c814908d212614ac84a80350456002c814800103f601143168f5121220164048908a806b423401a800b205200040fd8027009650049c8856b212614ac2cd90948097002c814800103f6004c84690930a56425401a8ed100a23e6c01f81b3004e423c203806b011a053c02580451ea2023c0e4901b021a18b4848847701de103c03c82bb007101160059029000207ec316804480974234849852b212a004c76880511f3600fc0d980fd00963d4402289c309be4a8a025c00b20524234849852b212a009c0e4856b0b3500d600580ca8027002c814815f0003423400590291fa2004c000853102f2424a000c027211e42340008933004e423c20384cf2925004e7e8908d004e423c0288f9b1da200fc00980351265004e0258ed100023f4484685370a62425484980511f3600fc013908f211a101c2678013212203bc05c8078802742340059029004e423c8af80130aaa12dc9798f51070a1f9a025c0511f363b447e8810b004e423c84684cf001640a484581150096425429881ff212616fc048809b8c5a4242048c027211e01feb7287270f964bc2009c00b205216fc07e873c800301447cd8fd10216009c847908d099e002c81480fd093a000484880132116045484a84df03f1012e0259317006b1f743f091790e622adc98040139fa20004848908d00263d4401a82571da100d6013908f08c21a9484940139fa20004848800b205239e483c805909724d0a000c49d00a23e6c0858027211e4234203806b0016) (q (ReplayFast.packedGroup 6 0x1c35a800d279a27c40158aef0b6600fa015c0070d6a0c2c006804b004e4f344f8828104d2011486e90bb0c9605c42d99133182a18ac0154045801a09a400386b50d9e210c3e489f10a8201141e9404b80a20032022c00d000e1ad48fa83050d9e210c3e493cd099a30542a789f1074613c457788e111c60a0460a83d7041e03c499a85cf0fe6160c27b950d093a0eb42b9944f243a3c445ce8335173d00fe4f88269115a22a401f80350d6a1b3c8fa95c11086133418287c907ae03c499a87f32d8613da015c02b007f4f3435a8034805700ac04c8dde80572bbc364854f0056543403a91a32c12210433787870bd65a04155402b89e22bbc47088e308ee107c36482610c2254348d1960910762104421866f099a19e440887870f9217ac2fc92510c82176c14482ab01de484c393878b0fae1f8c15c843f075e429c85a802b218900d65898269174d009e00386cf10861f2400693cd05020c2c013864b1eca42fc7d4803506e1009e9e691f5099a0a043088017004e0dc404c8113217e4fac06e90bb0a823052013c6cf10861f249e68027217e3ea401ac049006a05dc0be8165206643747f185b901e214fc01f40359f5242fc1998ee301de484c01a87271fc6011413590dd106605ec8194027866627c430886cf10764f348fa80270096015402c80512252060202cc4cd00b205a49f54059a1763b841a480ef213a420a02ac43b0d921b3c42187c9107620449e684f123ea19bc29d8541008a11dc60a814f083e17e42eb864128460d2419f829d1d060624208822b007210cc605404b8666012c29f8f1915f20d3c588404b809601462a78afe8097184477090d101de18ac3ac9082808b27c429d95930301009e235847308be009c7d190b521a201240bb81650a8214fc8178fff1fba00fe0e0944c804f009c85990cd02ca14c47ed40278bee19f43ec87dd23a245e4013804502ca42ec01f8f9e808b3f7c7bf803f8a5220d4087832929e1009e2988fa7217620cc0bb9030802f1b3c41d881120aa418c300915306e2177419980151d9a05f422f816520be416c2988fca802b184426680ef26b65b9482d87270c56479492e904c801b001c140830b004e01143258611001a00541b88333002e409c0b6816102ee3e547e58ecd007e1ad436788430f920f5ca34403f821600fcbc191790e5a01e405f80c327ce3fec22b905a802f001c013800d13e20f5c3e187c5107a1b3c34686b5002e14845444017a362005a00ac2810616415481689f107ae1f0c3e291b1107a1b3c34686b5002a04a400bc32d18f9005614090551f3e005460a8543151100561158a5d151204ac63e400d808a192c3088027000e0a04185804b00b201ac1b8800d1d9a01443f687270e521f5c8f28773002a3f2c1a4815b068a41347ca905706020a6c00b8f2d20b2118c228905d1046416a00ac7ed0e521dcc393826b0c0e5fac99e801520b614fc228842720b10146021803f20b23e54231845102b6417482d821d1f9500364f8800d04ce2c041388b18801b01ac10786110a7600340c08349068a014407687ed0eb21ca439687311f3241ec3b9876f0fe607a402a908108c6115c83e8aad20fd0156107828109e20172028c20f05023b147678ed7047e07a4180829b0ef21df43c087730ede1fcc02880551dbe01762dc9047182a06cc9a783ad0b0612747bc914309ed015623184571db22ab476d40519d8a03c476f846300a23b62006c00d01ca03c407480ed042a3b7c75f8c1500aa13fc05b400d80d6056c308800d00ba019c7638ee51db61894bf585311d9e1d6c3ae823f239a1f84a72829a80cf18443f687590e4e09ac033862521ae5fac7f240679f9e5fac83f405d8c22188c3158ee50eb2421a006c06b02b618440068ec703ce028476d84511db2079c033820f08ae18ac2248edf1d9e16e42668303182a05145b7934f1dba317c765400d82b618443f687590e4e1ca4395826b0ee6003403b805d08ae18ac83e84a5210101de26b97eb26b63f6a02ec7ed0e521dcc393826b21963f7499e86070a7e5782006c26b0c221d64032815b0a76118c228805d20fe433c7ee834303ce4cf43038f8b001a27ba02ec7d70c220172035c6110502415476a804101da1fb43ac872700021f5c312862b218242d402ec06b1fad0166107853b05020ccc35b83710d9e41540c48ed51082210c4f8812900ca010407687ed0e421f2444a872b07a624ec0f491f513de1a22025c0450c961844140830b08d611c422f805906e20ccc0254059a0aa42cc85c90b5009a408c33e84031eb61f649738bd080970114235802705020c2c0b8816500963f2c7bf8fdb00a3148c544404b8616011422f817108e211ac3258611004e0a0402588330eba1f84028905920ba19f482d405190661d548e8810b004e0124028404b9f423e8c7d28fe90cf90116013800705020c2c83190bf06e20ccc022804b00ba3f8c03b817100b23ea203bc281217e01747f1906304ce3b8c07683330502418c03c872704d64cf4035c53f151101761a4816528fd0166133810b10661d548e880518a420142025c333217e0a04831853b16022c64138804b1dc605c40b28fa91fc6042c419875523a22dec29f8051838204c2025c20f066642fc03a80ed006a01dc0c08fe30e4e04a40f3826b267a050c35a83192911011618590bf06e2) (ReplayFast.packedGroup 6 0x2532174c9350ae224ba0eac13301190456043808b022a0b3a001c08d00060754099887083ab000c43581cf10ca217c1898087011609941fe41cf839e000c0ea85750afe2742133d571295d075644585711105073e0e780031142073c2bf89e8839f075418482670006073a0eac2670af6075216cc973021e26fa0eac2670006075429382d883ab000c133887703aa22243dc884485cf000c18482e684cf000c184826705cf21ec2bf899c84cf199c046800304ce0e5c2939565137a160444742678006099c16ac8770afe25e2133c06f0112022c9bd87b910aa5ad442d96930119075600183090112022c43b937b10f5073e2bd887a811b0b54001c00305d202343ca921b0612000c4d7806f0112022c517937b13262b240ea89c6811b000c04693b312210236184808d09b2000c0e78a06848f18c442d408d80060c244d7808d010e264c0e78a07145e0e9c12389c70162124c7b892590a25091e00181d58afa278a0e7c2e70007000c03741cb8112022c0e58914839b099445c41cb929a5c8c46f411d92e2540449140c582960a1a05ec0a5015602c426c8199033a0afc02e82672971000e838830924460474b4c800329ea083c19d857d0b861bcc0448329133a27a4bc58978800714142a696930e02169c0d985d1201e072c0e6800308e205c48b4400380061584123841b006e400ca038117017a021c04585950cc6194432791972b9a3af47a58f571eb20a8c84e8f4e8007000c062808d010e3d1c1e38ec283971534282900f0de607845e88969003e1c042e88205240e060208ed6992d2615343809565039613f40ea85d1067e073c102811d030211c436f85a50d3a1584870411d823a481a19fc7010a9a17441cc9693067e075c5e88969003e06041049206867f216c044808701163cc428991550caa3cbc79f86151e72115c79e41d589fa021446741cbaaca0e6442d87010d560224043808b20c21734adb822f03aa072c798851313ee455479f8f2f0c2a403479c433da6f6253219dc0870116266447882cf2cfe0f5a194d5650e0219944da857307262742184c14513c60c242bf889a863356ac18b4309861201bcb58869913c615f42b889c7140e21cc9cd43178cce0afc40743098612236a186d4ff2b961e62184c91100de0ef450f808b1026251217fd6b10d3618ea174ca0705cf15c44f142d98af615e443e42d5913615fc4f142bb8bea0ae636580068563199c003429d85023e5a146c093012a036c501427584ce0a12137d26f05f109ae1d593d684cf00dc33385f3057a0982131c039124255ca130c65b282e197a12fc05f00a611da12bd26307fd090e72486f4813f2fec04f421d8492569a0a2c36f028908660349106842f5abc62442159b5208462be8dce8407455c03741fbada21a120fcc39b07ee0b54a9a41f38afe2baa0f8d43118e90516381806f046e05120f7c8c107f507b66e9857d1b5507ae91b8a6c83cb552436741d9a8e63baa0e8c8f91bf626220e4c6c52d2107161cf8346834f1b440d341c38d6e06fe41e86ce836f464441e904b065506d61da962c8363204413685fe83571bac8a5970a821f5e440874017873e005a0cac663107d064e3069446831301a447b4183873212220abc69d02ad05e6199809882eb17bc80e40338cfe00ca0b4c6671fd9059e1f795f682bb47ac1ff41578d2e245a0a7c5f1079d052e2f5864c828f1c040a2ca1b0aa25ddc83085d108e255ba028c31d00a22cf20a1c6b1026104cebbb806e808b1b74331804482631b3c41d88410f2e1c84038c2cb00e21a12097c42d136d046e08d827305a604bc0e28330825f46c43e181c307ad046e13981158f321e6c8c887c725620cc2087c0512569042613682ad12ce1e0a080d1b127ed03ae075825281fb13c489840f586be06b2076c811178d03a63218a1881bf5a4c03740dd800a01b2065c5e328de03048fe40c394f20cc2060d7350c1502fe35c9612817746f493394e881730b7493340b787825112050cbd518460e9c5f2409da25656fa04dcb9d16122bc41398b2e812354345cc8c2104ca326a03fc35d20d901de1ab94bc80d710dc21783990c06068449092090456463c1c8957104062372033c5eb10dd017677a886280b3133405d4055a8420042028c5e5050e09ec13e9793093200e2025c503237101162f18609089e49b201fc39f016227f43fa40358d66202c30c40278ce22a1a00bc0ab05e900561b29228801b1aecb09400786160a040138035000e00341a7905506e20ccc8318f652b4a0054300905927a25354a54881708a211ac35a84cd0f12416c7668b13088203bc15487df0fc20c0c8e687310c3500561a780150bba454c2fd86b5102e1e243ce8b130552090c1654015a0aa0dc41999063002e1a2c35a85fb102e20443c488290d0a1a2400a803e802f41541b8833320c61b3c8fa93cd1082005c00a8787007f0ab45894035800e00340138f9d006a0a04003802706162e9482f853f174d00d6013800d000e0a0429d94950d164f441858f9d174a149482a81751f2900ae2d3806e804f009c0068007006a0d3c57d402793e2003400386b50d9e47d49e6883b1072210c26684f1102246c43fb87c9004e04a4015834f04c609d44b0826d07ae570445388a32912083c07881e9060a2bfc3478691063247849a785f90e2a160c20185388057))) (q (ReplayFast.packedGroup 6 0xd160f688430f9249446d38c4283db1b3c35a91a31906468c36786b5068a468c36786b30d6a3824aab81ec868b381ca878b80868309f47d8801084330f5c1e982d303d227aa0dbc25d036e1e6441580708007000c10c433f80065fa219ec00307e90cee00191dc8653000c99a431980061dfa186c0030c25006600180188613000c38642ff80061c5a0e1c0030e1d006e0e18e9c8027004c32282ff29cd004e00180130c8a178c35686c90c220ccc223863500024ae403486632f22539c4bd80c103262b144cd926722063bc40658e11215a03bc2ae856305f6501488692032041004e32286c929ae006c22385e30c8a18e4aab86ad0cc65e449cf80c1002618dc8b042ff8c8a178cbab802d1de205d4aab86ad0d92198cbc892d51d92030409789d90026243c4e481250232126c13090211f66384493482c5145a3db2174d61708290b461688dd685cf2a542c08d1885b319ac8fd42d581ae24b2168c57f15a9099e1338ad6859b338c6d942c99e162e22163c03f235227ea155c3e70595099e2bf8dda839b075470f8ddd039a386432490172b9d0756646947904ce0754b218c1284cf075460982671bf21b3c41d91b10f2e0cc491481291a7e0e6411581e1012e0b4a133d63d1c2507560ea8e191bba573c368857f15b1091e1cc9564839b073470f8c8d03ab543c5c541cd991a2e2c13681cd00de1494b498f251c3907363558f0b1a7e01bca3c95cf0e02277a0e5ce6d058e39fa0e1d7731c91069e0498909223d050690c864a823b4864008411589be59da05bc39d0782066405b81db03ba28349f292aa811b1af4a8c405d857e17ac02e83192d65022e094803e81130e0cb4a406b80d201941554003800601ac41d808880d701ac0018089a346045436740878cca12341ed8658810b043c59e406b8f66021404681c300d626d416a89790a4e021c28889da810f01ac04689b50386210c3e481d480d720e48a0808d0386210c3e491b1010e022c2b881a703960974035808905d204742bf8331057e222c09480b11f0a48448b38f528113097429380890a4e124c3d991b110220cac0e682cd0d1e05049a9406b8ae21ecc03583d1137224a4a80857f12e6136443e41cb8ae21ecc03583d10006072c1d689b909b225cca808928839715c40e58a0103ab000c035811d21f602620e5c06b07a2124c2938089039a21d499f815281131ecc035808901160cf448e41a78ae2070c3d98003010a075436881cb256a04740e681a7129907562fa89291372540416c41cb8da209ec13e85e5010a144408e82470c6e02cc7e393a71ad1070e0e581d504ba0b240e1826685931e5c043808b059223d20e5c797010e072c16888f51ef6230a168c1cb0f2e021c045826729fe3dec456426791e2238c2b888ff0f6654042bf88eb19f221920eac7b3000600440e181d483971e5c043808b04cd02360e5808c84cf0b3c483408d8afa12743d991b10f2e000c04289db0022097404688f5125e5634a80895900a225e20e5c49d107245043d9879700d6000c043808b0afa072c089895913d244ecab089790cde099c47a82d104d2230a133c06b07a2199c15f813f09b2099a0e5c57d13d215f442187c90f6601ac1e88089010e022c9bd89790396160444184d9222a23d4094954d125d072e2b989d0822b1ad44ff406b800601ac08a86b70d6a257208ac003022a1b3a035c003022a468c4a6806b000a0bfc1738003022a468c044808b132e54e40e5959104ba19aca23885a85ff000c08a91a300d603744a680890116237c4cb826d2a710b9e001811505ce1ad44fa42e78d9e000a16ad501125d07363d9950103990b3649d9501131504763d982e9059a540408e42cd8f6625e4a8082e8823b15c44c1411580d6045408e42478f66022404582cd12323dcc48e411d90760474001806d107245043d98085048e259451186b70612262c15f82e705aa0e8c1ec82ff0162283c2bc89be85ab1bec9ef82d486130224045837e85cf224c2bf89da85ab19bcb10885a859b1ecca8082d4848f073c08e41cd8afe21da08ec00300da20ec3d981cd120e239c08e801103ab238c47a95010afe15c4475886519f223fa08ec83b23620974ac688e2822b20ec3cb808701160b3c41d806b022a1ecc08e8005107607543d9950112f201bc3d995010ae2260c00196b10d321a5c4cb91f90afa25ca0eac003125e15c449a806f2d621a6434b894d23f215f4494411d80060374475950111c5045641d81150f2e021c045811d039e0b3c47141cfaf7e01ba08ec83b022a001408e41cd9076070e3cb93b2823b198c3d9950105aa1ab410141158f6624eca80800513150236043808b059901ae491806b11de021c045808d10761e5c0e682d080d701ac001808d107245044d981151b4e0e8c8a293df048d0456046883b0f660472046c0030d9e1ad44d0406b924625540018085010e022c08a88ef011a269c0e187990f6a0b4408e825d0022164c4ce857f0ae221ec03589a2822b25540018085039e269c0e187b5023a48544cc810f0229073e00189550d6e044c04c86cf133220ec3d9811d09b204562b989a2811b021c045830c80070b9c0468003039e15fc47a408d811a000c2bf88c2811b02340ea811504ba099448c826929ea24ec821885b1e36253208ac003022a021c04582c90f361f1c0ea89192d3a) (q (ReplayFast.packedGroup 6 0x1ba00dd23f07da01ec00d81631c69006e0af845f08e605ac72b8e991d3a14c400d416384520f8c1f686ad0d361bc437486ef02c639bcbbe828129de07e4a6e8e3f058a261c1218837037639820b1c23707c60fb403d86950d361bc437486ef02ce3a74233845b08da05bc0b18e971d323a6c1218e5706c2100c26480ef02160c349ad80010c220a920b3c6ad0d56270456f8e2304da4024702415d9b8215f46f4407b87fa0fdc0a7807b06fe05741fa83cf1d6e0fbc98e83ea82bb0f9c1628ead0d2e1a5434d896f065e0574308863d238e40ac14f8e751d0208f40b382091d460bf41ba82b51cc61e3c1029391240a3adc9a28e5e84130f7474f41678d5a1aac6a58c4b04da2d1a0aec6ab082a0a943408e7d0c2a3ae20a7c3fd00de0c3c2a786ad0de21ba4671823702ba28ac0c781670b3208141ad91df09dd01ee1ff86970dde1bc4374806f263a338c11b854f105e1164515815d21be5b8c0a7820906d2098403d83d9205638e47518e5f1c86285ca518e7c87ff0fdc1fecef900dd0fde947924701c50f3e07080d70d2e1bbc09183ce87eb1a5c37795f087df1a6481a43eb8d5a1aac2c243e78d5a1aac30f43db8ce233fa1ecc6ad23750f3e4e28658878f19b4058848f085613021e0c06f07630adc4c743a992ce364a163c129058d022633886b9074e0224b5a43a5814a02ac6d3831d22564e8cad5819d03510e56a13820f074e155a1c9c25d00e10e161de806e87073d540da437f86d23a7a1b9c30b20a90dbe36083d3234246620f2c57f1531047636583710002079408e43658126025499843638646444a1a7d19f14da0d3c6e6435f8a2202120f2c045117e29ec660812b0d66079211cc61521e901fe140807e844f08e4113893f2b6a18a49d7435b85c60bc2172c8b51e8a0b94a0f43558d7e2dfa08ec11d16190856914940e84272c6c9148b44842308541088e0304261b441aa42118422105463f950f16f90846099821086b34834a02435586b62b3a108ce0919ce0d546bb8c7f04260d646fe82111b5219b404c84150d561c049c58d3514b62b3c78788550aa254242c185d1041e59640dec1bd0f610d6667383590af236a21accc7f06b20d546bb8213109e21548d887c914265754567435986aa35dc1d592c72ece37d2109cc7f06aa35dc60382131c060d3c20a83590e0236f46fe43598426380c603827306aa35dc7048fef1a6a046c567834f082a1aac4ef821484270d546bb8c0704260d64bbb8ce716fa31fc13295bb1c11084e603821306b30d9420a42139bfa301c1098acf0eea339c1aa8d7716fa31fc132831325f65b24155856f074634d4157858d1be9084e5be82130eea339a109c3551aee37f4109835918fd0d560a28c7f06aa380c1af841506aa380c03681ed107646c41b14355882a31fc1aa8c0700565efc6fe436586aa31fa1b1d229000a34d21afc26d16f90d6e2bf8dce86b3518cafe43559b9e0d540f6883b236248a42b8857d0afe34d46fa8da919f22b3a1aac26516f90d0e02283431ade0d546b68359002635aa1accc51068651846b7435786b20d5c6b58bdb008a2d34185826905020db482a435986ae35ac5ed8d6f069e31421abc3551ada01141ab80131add0d5e02283551ada190c185836d217d0d561aa86711ae10d56022834b026635ba1a5c71f03d90d0e099804483730e640dc434180de05d632186c5142101161a08d6f008a1c040374045868235bc0ba86491ae232dc6b286c3169a01140379693142235b4350869d048a300c1d1954b105a214c37c858b1ace3c0c54e4045868235bc6b88671008a07246b64045868235bc0ba8d710ce235b402286e0868305d402a825d196e22fc62841759ad605d46b78d71068235b465b86b70d9e21043908c51069e2f6c5a696071fee34221a0ccb70d6e1b3c420881511922d320bac17501be35b20bacd6b196e3144b298b4c823b4ef461340cba3625e6c8cf8a6d2c7e290204ec57d2c99014692893da8027027402885e3023a004c322955702ea1b24065831d274e46f49b6851b06821ab47088359286d0d060ba85e3023a004caab805101960da41cc8a9c819707b441d91b104ba0da49148d090afa341a04ec17503da20ec8d885e3023a09749149557013a5ee44ba409d8cd6178c097811d04f60d0402880132aae1ab44cd863706d23562028c17503da20ec8d885e3023a097491486452aae1ab4364832b06620c44094809d0cd60d0413d819300de153cbc8805113ba2724a2f822b2e2d02762f181ed107646c408e825d02ea0cac18893a7066204a41e892290d9601bc1a1857d0b02555c32285e30cc603043648ec925aa5e443568e110196499c80185630e16341404e82252a6e2a421a1d5570c8a01bc2f18663018207b441d91b1023a09740ba832b06224e9c3648ec92f2248a43568e110196499c801856311021c2c04e866f17922fccb9f417580de19140ba83a30bc61b24aab8013068618e4337914518f505d6aab834b0022178c35686c92b66448c19a86632f22495424c864525aa0304498899b1392400c0ba844f089a5bd21a5c34b2aae56ca1a5c5e30682555c35686c903da210c3e4834b2f7e0d54492891f24a2253a1aad7bf002209ec2f183410d5a1b240f6883b0f66272431b831112624e04891849918c248ac2b5434b863a5ee44d280371391) (ReplayFast.packedGroup 6 0x44dc00e88430f920d3c87d979a805b00740f58ad4803b032c081810714b22af444681ed10861f240e6802d003a1444028979a820f29b46fc813104ca2902081c09f03da29b40e691370afe274c6938581063a0d7c5fb82931481032e536802d01962a8c022897f1975032e01d8a80813f00b454f4093a98249343de403b8d6e06fc3e2969d03a900b60378a6d007651ec0e6802d01260eb412e926b000a0b9a049c009012619a47848067007651ec0f680cb1075024e016800514da019c01d947b03da20ec8d88093181e451c69d409394da019c01d947b1e223e7203dc00923a5019e00496b100dd010e1368966807701bcbbb802d828a00b4133402f8cde019a016c009005a0734358806f1502007433481bf1e121ed442883832f3500b608982d0803b2abc6cd85811579006e1998113003635d45538c571f6a011200dc01b0666225408991d71ef1006e199811323ae326a004c02f013e14ec00d80090d5a1a5c34a86e90d5600740bb81710076175409d845f0c9619040b3802d1c8900ee017809f00121bc437486ef08e211647568e5f2fca0642017c09f0a760024374802f08e2057c03d402f8012059474f401b801200740b2817d02e2006c01d847108be11ac725802f0086396c7578ea51d66042c0cb402f803a00240be817102ca006c01d845f1c9611c40bb86e90ba200bc3558e671cba37fa01dc01b0012007437786f102e205f40b286e903223ad472f8eab1d6d006e004801d0dde1bc401d86ad0502014c9af8171003609bc0b280f31e8a05dc01686950d3623041b3811480770074004817d007600bc00486ad0d56024c081845f08a639d475385232efe31da081c03b01265dcc017889d02520074004801b0d5a1bc437486ab0dde05dc0b280831c8a0d7471182f90baa13fc2e8810326ad024e017803b113a04a400e800900361ab437886ab0dde39cc75a847108be11ac7578ea91d4a0d7417c80f302ee05947348e5b03ce042c0cb8eb3118205bc3129158808700240be809280770074004801b02e2391a017c01d001205dc34b86ef020e00ec0218129022a07b441d91b1003a0024041816502fa19bc2c1952d09da1a5434d86f10dd223041b3802d01c6521c1029439075a23940ad802f2e8e5bf208ac009010600740b2817d00361bc437486ab283a21fc0f7409f803a002400d817d1d1d010e04f801d0086393401d85830cde002437886e90dde0644a9684710baa379204fc01d02fa0022049c1711c99010e0b88008807701bc00e80090dd205f42e8402f8a7e5dca004c03b005e006c0498611013e010c7198e7f1cee5e143bb91e50011010e04f86ef00361bc4356803b022a0a04893823d00420bd440e94ef012618440178e8d1c6639fc73b8e832f0a3a4c0218e872f125c14bf18e8b01624a2c09c87e11c8e1cc4b9340438c22006c021814f1d1213249ad414f85f61ab414082c529de184400d86ab0c463a5426680790e4e1e2c8f2818924ae50140f183b30666055474283711caa0f7c0f38e64813f00bc00d86ad013e0a041259269058a4d7c02f8e8d1c6638f474384a7103d027e09d801b1cda00ec73b823f1c66010401797851d1a1aac08a80930c22027c16292d70eb21cbc39387290fae479438d8297285209dc735911d0626188c5ba8e8926c619f441186c30a1610247584115803638cc73682a71ced027e04986110d5a1aac01d802f003638cc7368e772f0a1d6496b835d0d6e1c9c8fa91e5285100ee00d86ad0d5600ec3258e928077006c01786111c663a4c3158e890c4a3a3401d8e3d28ea1a5c37787a11d0e5c1432c403b80363a4c746803b1cda1ab437886e90d561bbc04b82f9000e0d74178849d12da130c233881f039640ac037822704ad00ee00d86ad0d560454bf6821d05023a1c01d8e3d058a027a08ac05f2fd9040e26f81152732141a017c02f003611b4749402f805e006c736801b1c66040c00d8e890036053c2318e92829f024c081815b003611ec74380410c22006c201814f054e3a0c73b86251d2a135c21f87e10e621fb4732816d1c8e5d1cbb985c30a563a420a7c0410c22006c03e87270fae479421f814f09ae39dc3128e9482b7006c747414f847e5092081c4570275024e00d8e930d5a1aac325402f805e006c04984571d25024e04981030277006c74941038d5a1aac236864b029e04ec30886ad05023d1400e801b0de21bbc0ad818102060924893902b06662314725900b02c1040e09d81810206006c34b86950d361bc435586ef0d32190427089b106ce0dc496e8223131a168c17a8e4b13f215941f581619d665f94727415b8d5a53bc1408f4500361a5c34a869b0de21ba435586ef28aa4da4a6e816d0c8209bc1258f8509c203e42838a2b11820d9cbbc414f803a006c0a7815b1ca9053e00d8e470d561ab400e864b0c2211b40a78e5b1cb20604bb98e5d0b8601ba0a7c6ad29de006c0b0814f1d0e0d2419981610d5a0a04162801b1cca39dc0d787270e52479439a940526c239fc9348e3c829f006c37886e90d560dc4c2b83fa8127006c719402f80be006c35686f10dde0a0440e935f087212dc137401d9d06006e00d801d012600bc04790111f11006e037814f02c6006c37486ab0a9e437c166416f9cb639a47578e7b1d423aa4726833701e20c04264833e82c70ff4187407b8baa))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c5aa8b0d2ca22d5a00acb4f18a603d403781c52d26005207ad37d038a355c33180f5048e33e40cb8d7281eb07146ab85e50cc60d0c03785712aca1c0400e8cd7208603d2045d2292462097404541c59af62d3c6bc8d57038a35d4aab964b04210716a93804318a500566ba826d04220054ad28d78802b08446ba826d0526007400a863f103635ec46481c4802b04a41a1812b154208acbbb8eff1972211c685801521a90a4e6ba83430422143445581c5aeee32e2004c009038901de004807685070024254427780123b9a137c009068d099e004915c84af0024a9b42438012502a11bc0090c4d08b60048352845300248ab422780124a4a111c0091391082600489de8407002478441f98012266a0f7c009286d07ae00492a883cf00248ad4119801204620f1c0092715077e004917c83ab00249da41cd80120baa0e5c00922e906be00486f48347002435441978ade00720c8d48b161504c60988b06831352cc17f417d80364dfa0b7c5710039058e00496b082c301bc004839d0e0a0d1c949818e827309bc01c410f8b32068cab1403b8e0a01ba018c527021d00760e6803b006200740379693028a05846c0403b82c604e4018803b0682321a0b1c13902c632220b3c54d21f105961cc8667057e369c1d2837905ed00ee09c8165007630ba0b2c1cd027200740d9816517522c54075c3ab2c16513c33b83d30f861e5c7bd87c70e4220442d5890301d6597a0b2c009006200740378701038904e601881cd02720f0400e41638062073400e806f02c3488c4c7814f89e244f209cc031026600c409c801d1656053c91184f102b7010c80c414f82722cac13683a919d904e609c81cd00de00c41d8801c827300ec09c81cd0062007403787010aa2488c4c780e909e2160ca208cf08277027cac74139807633ba028c3a50f7900fe13683a8807701bcbbb8031807e01440188139165600ec5a8413980a204e4018803f027632ec809883b236200fc028801d18aa57f45ee86d12a06004412e815a827701440ea8051027200c400e91a31076210442187970e421f24928813b1956540c5de807104ca30ba09dd1d700a104e60288031027237e48fa86cf0cde210c3e4814f039a592c0b0925102762cfc4318b86827701440e6964b1bf247d4337950f0276218c644413b80a237e436788430f92494404c813a82c301440e6803f16a236044318d0d2c0e31520a7c03f000d04e60188cef00a2404c4218cef007e35fc8ea81cc806300fc018813900a207b442187c9029e35fc1e983a31b4e34ec1d381cc829f0074018805103da20ec8d886d12a06004412e814f02b700fc62a92291a19053e02881ed10861f241e983a3003a1b440a783450399053e028801104ba07b441d91b1245204ee68c857d1a4d00c602881ed10861f2441d91b1007e001c0a78bdd15fa0f5c1e983a302b604ec00e820f17525e44195922906222f341cc838b058226a40c1827f0061056e02881ed10861f2401f8bdd07a60f5c0f488fb10821c843c3801d036600445f5825d09ea1a2434282ad09e60c1419e414f807e001c02881ed10821c8441d8797029e0e4c008414f80a200fc00381ed10821c8441d879700e204ee12e9420827300fc2fa80070272097401f801d031a04ec13695b282772d7c2be8b6c827317d402881ed10821c843c3883b102200fc00e80070cce04e409d8c89162a1b242f586850d120aa4337860109e20a2432c8641083e516c8b0413b9f3a014209cd5a500a100fe033800900a200fc2fa801d031e199410140bb8bca198c9e98260807f00741c28009007e5ac4004801d007e08c43828051039a1ac41ce96090cde19c49e68e15252613c42f582f129f60a0c8b58807299e198201fc03f1a7602ec0028cef181e2e1402881cd0d621b3c41d91b12bfa321a05dc03f1a7600146778c8700a2073435886cf107646c400e957b1f0100fe6438b8500a2073401f8995181d00fe0e68051003a468c922926b107604a412e87b3007e36ba017d1a310761ecc457802f288501460288db2815b1794331930904c2103424a80230176164a028c01d00a2385c33481cd1412179490c955708622e2412e84150a0202b43388685105220ac8d887850552162408a8d3d2452322a08ac31d2256282c0cc80e2820719c48e240ad89f23902028c103105200740288a15105207340568665022902b660882af1916204c5c44051883e014469e82c91915018600486c91dce046409281de80a320a4504801d0732014437580610272025c05680b10966304409d88f926622484425814a8277107c1579665191504e6030813900a21bac00e8399141212fc0a78f8701c6066409d9598829f124402886eb039a282400e814f058204520a7c399029e1c1c8a68e01231d053e1cc918d045a0674a0481e08273107c0e684f10b3e1a0c84d866f001e1052030c01d039a2854608813905821a14337867129861054019927700c104ee1cc821f2ab9018602886eb1412007457a91b900c244ac1d1894319e6360cafd8c8a8273014437581cd022b1a14083c66f0ce20ba2081cc8b00862e22065c2c706f9014600489df003b0074a3d806f2eee0144540409f87561e7c8d891410f86225ca844051813e07341d5806f0aa200b638083d3289e1f1c2c1872124ee173200eca6d0196027c0f681cd005a) (ReplayFast.packedGroup 6 0xa3414d8157013203740368101196a05e45a5410182ca055c06e8113032e199c14680990202334c35b86cf10861f2417b82d11b6904060b280dd0226065c333828d0536468c42187c902ae037404c810124a23292080c7c90bea560c080416582ae03740cb806d013201146638da523465a9c33888430cde36843e488632b06345a0abc0dd0226065c333828d02ae0b4416341578afa055a06ec0dd0afa065c333828d0d960a640b280dd03da20ec8d88099056a0b54b25857f1a3e2a3c1cf819b0d4e0c4418f8321187a15c4196806f003a04a4404816904ad066e0cb8667051a0b5404c857f151e05bc04c964b1a3e17ac36481a3032e0e7c333828d03da210439086cb035e1c1c0cd949f0d0a19bcaba9464833717ac36481a30336532416b935c85ab065c33381ed1072450441d88110132369c15f83a310da15c400e82d11e560eb215ac1970cce0a340b280dd0132348c2bf8ab905370b440b7429980ce065a0b2c1970cce05940d8c1df00dd059606e81ed107646c404c81650afa31ac914826d16d1059606e857d032e199c14680dd03da20e48a088410e4220ec3d991b1013201bc2b8801d15622a741cf964b1abe06c416d8165055e519c337935d092e233c627923123de4dba0d8c25d2452313a0b2c583032e0e7c0f688410e4220ec3d982db07420abc15e84790d0a48fc66586f706f5037604c80dd02ae065cbdc81ed1072450441d881102ca0b44ae741578132055ca87973f03da20ec8d887b301ba065c03781630686055ca87839f072a2dda0abc19703da01bc0b1834310861f2463c9251187d043e31b81f881bb026460540d581aa0b52057c2ff1f1a02bc142409985f6043c04c81ed107646c440881970cda06c404780af0536097413680dd056a124c17f94530c6e4cb42b5939b04ee4d542c385d702ae0a642fc857f0a4a0aee9188a3682af0da40ab42b585f60a6c087826d148103760cb866d057e037415a429b9f3a043a0d8c19703da20ec08782fb00de19b427f84bf0c5e124c20f81b114810a6642187c9147a0d0c5bb91370686401c59d419f878e0af40cf8038851313fc54d4223a29e088a087c10f00dd08ce7a29626821f0bec15d81970bea0a641cb82331e8a0b7408787f1053508ce15d819705320e5c17d80992c4e043caba82bd063e17cc12d82ff0cde1b34144801d046615d4539410f832e043c0548a6c85330bec15d819705320a6c17282ff857a1fc2172c1970bea0b9414c80a9021d0bee15d81ed107620440cb866d0bea0e7c058818d04ba180420f945b11624cfc02d927085770a5c0cb429b803a07b441c91410aea31bc17d8a64821f07b408788410e4219b401c80af14da124c85084bf0d4613c4bb58802821f4cb453640a9803e19b42498637021e56d40548bb48533065c2938a6c832f0aec0368369032d0716114806e832f17d415d806d031e065c0f6883b0f6646c441c81c52a1a1ac4b25800515e62c0c14c829b15de0bfc918429b832e0aeca86964b160617d40c781ed10821c84342866f29023d7214cc2bb00da00148aa85f5031e19940f688410e420b5cb0b41c58bea0aec036818f050207b441d88110d9617ec83685d70c9600140e2800122aa18949e041c5857601b42fa86cb050241b432586c903da20ec40885fb0bba175c3008a05032e2104390833305120d640e290510ef21f9414c866f0caa1a0c97890668533063c14085fd20d6338c5fa41c583da20ec4088a0510821c843c3833305320a6c0e2868485ff0124199800123964dbc97f818b021a0e8c18c93f10bb63ee449b851500390bf62b2801c832f0d2c33782bb03da20ec3cb88110bea063c0cb85fb0bae59e49e041978bea0aec0c7866f03da20ec78a806f04d25434b258b1b2902199400e8229032d0bee531911914d505e62fa817884d70cccab48d6282f30ccc03686b70d96001c36786671076210c40887c902f2134c135825d140a560c62c802f18b909ae19986cb00da134c18d86b70d9e210c3e488390f520dc41e4958318ba5aec19c828905f905e635b833300da1b3c41d8101008630ea080d013107a0ccc03681790d96001c13583330d960f441b883c90d6e1b3c9cb883b169231340808d4c84d70ccc36583d106e220ac33386b70c961b3c42182fb04d60c0417f902b05b50c068ea8b4904da353217fc33307a20dc41e48c4d16160eac17ed0b1258a593a135c33307a20f2483288bf04d50bee35b86cf1076204419986cb07a20dc41e488511056097445f8c47189a30f49e885fb07561a24253886d234e3d7a17ccdef05222dda164d43310a906fe8eb86b705f2555416481bf0f890be619986b7286a34c42be8d230132124c9138d4c85ef560c69142eb99fa36348ea8e2c85cf00742b98d9f2b6615c4a878b5c859b044c00d8cbe82bb0bac0ae82e68397072c142415d9c5e05741668d8e82bb0574b3e42eb803a15c46f4415d8e0a0e74113815c85d33bfc00e40c5833a0afc06282870cba005c2f58ff885a3068415f84d92556445c4f38942859b0b341e8800705a20b9e8778ae485a30f4426c42cd87a24e4c16683d127260f4a166c7c12282381435d86fd0df6160c337899f02b90b260d0839907ae0f4c10783a319964822163c57300390ad61cb924e852f01bc149c66d03bd071618182a8832f15d452e40f593e2)) (q (ReplayFast.packedGroup 6 0x9740008843023a085c3e483d3074e4f5a00dc06d18660a5c00d4085ab1a48a40614035802601b404280350126592c64b4093806a024c038c0130bca01860d68a6c806b0214030803500e201b4009804504ca592c60e4071802601b493588bf2c9633f40028d48806b024c042806107a2011400995e310821c8440a8787107646c43cb85e500aa06b412e801d24d601c445f832b0d1e00d45e0800517a500d68ec955b0ce2185c0fb858b006a0a3c1dd87bb055a1f6c3434093810a004c4eb40858026578c4208721107646c43cb809300aa09740388084812701b464d8f7901220cc2042ca5f17660cc40958c0080c3004caf1883b0f2e1b2c00388410e42015412e807128ee44b48cf402f8522494cac84013802600bc05d401380de004c01786cb19c6001a02ec665144a2aac0dc402f802601b436597c3010a0e5c43182bf0cde00bc2938061149a4e5454b80a700ba1c949c240618bd60184be18085005e0a1c2488527072e004c0368093230253bc35386a1064624844dd8283184a22c456d402f810a01842f58397057e035403680132f86207479082d101ca5f0c2f5881d1e420afc43195ab072e199c06e927b224e015c1268989005e08b431090be81bb0e5c183896f128606941c740d585e20372042c06701aa021400982e681ab021400986cb024e079c383839f016200ccbe18667184a233c14480d524223f04187811702710216be185eb010a09548a7819f0b510216009806100da3444042866f228a01b43888d90810b018400981010d3e0f240368d11010a039600d92e8810b17ac3338659092e126406980852f86004c03086cb036606bc38385a7119e202445980e301ca02949ba940306e2438c87390ed1ebe133412941018bd6199c32c849700c2034c81580852aea004c0368d112f8618e432085fd08ae339436788430f92040409288cf0b9e157411b942d064d04961e982cc820302143658707035d018600981010182004c08082e7002601bc030831d2f86199c0808321063e0c4435381ed10861f2441d91b103be04bc195825d075a00244048169024904be0368c9b18ae49446234125873e0cac196825d025206aa080c06f00c20c8418e86a7002617ac0928293025e47e408090a0825f0184037812505260c7419086a70d92004c09780b1073e06341419700825f004c093411380da37ac1a18c7302262b02092c01300c20c7418f806f0cca17ac3659543000e124c114834e8177004c06040618026018405d80c18d96063c00340bb8cca01842f586c9034607b4420872100261b2c037828905ae17ac9e094812c72146c09282c32b0a001a030c06f0176004c03697c30cce17ac36481a305123094060851b1b9a5f0c2f5839f01620182060c2ff044502ee2f586c9017601bc33381ed10861f24009806d03be34746e1925127f502ee0d195ab050e00bc20c408585ba0e7c1d6402f872e0a1c15f81ee8027004c365864500de00bc04283710a9e4422042c1cf0bd6198ca2395570c8a04bc037808501825e4493380bb22ee04c41128266810b198c0609791124202141018130805f01bc2f586630c8a03040979557288e5e440178921010a499c8bb826104060894ad0402f8cc60504a65814302c214fc0178c2c82c300bc6154143987e14fc62041418cc6511c12e81411f7e1b3c41d91b1028614fcac68ca88287563465341418cc6511c7df825d125504c636589d4824f01b46e64113a26e34aa080c1ed10861f2441d87b3236201b46c88c9b07a6022c1d183351a99018e0d08156808b018c9e28101008a07b441d91b100c6044c00988390d9604c451b8a3d024e28fc523922906aa09742eb8141229104c60988101008a004c0958b772c962dca098c1ed107646c40318113026248c42bf8b3a82630aec51941138202044c0318a33024e21842888055036e28c2089c06314760404bc8851100aa0974089810103da20ec8d8825d036e0cc40958af8824f018c51d410180da3ff4031c04503da20ec3d991b100da1b2c0318b1902022d54003839f024e2d8c2b9801d17320e5426c8b42824f07b442187c910761ecc8d8806d011643ec5a1410182c2018e03783bd00de0114080839f0cd61b44008827d024e0c740f181310342018c1c885c524d20772098c01d02021b442b9857116b9049e08086d1002209740b28101073e19ac368801104fa09ec80a8045024e2b144c8890f0839049e190812682030114009810082272c7c0a18aee8203044c0088131002209740f6883b23620404109416583da20ec8d8801d0ae64d249148b38826307b4420872102ae0684098415787322e0c8c14131803a59bc2b98b64822701bc334955709fe54a4a10926721d501160228131022601140378ce3147504c60338044822701bc1de8ce3031d01160988113161a01140ab8b228227044c098816f0da2540c008825d18c246bc1578fbb02ca2c24b6f8b2082cb4bec585816502f30b240da41658cde4bbc0c8411382ca044c0b7d3ef02de475c5bb416fa3ae47020b2c113147215fc1ab41138262044c5868b2306ae055e02a825d26ca14fc00a41138262044c5938b352c962cc4aab96bc8227475c0898b76826301b4597806d16aa475c5cc4113837e05ba080c1ed10821c8451386b302610376333924e8133075413b406d82ca037408981970cce) (q (ReplayFast.packedGroup 6 0x644131411d823a065c1cc82bf19d200241c78095035a0c5c383411d823a082414b870683a3074487e401d832e0072091c22b1f8104162b98571027101fe0b1801f02d2192c03f828102463d940b881048247192c0b4829c820b04142a7934708f9041693f8f8925324b84082812303b9041694c92e124fe076c46e810503bb153c23f41dba532112c8068df68347047c0d1401f803e051402e401f803e153c975401f8252153c00f40f981ca030c132802e803f08c41ce81db2eb61c1479d801f07f608a425c804f25ba414c9c8401faeb63cec07c8705046210d41ce81db040a058c49e83c309fe2f444b4801f15a1075606b821a83a344042ad901e823b15bc2b9811c839f01b4337867102de07160d8800e837f06c400e41b98aaa146a00ec569003906de2b5801c836b15b400e41b1892600720d6c497003906ae24c801c834b123c00e41a18b2e00720cfc5990039066e2af801c832f068400e41918a2e00720b2c519003905863609198811f023c1d240b7843e02da03bc0770549052e0b188ec82830d94468411786ca292a059c0b300da052c02e81170cde0b44089806f02c60454006c141074e003208bc05d073e02cc0a58927021f049c2be80e4816700742b880e481530abc998405d822e058402e80b3002101760b2816100de221402e8527265a309417f80a9007101762fa81610cca01bc02e8267000d0176376816100de13ec2fa816509261994442805d09fe52748c584bf24be10cc38c885901ee1b5c2e98a030b06469c8e1947f02de40ac12885eb021d0176053857f00b9045e08b857f005d02ce0b284310165063e5428a4505222b8a0c6c3150626021a0bec12704e604ba0aec0af0afa029a045d1b10f66022a008c01102b9041e008810680ff004403f40a1802202820b7c011082905a6008835c82cb0044a3d4161802253420abc0112e61052e0088946828700446e841418022320209ec0111a2904e60088da282630044668412f80222fc2093c01118d104960088d60823b00446dd41178022292208ac01118b5044e0088c4a8203004461b40e5802231da06ec011198503560088cde818700445ff40c180222f9205dc011184502c60088d96815f00446e440ad8022354a053c0111be102760088d20812700445ea4087802232ca038c0111a5d01b60088ca080c700445e1406180222d1a02ec01115d901560088b6680a30044604404b80222d62018c011166500be0088b7480370e2492c40178ace0072009d6d500390046008802f18f2005c0f6883922822104390801318ea30fc00d955b2d6a583c2c1834309e253ec037401180a200bc025801b00621b44008825d002e004c935964b1a590146017804b0062006c368801104ba005c00995e3107646c4b7e402f80de07b441c9141009600c400d86d1002e004c1de80510afa00ba028c1ed107646c400d804b00621b44008825d077a318416f839f0cce1b2ca7e82568097005c036801b0062004caf1883b108646c43d987c9009604bc0228dc3002e004c03680512c963522028c01b00620e7c009806d072a592c6c64045873e02c40c6804529de0a1402f805b015e5c02025c0670061011633385f32aea0af4b6540358cca0712018c03101821994018801b0d960714003403180aa00c40f688410e42499c16b88808063004c33185e5002e0084a9140178036005c02a806f0cc60e640d795030bca5e4403191bd26da055c0cc8031015a0b04933813d121e22cc029822f0b92097c75d82f28063540c0ab83bd0bca198cbc883990862021c02584ff0c3a0454a94926903a1005e009801700620c2c7c492990d020a0400d839905e20824a6183e507e626a40dc40318026006c01882a50d96192c00b8045006a0a04060866504120a3485f947f07c20fc4040818300ba195c1458a4a802f0afc333801b0366004c02286cb0c960a3416895e310821e1c01a8f8100a23e1400b827480a3097415f82c505c60aa41568b9707ba1cec85640358d96004c03695e31086192c01882a5008a0dc41758f2707b644447fc90be8063006c1cc8013000a0c74bdd8051006a00c2028c6cb000a0ac201ac4d9057e01441d293a324f60674a5d8ff9251e4cfc0a58a53295d00c600282b8803700d4333801300622ba403083ad04ba006c03895e3107646c4914809d151d01c600992b3006a199c0188ae900c2006c1d6825d0d9e20ec8d89229066204acaf7406180de00c402a80352f2210c4059851104ba006c009862f05be578c440883b0cde46c49148215066254b4b73812b152500c60188067006900c6036806100624e12030c1ed00da044c0f281ed022620ec8d8801b00da48c4bb68f79154e01b45588a98806300c401a8da7074607b442187c900da004c1e991d91b1900c6036817c803701b40188c9b14e2004c64b801b03da210c3e4803523b20e8c6d3812f0b020a5c6324031806a00c41cd866700e2099cae940318bca07b441c9141006a199c0098ae900c200bc5f7858114ee2994b5a8a62805f319c6358c3d2d6a313a00dc02f003631ac2c08a76805f006c533801b002601140178bef0e4630a2017c035005e00c4009801b075a53ac33380450d96085c00081b106e100be00d83ad04ba004c022806d192e00bc619401b806a004c02286cb00365e442f4806f2f7e015428883712bc6) (ReplayFast.packedGroup 6 0x374c1a18cd507562dac122817504210156022806f1ba60d0c566805519aa0eac63695b916d50156bbb800480a33d247c9404b8d721aec1084045828a001201dc197141500d61cc961d0cce0afc3de8f81017a0e3a019c343002a14f45a9403180021b54887852d139900be523857b171d00a680682fc803f371c1488cd2803714c41084013800a53cc4088829102e1f2438083d72d521a22008c5711e01003e51c826d154d001ea0081a2800b017400280e5000e0e74037857d0e0a089c093400580ba00140338006800b0014003800f003e01ba007c007006a001c01d8007073a004c037800f005e06bc11883bd029648c4a2c8ccb00221e7c07b809902ba3c8c8a080c90b061a2cab34013800e062c1c28007002205a40ae806f001e00bc03f93a52a72010c30883b5076e1e0c414806b00361a14154868901de0a5402c400da7120292003c05d000e05740068031005200340558007001e002438380b3073e004c044816f074e02cc7ea8667073e1ecc10692ff045e088415783bf2c4100c6009800d0156001c093809d025e0e9c1cf80090e0e00c4107820d25ed00c61d387a32cb2062c094873e801b0034009c343000e0362006c007001a001400783a72e5a00ba007c0710afa0272006c10f000f00c4003811501ca01b42b881cf0019001e007803100260c5400380450066030c06080a10ae206c4984939f00a20abc33786bb2a225bca019c0070062012c91487a523621e6c3e180330ae206c4b3c930880970114332803104ca012c1d392510e221f0c08387b32e95011603785a7000e00c418a800f093a06cc05880a7017615c40d89309273e0abc337867b05560f5c1e982710d0a07a4414879713d60b3a003c00f000d00ce01880a724a20d0a007c665051a00c4009800f01660e7c3688009062a0044383804504ba48a4890879f02de486c2f58033119e3f044d4818b26de0abc47c865f1f0a07e492394c8808b032c1a18571036213fc0a94031802601c401880130126044c0568045012e01540b786711e6600442f28a27105215c43cb81b101520b3a02ac045012e004c049811300c20994169879d1062018a022c013027a024c089849d008a01846a78062808b1994056816f0ce23ccc00885e5032a43842b881b08063004c36880450da20044009811300e200c402a882900c71a142b880c480ab20448d8959480631b440088013016e044a009c665002500760d884be801f001402a8087001e029c1a180d5003a4bbc78d960b055e3dd40b7401d81f256ea007c055031a021c0ab808b001e00740318f35006100760c68157001e023404786bd0afa0074977976500220abc3318106811b06340ab800f011a02ec97795fb0ae20abc00881b1261102362b880d0801f037405880c10d7a15f409286650ae2003c0d8816f0ce259c40468011031617942c381be8117055c0438055031a02bc06e80b1011603662be812481171af4045884f287605bc2b8800e815f055c0438055015e15f444c8130815f296c037857d015e0364094873f031648ba06cd23123621f0cac1408780e204f404380ad0ae215f404e80d19e36582c0b780c58cde071202ac0c50226004c332810e801f19940d885eb001e197c33782af13d900be017857d00a9031608a80e5020215c42be812700da073c0bc40b784da018204ac1b121c1023e2be80ae804b3d9c80f81bb1f5d006e13682ac800b00143318012802f1f243ce80948027004c2b88016800b01bc00d8005000d0076092812702fa56ec0984005811e199400e86eb046202dc002807f014a17ac01286a106460a7c06294fb0e8a086a062c23100360e642dd80c5070e332c04c40c584624d1c1fd40258036023c332807f0bd61bac00e80b7127a009406288b329f5031610d91e309da4a6433083890191029606285d0812b4e0c165408f8452023a012c01b003a004404a80a5004a026611891df12d253ea012c3990156006c04c8573004a0492052c3990036034204cc57302f902561cc801b003a521c11581d51f9100761cc8197002602641b180952e920e44328801d036e068405240958732065c1b1809900361a9c19281b7012a00e4068cccb0462001a062c435043502ae00d80ab025e03143328012818b006c2b880c28157006c05580070cc615cc00940ab803601bc1148665025e00a62be80c2804b0e4412c838c802f029c009801702de19c43428827228251442c58142802f004c00d80c3014e00bc0378229068615cc09c828d0732039400380f92b76353c2f180d50d121a1436484f10cde54a408b8033033a04649cc4013832e004c04a80d101b2036c012801d04521682009c399035e004c01483630132005c052c165159600e200bc39901320d8c00b85c51996060c01c4029834206b400e4013873206bc00981ad003a06dc2768fc4802702641cc83630052332c4a9892100720e44009957f256d00a6383821f005102660c881ab036d023e003801b873204740b18025014a06640cb819d020a006c1c38667018a02ac1e6808f24f648fc8b581a929761b2404c82430371041631d811d014a0c740cb8163020a214409f866f0ae2029c1a1956101a904168c8811d01660c4405281632af202ae3338025017a1ef2052c11d0246041408e839927fa04740b18025015602940ed81a1033e038a0edc013002e)))) (q (q (ReplayFast.packedGroup 6 0x1160228148801f011400740f5808a03d20e1c04504650706022826a800b091c002417582ea0012074c0e9000906fe0e48004837b28440024147828e00120ddc8e9000906e6022836a836f011494741b5808a46ba0d7c045248d06b68d68004835743e400241a9808a589a0d1c0452029067602293d883370114ab84197808a34da0cac045108d06460229568831b011486c418ba44600120bfd0af000905f6434800482f3011493c416f808a1d420b4d26d0009059e0228d1082cb01146a84163808a5f520b0c04513e10576022954a82b301147fc4157a0e200120a9d0610009052e02296a2828b5a3c0024143808a551209ec0452c7504ee0228a9c827355940024133a5b60012098c045247d04be4c780048253242c0024127808a4cfa092c6e70009048e8b78004823b0db4002411b8aa2001208bc6df0009045636d800482271c0400241118d8e0012087c6c5000904360228b22820f011453d4105808a2aa2080c045196903e602288ba81ef01141a140e7808a2d2a072c045189d037e0228d5e81bb01146ae40d9808a299206ac0451471034e0228aa681a301141e440cb808a08ea064c045061d031602283cc8187011462c40c1808a2c3205ec04518ad02ee0228c5c816f01146c640b38c860012058c647000902be0228cc0815b01145db40ab808a309a054c045197d029e022830a814b01145ab40a38c920012050c6dd0009027e3728004813b1b8c0024099808a2e8204bc04517c102560228be6812701145ec408f808a3312046c0451b29022e0228d8a811301146894081808a3fca03ec0df000901e602292c480ef0154560405b80aa28f202bc05514fd01365058571032d011e0228c27200a30d2020c04527c25aea01ec04506860eac615403380aa29a2017c6650129008e002806f0afe488c5304019800a01bc2bf92231469005600280452206191c04580150032441200ac041002a19bcaba8023007a0002011c0052206191c15040199ff242e200ac08d000a154c03690ff22061924323801927223fac023802f244600542968531220243d4985845f004654840c24015808a012c00a821107562242017c005008a440c32386490aa643fc036801927223fac023802f21ea14c400a83f916f100be00280450aa600649c891030c8e192487f806d1fd6011c22f8187030a00cc0e383ab269600ba023cb2f16522cc429685311da501060029173000a440c324881d29de006402082012722481c3638553008e440498580a304be066c0e54047800a01142a990ff2206192440e80470a5643d4225928f2171011e10890b9000a01148818649103a3fe49f9928f220a000422582388083001488186490502154c3a38285004b092c12796d701a50066881804501120014022802522e6006485593f9000200f402091050d02195498682bf0f5e074487381b527e246ba020c005008a42ac0368649046645cc33882bf16362d5c5a283a71ce2439c09482ed0f5e5b8499d817e807b01140204019808a009400c803d000201060ec92c5217100f600280250aa645cc33380410dda1b8c36382a48033001415782c5004a45cc2a98019000200f437186eb0dda01060229660807b001402291730d3e1a84363807722fe46bc8734019800a154c036802520d2090487f901f00d2016c393803d1dd611ac22f805721e243d402684031e3e00647f89440807b010403e4025800a19247a2881d29de0a040128263007208f412590ab008e00f202dc78b2b35011e02280050c923d14a77881d004a00e4124800100d2092c855823d0502098c162855321fe407c235845f21e243d42018057008e070c184878f0fb20acc4bb90e72eb24402023c0471ece0b8c85c4057822204347f581591f5d00f602282c5203e3bac85c924705c60f2c7b390e701ce00f4159928d00f10096002855321fe407c040805f00ae016c77590f11ece00947d780e71bc5023603781670009022e0228089861642e2043c4eb0d0101fe0028045072e2484ae695a080e301141b9406d96ee018c2bb8b9280d7011414080910616417a031cfbb000a15445bb91c1000a01140318b1f2eee2cd43808b5b04122d2452d830b008a0f248d790c70a3e430a031c005008a5ddc59a8b1f0e022d6c8f39223096a12dc1238b49079246bc0f38b0706164bbc1f496c880c30114002830b21661b74866405580de00b60168b7700ba00b463c8005008a0154aa58ce100c237ac0ba8def23fe2bdc6004061800a0c4c29a96931bdd0156002804519c20d0c02a81611bde05d4adc8dea80ab01149978342805b017402a8c2b000a1544022800506860eac0164055800a01141a1805500c60eac189806100d63cd4038817500da3c6c5fe4071808a00141a1944f0b060c4c1d586bb0e0215442e8820f28d60a44b498de680db0014380817512a20e5c022834307560914b058d2d0cde295c977406b800a01141a18b7102ea3c6c5b94061808a00141a180630e0201ac030855102762be2035c04510320d0a030c045000a0d0c03187010aa228ec04f807b12c2018459d4063800a011402e8b270686018c66d817519ba4014338954b00ce2eec2c083c480cf001438082d880c70014022805d164e0d0c380811b237e2eec653807b252101860e081bc80bb04cc002405983624d7202ac00500de0154bbb8005008a) (q (ReplayFast.packedGroup 6 0x4f48f186608117029c864405180ba03441c0839900a2027a003c113023604a433481bd0d5e001402e9291016a062c097867101f90016003805d0116198c0488c4d00de0014a2e4091817630e403692f503a2327a045c007012201bc0ab945c800f001c037401f80da0a44bdb80158f060aa2003c0070122055c0de810f000e0384189806d002a15fc573853515d5001e070806d02e603cc3358007022605d4094825d02fa0054ac687a50f0e44e40f9400781e6022cbaa805d000e0a8c0b98ae10da25c24036805d018e14f48528579003d031e2bc8daa8117001c070806d00ba022c714836f15ee065a003c66b02e6017407480c702d226dc376840b03462b142f1810f0232009402e81930302053400340f382e601bc07980e1062601b49538879031658442788f1681e7179c00d860f0862555c351869d03d646ca070c06f00ba01b40de869d01c233fc0ad926509e2062a070c01b2579036e03696d3018100f601e8c7881af5b0463540cf992e401405e40cd82fa01ba065c15d02ae073a062c1e7161d02d60378175016a15f466740b580de05d466e40af8afa2ee2056c0ad2b3a06e2056ca890371024604881b8814308fc0c4409f94ba06e204ec4df0435009e64b8b95016e4a0c60e4023804e19c4337809f00462cc40578cb1237e30d2011c09d01560104b2f84f1004630aa04ec025013a026c05382810142056c03784f10236054a050c0d1036a415a04fccfd165e02a46198167195e5cb41e9831506ee2efa013c6710cde009c67e80250bd6336c2bf8a8502823332013c66f013e19c45988c3519ba056c2bf806f09e2062c013409f90c6026c05881b8813b199caba810f0162588414f931526b902360f38a36810f017408640838ec6563203fc05f2a3501e602586f880034ffc000407782e20002038c1770001013e08a8000808b05b4000403f81420002012c0b1000205ec0878024803b089c0eb866503622f8c00e400f8002003c08e826d150a0c4c1d5803f031e4cbc8c2403f8002003c08e826d150a297403b803f156619b4b05866f2c2e218c15792ef153100fe24e826d253d00e609d95bb224500c608d91b2805b02b4132810c804b071408b401b8146300a00ac02d158d000e51a83ab01a900060b9800300de13fc0008a3b002a04ba000c00300de049400080a3050211c40d5801b02460a94a1f401b8002029a00ac0030b86051a001c1c900de049405180030017044c2c185cc8007000414080a70016415404d944f02c100060e4803f000600049c88015003603840db8155023e50ac018943f217e028ca77401b803606bc00181312625006e0128015000600fc09180310036112c34090b103ba0592012c01500024e441cb838d0d4206ec037401580024e44001819b02960d4406881a722fd00060018123007e00041d1819b02960344340839701025ecc00a8025030e23740c28039008a071c0e98135026e0bd417782630cd6207201cc00b0226049403d822b01462354177825d263628a49424015a176006c22581dd02420842000c06f0002048c0ac800302260274350863b030a0054018c1b5216100560ab81250146000c01f8be9287d0006001812300020054225806f024a115c0c2818b22d9006e85f943f0146207200ac0010006036c06b80e1088a006c00a8185026a04dcaba8038803713a426e81d4800300fc091813f000100560659312800300040058015032a05940188583238500567f3917121ca006c874400380f200fc03881a9010e11c4235806f02260274350869d000604cc0a2866d02723094261815f02d607fc25e82e123c6139412d93250436069401c400380de044c2d3808708e20054235845f00e20b14027902505de1754adb85cd01f627dc03f800302be0232001c015007e00040058629019a287427b80030fd501fe0cd92b68007000c1d783b90201013e08980f3009e2b7405a4071810e07142388053010611ac037809d01460a14125824f103a070c0e695b70b9a01c403f80e2811b43a404f90e480ff1a7c0e184e500fe2874046409f9ebe438c3198fe6811b03440e090b080e319b4261403f807e0724815808d00e2043c0d6809d043a4c8a046c1af036e4a7201fc1c9054a043c04e86eb0dda033a012c1fd040e061a005c03f024601b4012809f024a04441528001011a0a446758cfb0a7a002a046ce290422340c29e82f8804b01bc051803f004a048c0ac80a7035e01b40d580c5054a00040468291187233fc1368f250a42002a046cc9f011a38b468181db2b7100fe88480250246056405381af00de06ac06290e9007e076e09f8164807f0094091806f03560a940ac910b036e076c36a40258246021c0128c9f011a01b40518e2d0086056c3e1803f09e20f5c7148151841e054a043c12500dd0096012807183920a92012d0bf00da0004148802500ea028c0e48c39021233fa012c06d217e50fc0a8828b010e097c0518285004a01c20a8c06d217650fc85f81dd1daa028c22b8451103a0054859844b09d2138c85e90b70b5a05420eec0012182185485a40718502024403841238162048a0edc44b0146117c40e970d0ce201b20ecc1130ba1075608985cc83a305d403741cf81ee015456390051585072e2bf816e808301049eb80ba839306ac03741c5822601ba0e0c1c10322334a0a4c18b00dd) (ReplayFast.packedGroup 6 0x2c61a40198d7219c45138073104e083c0ec91412755004e0038001007e006400e80b11766327c009806e803b008400c80a70bea0a04000804f007e01f403785710afa008c13487d520be319c2908f95003a07c2011c019175e2e8c8e185830265008600c8007174a00cc0d98c7901d6017461540198002013c00c80090065006600380190002013c01f80210d0a209c418806f22821f241eb820f03b2160c0df80788043000402780210012448a010c0190cce19c43378001009e079c0f8857100b1006600c80010162001c63c8949193e51b440b88110f9220a434286750d1219cc1e983d701e20ca43f9857d0aee13da00cc41f18f21084635806f0ea65172003c07d0182030c0038099002e02f43ea80ba802f028c00040078002013c07b857f00120362002c003000201bc036801716220304027803f0afe15f42ea8a33161e13c410480db2cbd000e02e80050002013c036801901ee000c0b080b3014a15fc06a802102f25834003402180424d2a001c0f70afe000a010c4f10291000e000800301a9006603680050002009c011801900422cbc05981031661008602785f501362c9c2bf857d146a079c5924019841e2c9c036804f02f20064014809a80332c9c03680b3166200640a7802080470004002802700da008c598867100e500a62be807b1649008e0008005004e2c9c036825d0166008c04d857f146a0e7c3888179006e5af2013c06d06261af41d5802907aa3d0c930946b0f861f143e08069047e46c43d6914112c24ea4ab0804903ea042c33c942901421de48ed871b0a661a4c2ed8279058a02c405180268053083c006c2b700410016002806d005256ec002806d00520004017800d163100be002806d00520eac0008a2901622c6a006c0b3001900a607b857f01f203dc06a806f0ae215f40c5812f01ce067c49f4005800a017458440178182083c01280730ce22c6a002c087002e00140538001003700fc00d83310a42149482f92892199006e037803f0f4a46c439087c30d120f5c2788150802f01bc03680050002013c01f80f700b62c9c57c8b111fde2cec1cc831d002e20c43448a2709e22dcc01285d4800b0004027801b000a00a41cb826e80535cfc59d857f0119006e588857f0afa0314519400580de018c027801b01ee15fc2be8004803748a43cf9141009e00fc1d397512dbe083c15785d10b061bfc37e866f2c42012a002c0d503ce039a001c04f00110006037802f0226006c002800304ba0174014800100f600e49484001837a1abc087869f02360174068803d000100a60de8113039a043c0be822b03ce0e7c40e81e12fc601dc0184001822602143cf91410dfa4f7c2c1821100020d342c58028807b01740a181cb037a043c02e81650ce2050c089817d0316079c0b384f108860642017c003037a043c8de804724ce4654140401b8006017403781bd021e1a7401783a3008200f402291bd008e09fc93394570036448a023c05300be00c2022c00300de00bc1d1805d0082019c01ec1bd0d3a1a840878281103a3f0c125807f20e600c2017c06f037a043c08d800304ba001402e803d019e28a40178c34807b0174002806f037a043c02280c1007a030a022c06f000a0174b348003008a19bcb094045a5aa017c089888101722544933403da00a0914055403790ea06743fa89a90306049c160894a804301bc08d81d8802315f406f40078afa039a001c00500ba01bc08981bd021e000c0088037007a010401d80070afa008407287d500f60262010c5f500ba00140de810f0076010408d81130756035c616807b173a0082003c003000e539c05e40078006017401b806f000a0eac0038c32807730d41d580c2806f0044001806f023606f4087805d000a011c122802f8186002ea27965f09e2002a008c00300de06f4087800500ba2c24060800d9e362c6a001c06f037a1a84002805d001a0e8c0088179005e15c401d857f000500be07b83ab164d008683a8a050bb203b2008c00d29ce01bc0de810f0236001402e801102ce05940ca826d008617645e39074802300341d194e700de06f4350810f0236044c02e8011035201eca1582a5004200bc01b947f29b2032201bc11b00e20762017c11b040a00bc0d084df09d244947be8474805f046c08980e3046a5742010c18b025e00ec0cc809c8023539c03781bd021e046c02e80a7005e0084038807717a25ff40084021a8fe0a8c0108037087246ca008d4e7002100be05381bd021e017459b8071028900460088055013d00460538077013e04ac7d4400da9ce01bc0de810f0236044c02e8051002200bc068808100f62cdc0388077001a0ba40e7857f013d00be0de810f0226001402e906f011601ec0f380b50196003c77d812b00ee3eda008c05100de06f4087811b02260174008807b01a2032c88d85211f6e01140a2401180de0144a7381bd0d3a043c048801109f600ba048c1bd0d3a043c0c5812f015a137c2b8802e80a3539c03781bd021e01740288a3b02ae062c07a84f12cbd01460de810f00a206a404880b51df643240db81af306502d602e82a4812306f4087811b02260174068814b0102066c59b807100ee076400692b705d25042028c1bd021e01740538b3700e201dc5e8808b00a201740688071037a1a74350810f0236044c2ea843503b203fc340820b256e))) (q (ReplayFast.packedGroup 5 0x38b200ac0170056000c003800b0a760034007c005002e0424710805d19fa513c2c18133025e36fc2c0800e802305cc0084013802e000a008c0170006004477b8ee100ba0202008c005000e002c084801700220e8c0068e2d07563b8467e8da7014d004600b8005001a001c00581091a920e9c716400d838a06fa004c1c503cd000e0038003038a000400680f7000e09b400880130012029c140851f02fd004e00080f70162002c2bf810480230714003800d04da000400880f700163c2c30088170f4e02c404482092aa20412008c00101ee002c0588010801b002c03e80b68017071400980190016003400a81e701ba15f407b4019838a003490f8015838a004c07b8005001a005419980190cd615fc0c681e302de091200cc00b002603dc2bf80d2802b004c07b857f002601740834013801a004c02e80150032006c545801b000e0034002801300ba0054308836f15ee05ba00dc1c5001a487c00a4019819a0714335900503c605ba00ac05d00260014005800700de005400c8a85001f003cadd4019825e053c0c540158026002c573805d000e0014006800b19fe007c1b7825d074600d40b3401383660062006c0070006004c003801500ba007400691ff020d003600a800723fe0054009800704ca029c000801b0019007600980198afe015200ac0170016025c02e8bbf2a3e3082009c05d038a004c002800b000e005400c8bc5012a4bd45eb960d10f100660098005000e0004053826523fe338400d808e802b30848ff8cfe8027001c001805d038a007400c8007002a004c33880bf00420994ba1960d015d008600c80010026029c00d8006803b00640038015002619c435c800b00ba2e74aac8caf017e0e8c00e832b0622013200ec6712db1006600a80130ce2001c00c8001014e017401681fb0a4a1484030860502fd006600a800b00ba02a200ac6710016001c189829112be00548ff8096802b001c8ff81c5000e091433883130522257c199801302c658342be80928027000401f801d01ed002e0058671000e001479b9576801b017402b400b800e002c002965300ba3382005c05d000e0034095812d000a09b400580131516041c35c86712ab215f453c8a7d020e09b4abb881700de15dc3e4879d022601ec10c8a4e80270004027800b00de15f40978add0b0613fc8e18cd2801b001c51080048017001c00185d904da020c455829104da147431f8014800f0014037805d000e000400680b3193e00fc00540078002028c000803f000e01bc00980191935007600c806e801b01740098c9b0002001c619960b0ce2325c0038013004a02cc64d805d001a30ca005c0070076) (q (ReplayFast.packedGroup 2 0xa9c78e4003802e046c003800302b6010c27887c32b26054a000c00b1bde07cc00b80111bde000401f806b001215f46e34011802e38b40068005002e001c1368def00060194021815b0f061f0c41480ef05520f4c1eb8685060607a42dc84cd0afe0cea006c0110a760034003800b002a006600b80050212) (ReplayFast.packedGroup 1 0x9807d001600ac0008003001e001a001c0010032001a000c07500fa005c0068001001601bc0028003016e01740038cfd2b760c4c35e83ab07a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37935 : (runProg 6 (evenMask 217) (s37935,get4 s37935 0) p37935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h64 h76 h84 h87 h90 h100 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,Z7284,(R u1 Z3 1)⟩,⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R (R Z5276 u106 106) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5801 u107 107) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4082 u106 106),(R Z7583 u24 24),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z912 u84 84) u90 90),Z4958,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5388 u90 90) u107 107),Z1871,Z1871⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6486 u52 52),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4226,(R Z7760 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5067 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5501,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3302 126),(R Z6879 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4390,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1476,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5627,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3506,Z7050,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3822,(R (R Z7360 u28 28) u52 52),(R u65 Z22 65)⟩,⟨Z788,(R Z4690 u127 127),Z788,Z788⟩,⟨Z1729,(R Z5302 u127 127),Z1729,Z1729⟩,⟨Z2644,Z5838,Z2644,Z2644⟩⟩,⟨⟨Z271,(R Z4119 u127 127),Z7615,Z271⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4982 u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1928,(R (R Z5417 u90 90) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6586,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4262 u90 90),Z7824,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5088 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2149 46),Z5540,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3335,Z6898,Z3335,Z3335⟩⟩,⟨⟨Z635,(R Z4435 u107 107),Z635,Z635⟩,⟨(R Z1547 u90 90),(R Z5195 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2451 u127 127),(R Z5712 u106 106),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3564,(R Z7120 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R Z7452 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z4913 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u36 36),(R (R Z5331 u90 90) u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2665,Z6086,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4150 u84 84) u106 106),(R (R Z7696 u24 24) u28 28),(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),(R Z5015 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),Z5438,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3033 57),(R Z6721 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,(R Z4295 u90 90),Z512,Z512⟩,⟨Z1370,(R Z5108 u84 84),Z1370,Z1370⟩,⟨Z2248,Z5566,Z2248,Z2248⟩,⟨Z3384,Z6934,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z665 46),Z4534,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1582,Z5217,Z1582,Z1582⟩,⟨Z2488,Z5741,Z2488,Z2488⟩,⟨Z3614,Z7167,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,(R Z4052 u84 84),(R Z7519 u24 24),Z87⟩,⟨Z868,(R Z4937 u90 90),Z868,Z868⟩,⟨(R u100 Z1855 100),(R Z5365 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6254 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4189 u90 90),(R (R Z7732 u24 24) u52 52),(R u71 Z331 71)⟩,⟨Z1110,(R Z5041 u127 127),Z1110,Z1110⟩,⟨(R u71 Z2013 71),(R (R Z5472 u106 106) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3119,(R Z6835 u24 24),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z578 76),Z4344,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1390,(R Z5141 u84 84),Z1390,Z1390⟩,⟨Z2336,Z5606,Z2336,Z2336⟩,⟨Z3443,(R Z6993 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z704 u110 110),(R Z4582 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1639,Z5241,Z1639,Z1639⟩,⟨(R u57 Z2522 57),(R Z5769 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,(R Z7245 u24 24),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3754,Z7289,(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R Z5283 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2607,(R (R Z5810 u107 107) u127 127),Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4087 u107 107),(R Z7588 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z4964,Z917,Z917⟩,⟨(R Z1897 u53 53),(R Z5392 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z6506 u24 24),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z387,Z4234,(R (R Z7764 u28 28) u52 52),Z387⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5073 u84 84) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2083,(R Z5511 u106 106),Z2083,Z2083⟩,⟨Z3317,Z6886,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z598 76),Z4398,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1487,(R Z5170 u84 84),Z1487,Z1487⟩,⟨Z2407,Z5636,Z2407,Z2407⟩,⟨Z3515,Z7059,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7413 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R Z4706 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1738 u36 36),(R Z5316 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2648,(R Z5846 u127 127),Z2648,Z2648⟩⟩,⟨⟨Z289,(R (R Z4125 u84 84) u90 90),(R (R Z7641 u24 24) u52 52),Z289⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z4986,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u46 Z1939 46),(R Z5422 u107 107),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6638,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z440,(R Z4271 u90 90),Z7829,Z440⟩,⟨Z1296,(R (R Z5093 u84 84) u107 107),Z1296,Z1296⟩,⟨Z2191,(R Z5544 u106 106),Z2191,Z2191⟩,⟨Z3352,Z6902,Z3352,Z3352⟩⟩,⟨⟨Z646,Z4450,Z646,Z646⟩,⟨Z1559,(R Z5200 u90 90),Z1559,Z1559⟩,⟨(R u46 Z2455 46),(R Z5720 u107 107),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3572,(R (R Z7126 u24 24) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z7484 u52 52),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z4919 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1797 100),(R Z5335 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2706 100),(R Z6130 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4160 u84 84),(R (R Z7703 u24 24) u52 52),(R u7 Z314 7)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5021 u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1984 7),Z5456,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4309 u90 90) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,(R (R Z5114 u84 84) u127 127),Z1375,Z1375⟩,⟨(R (R Z2267 u12 12) u36 36),Z5572,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3390,(R Z6944 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z680,Z4548,Z680,Z680⟩,⟨(R (R Z1601 u87 87) u127 127),Z5224,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2499,(R Z5752 u127 127),Z2499,Z2499⟩,⟨Z3619,Z7203,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4058 u90 90),(R Z7526 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z877,(R (R Z4942 u90 90) u106 106),Z877,Z877⟩,⟨(R u100 Z1859 100),(R Z5371 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2815 126),Z6334,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4196,(R Z7737 u28 28),(R u7 Z336 7)⟩,⟨Z1118,Z5049,Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z5479 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),(R Z6841 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4351,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),(R (R Z5147 u84 84) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5610 u106 106),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3469,(R Z6997 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4587 u106 106) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R Z5258 u106 106),Z1644,Z1644⟩,⟨(R u121 Z2542 121),(R Z5777 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7250 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7295,(R u1 Z14 1)⟩,⟨Z773,Z4654,Z773,Z773⟩,⟨(R u65 Z1695 65),Z5290,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z5821,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4096,(R Z7592 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z926,(R Z4969 u106 106),Z926,Z926⟩,⟨(R u117 Z1903 117),(R Z5398 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2947 57),(R Z6522 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R (R Z7768 u28 28) u52 52),(R u1 Z398 1)⟩,⟨Z1235,(R (R (R Z5078 u84 84) u90 90) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z5515,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z6890 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z615,Z4414,Z615,Z615⟩,⟨(R Z1498 u125 125),(R Z5176 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2425,(R Z5642 u127 127),Z2425,Z2425⟩,⟨Z3522,Z7073,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R Z7440 u24 24),(R u65 Z30 65)⟩,⟨Z800,(R Z4904 u84 84),Z800,Z800⟩,⟨(R u100 Z1750 100),(R Z5320 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2656,(R Z5868 u127 127),Z2656,Z2656⟩⟩,⟨⟨Z293,(R Z4130 u84 84),(R (R Z7688 u24 24) u28 28),Z293⟩,⟨Z1025,Z5005,Z1025,Z1025⟩,⟨Z1954,Z5426,Z1954,Z1954⟩,⟨(R u57 Z3019 57),Z6678,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4278 u90 90) u107 107),(R Z7838 u52 52),(R Z462 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5097 u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R (R Z5550 u106 106) u127 127),Z2198,Z2198⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩,⟨⟨Z651,(R Z4466 u127 127),Z651,Z651⟩,⟨Z1564,(R Z5206 u90 90),Z1564,Z1564⟩,⟨Z2463,Z5727,Z2463,Z2463⟩,⟨Z3589,(R Z7134 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7502 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4923,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1847 100),(R (R Z5342 u90 90) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u117 Z2755 117),(R Z6162 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R Z7714 u24 24),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5027 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5462,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4316,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,(R Z5119 u84 84),Z1379,Z1379⟩,⟨(R u76 Z2287 76),(R Z5580 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3417,(R Z6961 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z686,(R Z4559 u106 106),Z686,Z686⟩,⟨Z1606,Z5229,Z1606,Z1606⟩,⟨(R Z2503 u110 110),(R (R Z5759 u106 106) u107 107),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3635,(R Z7217 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R Z7550 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z881,(R Z4946 u90 90),Z881,Z881⟩,⟨(R u100 Z1863 100),(R (R Z5375 u90 90) u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2830 56),Z6374,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4211,(R Z7743 u28 28),(R u7 Z343 7)⟩,⟨Z1124,(R Z5058 u84 84),Z1124,Z1124⟩,⟨Z2030,Z5483,Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R (R Z6846 u28 28) u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4371,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5151 u84 84) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5616 u106 106) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3475,Z7003,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),(R Z4596 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,Z5266,Z1651,Z1651⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5788 u106 106) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3692,(R (R Z7255 u28 28) u52 52),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R Z7309 u24 24),(R u1 Z18 1)⟩,⟨(R Z780 u12 12),Z4674,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z5827 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z267,Z4114,(R Z7596 u28 28),Z267⟩,⟨Z941,Z4973,Z941,Z941⟩,⟨(R u117 Z1914 117),(R Z5406 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2952 121),(R Z6542 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4255 u90 90),Z7791,(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z5534,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6894,Z3326,Z3326⟩⟩,⟨⟨Z628,Z4427,Z628,Z628⟩,⟨(R u126 Z1536 126),(R (R Z5182 u84 84) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2431,(R (R Z5708 u106 106) u107 107),Z2431,Z2431⟩,⟨Z3530,(R Z7096 u24 24),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7446 u28 28),(R u65 Z34 65)⟩,⟨Z804,(R Z4908 u84 84),Z804,Z804⟩,⟨(R Z1763 u106 106),(R (R Z5326 u90 90) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,(R Z6022 u52 52),Z2661,Z2661⟩⟩,⟨⟨Z297,(R Z4139 u84 84),(R (R Z7692 u24 24) u28 28),Z297⟩,⟨(R Z1049 u53 53),(R Z5011 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1966,(R Z5434 u107 107),Z1966,Z1966⟩,⟨(R u57 Z3029 57),(R Z6710 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4289 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1363 u28 28),(R Z5104 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2215,Z5559,Z2215,Z2215⟩,⟨Z3376,Z6925,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z656 46),Z4523,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1572,Z5211,Z1572,Z1572⟩,⟨Z2472,Z5733,Z2472,Z2472⟩,⟨Z3596,Z7155,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R Z7514 u24 24),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4929,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1851 100),(R Z5347 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6206,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4182 u84 84),(R (R Z7721 u24 24) u52 52),(R u71 Z324 71)⟩,⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5466 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3114,(R Z6831 u24 24),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z574 76),(R Z4331 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1386,(R Z5125 u84 84),Z1386,Z1386⟩,⟨(R u46 Z2304 46),Z5600,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3427,Z6981,Z3427,Z3427⟩⟩,⟨⟨(R Z700 u110 110),(R Z4566 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1633,Z5236,Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R Z5763 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7239 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4068,(R (R Z7578 u24 24) u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨Z887,Z4952,Z887,Z887⟩,⟨(R u100 Z1867 100),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2834 56),(R Z6410 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4220 u107 107),(R Z7751 u28 28),(R u71 Z364 71)⟩,⟨Z1128,(R (R Z5063 u84 84) u106 106),Z1128,Z1128⟩,⟨(R u100 Z2057 100),Z5492,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6853,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4383 u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5158 u84 84) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5623 u107 107),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3500,(R Z7032 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z4603 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,(R Z5270 u106 106),Z1655,Z1655⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5795 u107 107) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3725,Z7275,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R Z7285 u52 52),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4628,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5278 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z5802 u107 107),Z2596,Z2596⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4083 u106 106),(R Z7584 u24 24),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z913 u84 84),Z4959,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1873,Z1873⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6494 u24 24) u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4228,(R (R Z7761 u28 28) u52 52),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z5068 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z5502 u127 127),Z2071,Z2071⟩,⟨(R u126 Z3303 126),Z6882,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4391,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1478,(R Z5165 u84 84),Z1478,Z1478⟩,⟨Z2401,Z5630,Z2401,Z2401⟩,⟨Z3509,Z7055,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7381 u52 52),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R Z4691 u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1734 u36 36),(R Z5312 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2645,Z5841,Z2645,Z2645⟩⟩,⟨⟨Z286,(R Z4121 u84 84),Z7627,Z286⟩,⟨(R Z967 u84 84),Z4983,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5418,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z6594 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4263 u90 90),(R Z7825 u52 52),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5089 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z5541 u127 127),Z2151,Z2151⟩,⟨Z3339,(R Z6899 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z638,Z4439,Z638,Z638⟩,⟨Z1553,(R Z5197 u90 90),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5715 u106 106),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3566,(R Z7121 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7471,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z4914 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5332 u90 90),Z1791,Z1791⟩,⟨Z2694,(R Z6094 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4151 u84 84) u106 106),(R Z7697 u24 24),(R u7 Z306 7)⟩,⟨(R Z1070 u87 87),(R Z5016 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1976 u110 110),Z5441,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3034 57),Z6725,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4306 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,(R Z5109 u84 84),Z1372,Z1372⟩,⟨Z2254,Z5567,Z2254,Z2254⟩,⟨Z3385,(R Z6936 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z667 46),Z4535,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1585,Z5220,Z1585,Z1585⟩,⟨Z2489,(R Z5742 u127 127),Z2489,Z2489⟩,⟨Z3615,(R Z7168 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z4054,(R (R Z7520 u24 24) u52 52),Z88⟩,⟨Z873,(R Z4938 u90 90),Z873,Z873⟩,⟨(R u100 Z1856 100),(R Z5366 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6286 u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4191 u90 90),(R Z7733 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1114,Z5042,Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z5474 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3120,(R (R Z6837 u24 24) u52 52),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z579 76),Z4346,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,(R Z5142 u84 84),Z1391,Z1391⟩,⟨Z2339,(R Z5607 u127 127),Z2339,Z2339⟩,⟨Z3445,(R Z6994 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z705,(R Z4583 u106 106),Z705,Z705⟩,⟨Z1640,Z5242,Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R Z5772 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R (R Z7246 u24 24) u52 52),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7290 u52 52),(R u1 Z9 1)⟩,⟨(R u71 Z751 71),(R Z4646 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R Z5284 u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R (R Z5816 u107 107) u127 127),Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R Z7589 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z919,(R Z4965 u127 127),Z919,Z919⟩,⟨Z1899,(R Z5395 u90 90),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z6510 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4235,(R Z7765 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5074 u84 84) u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5512 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4399,Z599,Z599⟩,⟨(R Z1495 u125 125),(R (R Z5171 u84 84) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2413,(R Z5637 u127 127),Z2413,Z2413⟩,⟨Z3517,(R Z7066 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,Z7420,(R u65 Z27 65)⟩,⟨(R u76 Z797 76),(R Z4707 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1739 100),(R (R Z5317 u90 90) u106 106),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2649,(R Z5852 u127 127),Z2649,Z2649⟩⟩,⟨⟨Z290,(R (R Z4126 u84 84) u90 90),(R Z7647 u28 28),Z290⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z4990 u127 127),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u46 Z1942 46),Z5423,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6642,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,(R Z4272 u90 90),(R Z7830 u52 52),Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5094 u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2194,(R Z5545 u106 106),Z2194,Z2194⟩,⟨Z3353,Z6905,Z3353,Z3353⟩⟩,⟨⟨Z647,Z4451,Z647,Z647⟩,⟨Z1560,(R Z5201 u90 90),Z1560,Z1560⟩,⟨(R u46 Z2456 46),(R (R Z5724 u107 107) u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3574,(R Z7128 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7489,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R (R Z4920 u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z5338 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6142,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4162 u84 84),(R Z7705 u24 24),(R u7 Z315 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5022 u107 107),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5457,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z6768 u24 24),Z3071,Z3071⟩⟩,⟨⟨Z519,(R (R Z4310 u90 90) u127 127),Z519,Z519⟩,⟨Z1376,(R Z5116 u84 84),Z1376,Z1376⟩,⟨(R (R Z2268 u12 12) u36 36),Z5575,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3412,Z6947,Z3412,Z3412⟩⟩,⟨⟨Z681,(R (R Z4554 u106 106) u107 107),Z681,Z681⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5225 u106 106),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2500,(R (R Z5754 u106 106) u107 107),Z2500,Z2500⟩,⟨Z3620,(R Z7204 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),(R Z7527 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,(R (R Z4943 u90 90) u107 107),Z878,Z878⟩,⟨(R u100 Z1860 100),(R (R Z5372 u90 90) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 Z2816 126),Z6338,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R (R Z7739 u28 28) u52 52),(R u7 Z338 7)⟩,⟨Z1119,(R Z5050 u127 127),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R (R Z5480 u107 107) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),(R Z6843 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4362,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1427,Z1427⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5611 u106 106),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3470,(R Z6998 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R Z4590 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,Z5260,Z1646,Z1646⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5778 u106 106) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3689,(R Z7252 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7297 u28 28),(R u1 Z15 1)⟩,⟨Z774,Z4655,Z774,Z774⟩,⟨(R u65 Z1698 65),(R Z5291 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,(R Z5822 u127 127),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4099,(R Z7593 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R Z4970 u107 107),Z935,Z935⟩,⟨(R u117 Z1905 117),(R Z5401 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6526 u24 24) u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4250 u127 127),Z7778,(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z5516,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,(R Z6891 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z620,Z4415,Z620,Z620⟩,⟨(R Z1499 u125 125),(R (R Z5177 u84 84) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2426,Z5645,Z2426,Z2426⟩,⟨Z3524,(R Z7080 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R (R Z7442 u24 24) u52 52),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),(R (R Z4905 u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1751 100),(R Z5321 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2657,(R Z5986 u24 24),Z2657,Z2657⟩⟩,⟨⟨Z294,(R Z4134 u84 84),(R (R Z7689 u24 24) u28 28),Z294⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨Z1957,Z5429,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6690,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4282 u90 90),Z7843,(R Z464 u12 12)⟩,⟨Z1341,(R Z5100 u84 84),Z1341,Z1341⟩,⟨Z2202,(R Z5552 u107 107),Z2202,Z2202⟩,⟨Z3372,(R Z6921 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4467 u127 127),Z652,Z652⟩,⟨Z1565,(R (R Z5207 u90 90) u127 127),Z1565,Z1565⟩,⟨(R u46 Z2465 46),Z5730,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,(R (R Z7135 u28 28) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7503,(R u65 Z64 65)⟩,⟨(R u65 Z851 65),Z4924,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1848 100),(R (R Z5343 u90 90) u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2758 117),Z6178,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R Z7715 u24 24),(R u71 Z319 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5029,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5463 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6815,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨Z1381,(R Z5120 u84 84),Z1381,Z1381⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z5586 u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3422,(R Z6972 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z689,(R Z4560 u106 106),Z689,Z689⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5230,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R (R (R Z5760 u106 106) u107 107) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3637,Z7223,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,Z7561,(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z4947 u90 90),Z882,Z882⟩,⟨(R u100 Z1864 100),(R (R Z5376 u90 90) u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2831 56),Z6386,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4214 u106 106),(R Z7745 u28 28),(R u71 Z361 71)⟩,⟨Z1125,(R Z5059 u84 84),Z1125,Z1125⟩,⟨(R u56 Z2033 56),Z5486,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3208 126),(R Z6847 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4379,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1447,(R (R Z5152 u84 84) u106 106),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5618 u107 107),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3489,(R Z7007 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4598 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R Z5267 u127 127),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3696,Z7258,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),Z4675,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5297 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z5830,Z2640,Z2640⟩⟩,⟨⟨Z268,Z4115,Z7602,Z268⟩,⟨Z943,(R Z4978 u127 127),Z943,Z943⟩,⟨Z1919,(R (R Z5407 u90 90) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2953 121),(R Z6550 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4258 u90 90),(R Z7792 u52 52),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5535,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3327,Z6895,Z3327,Z3327⟩⟩,⟨⟨Z629,(R Z4430 u106 106),Z629,Z629⟩,⟨(R u126 Z1541 126),(R (R Z5192 u84 84) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5709 u106 106),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7448 u28 28),Z35⟩,⟨Z808,(R Z4910 u84 84),Z808,Z808⟩,⟨Z1765,(R Z5327 u90 90),Z1765,Z1765⟩,⟨Z2662,Z6030,Z2662,Z2662⟩⟩,⟨⟨Z298,(R Z4140 u84 84),(R (R Z7693 u24 24) u28 28),Z298⟩,⟨Z1054,(R (R Z5012 u106 106) u107 107),Z1054,Z1054⟩,⟨Z1969,Z5435,Z1969,Z1969⟩,⟨(R u57 Z3030 57),Z6713,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R Z4291 u90 90),Z493,Z493⟩,⟨(R Z1364 u28 28),(R (R Z5105 u84 84) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z5560,Z2242,Z2242⟩,⟨Z3378,Z6926,Z3378,Z3378⟩⟩,⟨⟨Z657,Z4524,Z657,Z657⟩,⟨Z1574,(R Z5212 u106 106),Z1574,Z1574⟩,⟨Z2485,Z5736,Z2485,Z2485⟩,⟨Z3610,(R Z7156 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R Z7515 u24 24),(R u65 Z69 65)⟩,⟨Z859,Z4930,Z859,Z859⟩,⟨(R u100 Z1852 100),(R Z5350 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6218,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4183 u84 84),(R Z7727 u24 24),(R u71 Z326 71)⟩,⟨Z1106,Z5036,Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R Z5467 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,(R Z6832 u24 24),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z575 76),(R Z4334 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1387,(R (R Z5126 u84 84) u127 127),Z1387,Z1387⟩,⟨Z2310,Z5601,Z2310,Z2310⟩,⟨Z3428,(R (R Z6982 u24 24) u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z701 u110 110),(R Z4567 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1634,(R Z5237 u106 106),Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R Z5766 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7240 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4071,(R Z7579 u24 24),(R Z164 u36 36)⟩,⟨Z897,Z4953,Z897,Z897⟩,⟨(R u100 Z1868 100),(R (R Z5383 u90 90) u107 107),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2842,Z6434,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),Z4221,(R (R Z7752 u28 28) u52 52),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5493 u127 127),Z2058,Z2058⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6854 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4384 u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5159 u84 84) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5624 u107 107) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3501,Z7037,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R Z4614 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,(R Z5271 u106 106),Z1656,Z1656⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5796 u107 107),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3726,(R Z7276 u52 52),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,Z7287,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4631,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R Z5279 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,(R Z5805 u107 107),Z2602,Z2602⟩⟩,⟨⟨Z194,(R Z4084 u106 106),(R (R Z7586 u24 24) u52 52),Z194⟩,⟨(R (R Z914 u84 84) u90 90),Z4960,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z5390 u90 90),Z1893,Z1893⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6498 u24 24),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4229,(R Z7762 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2074 100),(R Z5508 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3306 126),Z6884,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4394,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1484,(R Z5166 u84 84),Z1484,Z1484⟩,⟨Z2402,Z5632,Z2402,Z2402⟩,⟨Z3510,Z7056,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R Z7393 u52 52),(R u65 Z24 65)⟩,⟨(R u76 Z791 76),Z4702,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1735 u36 36),(R Z5313 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2646,(R Z5842 u127 127),Z2646,Z2646⟩⟩,⟨⟨Z287,(R Z4122 u84 84),(R Z7628 u52 52),Z287⟩,⟨(R (R Z968 u84 84) u87 87),Z4984,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u46 Z1935 46),Z5420,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2962 121),Z6614,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4264 u90 90),Z7827,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5091 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2154 46),(R (R Z5542 u106 106) u107 107),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩,⟨⟨Z641,Z4442,Z641,Z641⟩,⟨Z1554,(R (R Z5198 u90 90) u106 106),Z1554,Z1554⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5716 u106 106) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3568,(R Z7123 u24 24),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7472 u52 52),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),(R Z4915 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1792 100),(R Z5333 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u100 Z2695 100),Z6114,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4154 u84 84) u107 107),(R Z7698 u24 24),(R u7 Z308 7)⟩,⟨Z1076,(R Z5019 u106 106),Z1076,Z1076⟩,⟨Z1977,(R Z5442 u127 127),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z6737 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4307 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,(R Z5110 u84 84),Z1373,Z1373⟩,⟨(R (R Z2264 u12 12) u36 36),Z5570,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3386,Z6937,Z3386,Z3386⟩⟩,⟨⟨(R u46 Z670 46),Z4546,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1591,(R Z5221 u127 127),Z1591,Z1591⟩,⟨Z2490,Z5745,Z2490,Z2490⟩,⟨Z3616,Z7173,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R Z7522 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,(R Z4939 u90 90),Z875,Z875⟩,⟨(R u100 Z1857 100),(R Z5367 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6306 u24 24),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z334,(R Z4192 u90 90),(R Z7734 u28 28),Z334⟩,⟨Z1115,Z5045,Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R Z5475 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3121,(R Z6838 u24 24),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z580 76),Z4347,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,(R Z5143 u84 84),Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5608 u106 106) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3446,(R Z6995 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4584 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z5245,Z1641,Z1641⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5773 u106 106) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3663,(R Z7247 u24 24),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R Z7292 u52 52),(R u1 Z12 1)⟩,⟨Z754,Z4650,Z754,Z754⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z5817,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R Z7590 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z921,Z4966,Z921,Z921⟩,⟨(R u117 Z1900 117),(R (R Z5396 u90 90) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2941 57),(R Z6514 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4245,(R (R Z7766 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5075 u84 84) u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z5513,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z602,Z4402,Z602,Z602⟩,⟨(R Z1496 u125 125),(R Z5172 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2420,Z5638,Z2420,Z2420⟩,⟨Z3519,Z7070,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7434 u24 24) u28 28),(R u65 Z28 65)⟩,⟨Z798,(R Z4730 u127 127),Z798,Z798⟩,⟨(R u100 Z1741 100),(R (R Z5318 u90 90) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2651,(R Z5856 u127 127),Z2651,Z2651⟩⟩,⟨⟨Z291,(R (R Z4127 u84 84) u90 90),(R (R Z7650 u28 28) u52 52),Z291⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5002 u106 106),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1951,Z5424,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6646 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4274 u90 90) u106 106),(R Z7832 u52 52),Z460⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5095 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z5546 u106 106),Z2196,Z2196⟩,⟨Z3355,(R Z6915 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z649,Z4462,Z649,Z649⟩,⟨Z1562,(R Z5202 u90 90),Z1562,Z1562⟩,⟨Z2459,Z5725,Z2459,Z2459⟩,⟨Z3575,(R Z7129 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7490 u24 24),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z4921 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1845 100),(R (R Z5339 u90 90) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2746 117),Z6154,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4165 u84 84),(R Z7708 u24 24),(R u7 Z316 7)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5023 u107 107),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u7 Z1987 7),Z5458,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6795 u24 24),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4311 u90 90) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1377,(R (R Z5117 u84 84) u106 106),Z1377,Z1377⟩,⟨(R u100 Z2285 100),(R Z5576 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3413,(R Z6948 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z683,(R (R Z4556 u106 106) u107 107),Z683,Z683⟩,⟨(R (R Z1604 u87 87) u127 127),Z5227,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2501 u110 110),(R (R Z5755 u106 106) u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3632,(R Z7213 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4060 u90 90),(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z879,(R Z4944 u90 90),Z879,Z879⟩,⟨(R u100 Z1861 100),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u126 Z2818 126),(R Z6358 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4200,(R Z7740 u28 28),(R u7 Z339 7)⟩,⟨Z1121,(R Z5056 u127 127),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z5481,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R Z6844 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4364,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),(R (R Z5149 u84 84) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2347 u125 125),(R Z5612 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,(R (R Z6999 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4594 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z5261,Z1649,Z1649⟩,⟨(R u121 Z2547 121),(R Z5781 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7253 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7298,(R u1 Z16 1)⟩,⟨Z778,Z4666,Z778,Z778⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z5823,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4102,(R Z7594 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z938,Z4971,Z938,Z938⟩,⟨(R u117 Z1909 117),(R (R Z5402 u90 90) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2949 121),(R Z6530 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4251 u127 127),Z7779,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z5519,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3324,Z6892,Z3324,Z3324⟩⟩,⟨⟨Z621,(R Z4418 u127 127),Z621,Z621⟩,⟨(R u126 Z1530 126),(R Z5178 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2427,(R Z5646 u127 127),Z2427,Z2427⟩,⟨Z3527,(R Z7084 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7443 u24 24),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),(R Z4906 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1754 100),(R Z5322 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2658,(R Z5990 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z295,(R Z4136 u84 84),(R (R Z7690 u24 24) u28 28),Z295⟩,⟨(R Z1046 u53 53),Z5007,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1962,Z5432,Z1962,Z1962⟩,⟨(R u57 Z3021 57),(R Z6694 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4283 u90 90),(R Z7844 u52 52),(R u76 Z467 76)⟩,⟨Z1355,(R (R Z5101 u84 84) u127 127),Z1355,Z1355⟩,⟨Z2204,(R Z5554 u107 107),Z2204,Z2204⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z653,(R Z4515 u106 106),Z653,Z653⟩,⟨Z1566,Z5208,Z1566,Z1566⟩,⟨(R u46 Z2467 46),(R Z5731 u127 127),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3593,(R Z7136 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R (R Z7512 u24 24) u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4926,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1849 100),(R Z5344 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u117 Z2761 117),(R Z6190 u24 24),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),(R (R Z7716 u24 24) u52 52),(R u71 Z320 71)⟩,⟨Z1103,Z5030,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z5464 u106 106) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3105,(R (R Z6829 u24 24) u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z545 u107 107),Z4319,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,(R Z5121 u84 84),Z1384,Z1384⟩,⟨Z2295,(R Z5598 u106 106),Z2295,Z2295⟩,⟨Z3424,Z6973,Z3424,Z3424⟩⟩,⟨⟨Z692,(R Z4562 u106 106),Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5233,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R Z5761 u106 106),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3641,Z7224,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4066,(R Z7562 u52 52),Z141⟩,⟨Z884,(R Z4950 u90 90),Z884,Z884⟩,⟨(R u100 Z1865 100),(R (R Z5377 u90 90) u106 106),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u56 Z2832 56),(R Z6394 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4215 u106 106),(R Z7749 u28 28),(R u71 Z362 71)⟩,⟨Z1126,(R Z5060 u84 84),Z1126,Z1126⟩,⟨(R u56 Z2044 56),(R Z5487 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6849,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4380,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1461,(R (R Z5155 u84 84) u106 106),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5619 u107 107),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3495,(R Z7020 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R Z4599 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1653,(R (R Z5268 u106 106) u107 107),Z1653,Z1653⟩,⟨Z2560,(R Z5791 u107 107),Z2560,Z2560⟩,⟨Z3708,Z7261,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R Z7332 u24 24),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z4686,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,Z5298,Z1706,Z1706⟩,⟨Z2642,(R Z5831 u127 127),Z2642,Z2642⟩⟩,⟨⟨Z269,Z4116,(R Z7603 u52 52),Z269⟩,⟨Z958,Z4980,Z958,Z958⟩,⟨Z1924,(R Z5410 u90 90),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6554 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4259 u90 90),(R Z7821 u52 52),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5086 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,Z5536,Z2145,Z2145⟩,⟨Z3328,Z6896,Z3328,Z3328⟩⟩,⟨⟨Z631,(R Z4431 u106 106),Z631,Z631⟩,⟨(R u126 Z1542 126),(R Z5193 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),(R Z5710 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3534,Z7104,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7450 u28 28),(R u1 Z36 1)⟩,⟨Z811,(R (R Z4911 u84 84) u106 106),Z811,Z811⟩,⟨(R Z1787 u36 36),(R Z5329 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2663,(R Z6058 u24 24),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z302 7),(R Z4146 u84 84),(R (R Z7694 u24 24) u28 28),(R u7 Z302 7)⟩,⟨(R u117 Z1056 117),(R Z5013 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u110 110),Z5436,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3031 57),Z6719,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z506,(R Z4292 u90 90),Z506,Z506⟩,⟨(R Z1365 u28 28),(R (R Z5106 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2243,Z5564,Z2243,Z2243⟩,⟨Z3380,(R Z6930 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u46 Z659 46),Z4527,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1578,Z5214,Z1578,Z1578⟩,⟨Z2486,(R Z5737 u127 127),Z2486,Z2486⟩,⟨Z3611,Z7158,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u84 84),(R Z7517 u24 24),(R u65 Z70 65)⟩,⟨Z864,Z4931,Z864,Z864⟩,⟨(R u100 Z1853 100),(R (R Z5351 u90 90) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6222,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4186 u84 84) u127 127),(R (R Z7728 u24 24) u52 52),(R u71 Z327 71)⟩,⟨Z1107,Z5037,Z1107,Z1107⟩,⟨(R u71 Z2010 71),(R Z5468 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3117,(R Z6833 u24 24),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z576 76),(R Z4335 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1388,(R (R Z5138 u84 84) u106 106),Z1388,Z1388⟩,⟨Z2332,Z5602,Z2332,Z2332⟩,⟨Z3430,(R Z6983 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R Z702 u110 110),(R Z4570 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1637,Z5239,Z1637,Z1637⟩,⟨(R u57 Z2516 57),(R (R Z5767 u106 106) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,(R Z7241 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4079,(R Z7580 u24 24),(R (R Z165 u12 12) u36 36)⟩,⟨Z909,Z4955,Z909,Z909⟩,⟨(R u100 Z1869 100),(R (R Z5384 u90 90) u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2851 u53 53),(R Z6442 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z366 71),Z4222,(R Z7754 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5065 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2061 100),Z5494,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6866,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4386 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5160 u84 84) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5625,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3503,Z7038,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4618 u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,(R Z5272 u106 106),Z1657,Z1657⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5797 u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3727,Z7277,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R Z7288 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5280 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R (R Z5806 u107 107) u127 127),Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4086 u107 107),(R Z7587 u24 24),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z4961,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5391 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z6502 u24 24),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨Z386,Z4231,(R Z7763 u28 28),Z386⟩,⟨Z1222,(R (R Z5072 u84 84) u127 127),Z1222,Z1222⟩,⟨(R Z2080 u120 120),Z5510,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6885,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z597 76),Z4396,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1485,(R Z5167 u84 84),Z1485,Z1485⟩,⟨Z2404,Z5633,Z2404,Z2404⟩,⟨Z3512,(R Z7058 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7400 u24 24),(R u65 Z25 65)⟩,⟨Z794,Z4703,Z794,Z794⟩,⟨(R Z1736 u36 36),(R Z5314 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2647,Z5845,Z2647,Z2647⟩⟩,⟨⟨Z288,(R Z4123 u84 84),(R Z7636 u24 24),Z288⟩,⟨Z973,Z4985,Z973,Z973⟩,⟨Z1937,(R Z5421 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R Z6622 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R Z4270 u90 90),(R Z7828 u52 52),Z436⟩,⟨(R Z1282 u90 90),(R (R Z5092 u84 84) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2160 u58 58),(R Z5543 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3351,Z6901,Z3351,Z3351⟩⟩,⟨⟨Z644,Z4447,Z644,Z644⟩,⟨Z1557,(R (R Z5199 u90 90) u107 107),Z1557,Z1557⟩,⟨Z2454,(R Z5718 u107 107),Z2454,Z2454⟩,⟨Z3570,(R Z7124 u24 24),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7483,(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R Z4916 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1794 100),(R Z5334 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u100 Z2700 100),(R Z6126 u24 24),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4158 u84 84),(R Z7701 u24 24),(R u7 Z309 7)⟩,⟨Z1082,(R (R Z5020 u106 106) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5454 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R Z6753 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4308 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1374,(R Z5113 u84 84),Z1374,Z1374⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5571 u127 127),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3388,Z6940,Z3388,Z3388⟩⟩,⟨⟨Z679,Z4547,Z679,Z679⟩,⟨(R Z1600 u87 87),Z5222,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2498,(R Z5746 u127 127),Z2498,Z2498⟩,⟨Z3617,Z7202,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R Z7525 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,(R Z4941 u90 90),Z876,Z876⟩,⟨(R u100 Z1858 100),(R Z5368 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6330,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4195,(R Z7736 u28 28),(R u7 Z335 7)⟩,⟨Z1116,(R Z5046 u127 127),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R Z5476 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3123,(R Z6839 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z581 76),Z4350,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1393,(R Z5146 u84 84),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5609 u106 106),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3449,(R Z6996 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4586 u106 106) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5246 u127 127),Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z5774 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z7248 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7294,(R u1 Z13 1)⟩,⟨Z758,Z4651,Z758,Z758⟩,⟨(R u65 Z1694 65),Z5286,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2612,Z5818,Z2612,Z2612⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4095,(R Z7591 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z924,Z4968,Z924,Z924⟩,⟨Z1902,(R Z5397 u90 90),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z6518 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4246,(R Z7767 u28 28),(R u1 Z395 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5077 u84 84) u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2091 57),Z5514,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨Z609,Z4403,Z609,Z609⟩,⟨(R Z1497 u125 125),(R Z5173 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2423,Z5641,Z2423,Z2423⟩,⟨Z3521,(R Z7072 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7437 u24 24),(R u65 Z29 65)⟩,⟨Z799,(R Z4731 u127 127),Z799,Z799⟩,⟨Z1744,(R Z5319 u90 90),Z1744,Z1744⟩,⟨Z2652,(R Z5862 u127 127),Z2652,Z2652⟩⟩,⟨⟨Z292,(R (R Z4128 u84 84) u90 90),(R Z7671 u52 52),Z292⟩,⟨Z1023,Z5004,Z1023,Z1023⟩,⟨Z1953,Z5425,Z1953,Z1953⟩,⟨Z3018,Z6674,Z3018,Z3018⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4275 u90 90) u106 106),(R Z7835 u52 52),(R Z461 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5096 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2197,(R Z5549 u106 106),Z2197,Z2197⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩,⟨⟨Z650,Z4463,Z650,Z650⟩,⟨Z1563,(R Z5203 u90 90),Z1563,Z1563⟩,⟨Z2461,Z5726,Z2461,Z2461⟩,⟨Z3579,(R Z7132 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z7491 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4922,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1846 100),(R Z5341 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2748 117),Z6158,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4166 u84 84),(R Z7713 u24 24),(R u7 Z317 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5024 u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5459,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6807 u24 24),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4312 u90 90) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,(R (R Z5118 u84 84) u107 107),Z1378,Z1378⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5579,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3415,Z6959,Z3415,Z3415⟩⟩,⟨⟨Z684,(R Z4558 u106 106),Z684,Z684⟩,⟨(R (R Z1605 u87 87) u127 127),Z5228,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2502 u110 110),(R (R Z5756 u106 106) u107 107),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3633,(R Z7216 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,(R Z7537 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,(R Z4945 u90 90),Z880,Z880⟩,⟨(R u100 Z1862 100),(R (R Z5374 u90 90) u106 106),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2825,(R Z6362 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),Z4203,(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨Z1123,(R (R Z5057 u84 84) u90 90),Z1123,Z1123⟩,⟨Z2024,Z5482,Z2024,Z2024⟩,⟨(R u126 Z3204 126),(R Z6845 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4366 u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1439 76),(R (R Z5150 u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5615 u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3472,(R Z7000 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R Z4595 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,Z5262,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7254 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7305 u52 52),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),(R Z4670 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z5293,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z5826,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,Z4103,(R (R Z7595 u28 28) u52 52),Z247⟩,⟨Z940,Z4972,Z940,Z940⟩,⟨(R u117 Z1911 117),(R Z5403 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2951 121),(R Z6538 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4254 u90 90),(R Z7780 u52 52),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z5532 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩,⟨⟨Z625,(R Z4419 u127 127),Z625,Z625⟩,⟨(R u126 Z1535 126),(R Z5181 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,(R Z5652 u127 127),Z2429,Z2429⟩,⟨Z3528,(R Z7093 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R Z7445 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),(R Z4907 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1757,(R Z5325 u90 90),Z1757,Z1757⟩,⟨Z2660,Z6014,Z2660,Z2660⟩⟩,⟨⟨Z296,(R Z4138 u84 84),(R (R Z7691 u24 24) u28 28),Z296⟩,⟨(R Z1047 u53 53),Z5010,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1963,(R Z5433 u106 106),Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R Z6702 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4286 u90 90),(R Z7849 u52 52),(R u76 Z477 76)⟩,⟨Z1358,(R Z5102 u84 84),Z1358,Z1358⟩,⟨Z2207,(R (R Z5558 u107 107) u127 127),Z2207,Z2207⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨Z654,(R Z4516 u106 106),Z654,Z654⟩,⟨Z1569,Z5209,Z1569,Z1569⟩,⟨(R u46 Z2469 46),Z5732,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,(R Z7143 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R Z7513 u24 24),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4927 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1850 100),(R Z5346 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u117 Z2764 117),(R Z6194 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4181 u84 84),(R Z7717 u24 24),(R u71 Z322 71)⟩,⟨Z1104,Z5034,Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R Z5465 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3106,(R Z6830 u24 24),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z573 76),(R Z4330 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1385,(R Z5122 u84 84),Z1385,Z1385⟩,⟨(R u46 Z2302 46),(R Z5599 u107 107),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3425,Z6975,Z3425,Z3425⟩⟩,⟨⟨Z695,(R Z4564 u106 106),Z695,Z695⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5234 u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z5762 u106 106),Z2507,Z2507⟩,⟨Z3642,(R (R Z7238 u24 24) u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4067,(R Z7568 u28 28),(R Z162 u12 12)⟩,⟨Z885,(R (R Z4951 u90 90) u127 127),Z885,Z885⟩,⟨(R u100 Z1866 100),(R (R Z5380 u90 90) u106 106),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u56 Z2833 56),(R Z6406 u24 24),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4216 u106 106),(R Z7750 u28 28),(R u71 Z363 71)⟩,⟨Z1127,(R Z5062 u84 84),Z1127,Z1127⟩,⟨(R Z2052 u36 36),Z5488,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3231,Z6852,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z589 76),(R Z4382 u106 106),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5156 u84 84) u106 106) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5620 u107 107),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z4602 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1654,(R Z5269 u106 106),Z1654,Z1654⟩,⟨Z2570,(R Z5794 u107 107),Z2570,Z2570⟩,⟨Z3716,Z7262,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R Z7357 u28 28),(R u65 Z21 65)⟩,⟨Z787,Z4687,Z787,Z787⟩,⟨Z1712,Z5301,Z1712,Z1712⟩,⟨Z2643,(R Z5837 u127 127),Z2643,Z2643⟩⟩,⟨⟨Z270,(R Z4118 u127 127),Z7614,Z270⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4981 u106 106),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1925,(R (R Z5411 u90 90) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4260 u90 90),Z7822,(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2147 46),Z5537,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3333,Z6897,Z3333,Z3333⟩⟩,⟨⟨Z632,(R Z4434 u107 107),Z632,Z632⟩,⟨(R u126 Z1546 126),(R Z5194 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5711 u106 106),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3563,(R (R Z7118 u24 24) u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7451 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R (R Z4912 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),(R (R Z5330 u90 90) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2664,(R Z6062 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z304 7),(R Z4148 u84 84),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u7 Z304 7)⟩,⟨(R u117 Z1058 117),(R Z5014 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u110 110),Z5437,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3032 57),(R Z6720 u24 24),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z509,(R Z4294 u90 90),Z509,Z509⟩,⟨Z1369,(R Z5107 u84 84),Z1369,Z1369⟩,⟨Z2245,(R Z5565 u127 127),Z2245,Z2245⟩,⟨Z3382,Z6931,Z3382,Z3382⟩⟩,⟨⟨Z663,Z4531,Z663,Z663⟩,⟨Z1580,Z5216,Z1580,Z1580⟩,⟨Z2487,Z5738,Z2487,Z2487⟩,⟨Z3613,(R Z7165 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u84 84),(R Z7518 u24 24),(R u65 Z71 65)⟩,⟨Z866,(R Z4936 u127 127),Z866,Z866⟩,⟨(R u100 Z1854 100),(R (R Z5363 u90 90) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6226 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4187 u84 84) u127 127),(R Z7729 u24 24),(R u71 Z329 71)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z5471 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3118,(R Z6834 u24 24),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z577 76),Z4342,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1389,(R Z5140 u84 84),Z1389,Z1389⟩,⟨Z2334,Z5603,Z2334,Z2334⟩,⟨Z3441,(R Z6992 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z703 u110 110),(R Z4571 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1638,Z5240,Z1638,Z1638⟩,⟨(R u57 Z2521 57),(R Z5768 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,(R Z7244 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4080,(R Z7581 u24 24),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4956 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1870 100),(R (R Z5385 u90 90) u107 107),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u117 Z2863 117),(R Z6450 u24 24),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R Z7759 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z5066 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),(R Z5498 u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6878,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4388 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1473 u61 61),(R (R Z5163 u84 84) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5626,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3505,(R Z7042 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4619 u107 107) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,(R Z5275 u106 106),Z1658,Z1658⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5800 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3729,(R Z7281 u52 52),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37935 ok37935)
