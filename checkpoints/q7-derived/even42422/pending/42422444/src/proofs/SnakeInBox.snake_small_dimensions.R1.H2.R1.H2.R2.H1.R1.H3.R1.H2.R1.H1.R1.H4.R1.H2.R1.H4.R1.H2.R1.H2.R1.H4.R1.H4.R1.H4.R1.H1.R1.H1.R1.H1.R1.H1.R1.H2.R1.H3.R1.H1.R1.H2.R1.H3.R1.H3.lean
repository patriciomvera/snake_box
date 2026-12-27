import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s31525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 972878686393663536) (lf 57349)) (node (lf 35736342732817) (lf 1026926274868150296) (lf 35736342732817) (lf 35736342732817)) (node (lf 13758931139) (lf 1026943867054456884) (lf 13758931139) (lf 13758931139)) (node (lf 7315742821) (lf 7453367386077380771848) (lf 7315742821) (lf 7315742821))) (node (node (lf 79791760605869319544422404) (lf 1008892084880637963) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 1008918473160097864) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800663) (lf 936849886958714892) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 105562444988480) (lf 3288604689) (lf 3288604689)) (node (lf 4362477609) (lf 1026920777309929512) (lf 4362477609) (lf 4362477609)) (node (lf 14094467220) (lf 136347898544214) (lf 14094467220) (lf 14094467220)) (node (lf 3260687) (lf 6494001593950499291158) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 1035951068926492768) (lf 1269787) (lf 1269787)) (node (lf 103366039781530) (lf 8043645201829859950636) (lf 103366039781530) (lf 103366039781530)) (node (lf 123709555343520) (lf 5903633718300100444168) (lf 123709555343520) (lf 123709555343520)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 3187075) (lf 972886383511928902) (lf 1335429)) (node (lf 1008911880453079184) (lf 123151745466392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177349128326) (lf 100064014434358) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 6493920523659648335884) (lf 7449927727) (lf 7449927727))) (node (node (lf 1663115) (lf 9060286504) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 8412634117704157593628) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 119855223881800) (lf 5436465227) (lf 5436465227)) (node (lf 136905708208312) (lf 7969669061156398088212) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1812111379) (lf 123154631229512) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 125351037042728) (lf 1466531) (lf 1466531)) (node (lf 12691900403601495359512) (lf 1035951066711900256) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3490073) (lf 7305793441184017317910) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521691) (lf 126452293746699) (lf 51129505521691) (lf 51129505521691)) (node (lf 11732696719070564040734) (lf 9150503889449974857772) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 107598678076771388835266596) (lf 7453178234893030866952) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 828759099465662500) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 9060401163) (lf 7969930297422576746566) (lf 2483101701)) (node (lf 15235113123) (lf 126452293746712) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 1008906380545622070) (lf 4899512329) (lf 4899512329)) (node (lf 7449747505) (lf 7453160222693544607756) (lf 7449747505) (lf 7449747505))) (node (node (lf 7527046280383705464964) (lf 9329164328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 1026906484061798428) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 1008918473160179788) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17248821441) (lf 6272631656766815633428) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182728842672787832836) (lf 112158642372619) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091751) (lf 8456421416) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 666609718516678668) (lf 6510321755) (lf 6510321755)) (node (lf 3277089) (lf 828752501724708890) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186381) (lf 3489988632) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 1026915280154820652) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941383) (lf 828752500516749320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 828755801064947750) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 123154362794008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 7084324429206577840156) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982156300426) (lf 1116998268757917760) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 111830139851395718072385586) (lf 7453205258689818394636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302673) (lf 125351036878859) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 94566456066088) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1117004866230616140) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7969885233938512265236) (lf 3383707) (lf 3383707))) (node (node (lf 100066162565254) (lf 1008926169741606919) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653868811560468630) (lf 126452293746728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523538511) (lf 7305541231908302716936) (lf 8523538511) (lf 8523538511)) (node (lf 3522861) (lf 7305649331493499338784) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 1116987273641295896) (lf 4228112411) (lf 4228112411)) (node (lf 97322144410151951708749891) (lf 119852807815220) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6912811049) (lf 7305676339897124077576) (lf 6912811049) (lf 6912811049)) (node (lf 3408225) (lf 7674737338654227218470) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548869) (lf 3506545) (lf 7969876242132420296752) (lf 548869)) (node (lf 87045020344130017658339344) (lf 112155286896664) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 1117019159478976564) (lf 15369543813) (lf 15369543813)) (node (lf 893005) (lf 7674737322161552801800) (lf 893005) (lf 893005))) (node (node (lf 79174032212100) (lf 85769020735499) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288670245) (lf 864776898818342940) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 112158642372680) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 7305793435686459179020) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 9731940489) (lf 9731940489)) (node (lf 105564995944592) (lf 105557948629032) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 9150593986731289870426) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 7674611229068567592982) (lf 3178773) (lf 3178773))) (node (node (lf 10404368998033136959498) (lf 123153758814219) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548445) (lf 864785694911365164) (lf 1548445) (lf 1548445)) (node (lf 1859683) (lf 828744803935240200) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 8781541979780278698016) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335431) (lf 3416479) (lf 972891881070067792) (lf 1335431)) (node (lf 2885984291) (lf 8456421400) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 981884780365398070) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361574202983892762670) (lf 7305577262904345001996) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000833945388945089052676) (lf 9328836648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 1008892084881113116) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 1117015860944044104) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 828747003763834900) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 7114129419) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 8456306728) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 123153758896224) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7969885235038023893014) (lf 3277083) (lf 3277083))) (node (node (lf 51129505521685) (lf 8456585227) (lf 51129505521685) (lf 51129505521685)) (node (lf 105565935550622) (lf 1116987273641639980) (lf 105565935550622) (lf 105565935550622)) (node (lf 129757741858980) (lf 6125039683181291503624) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195211) (lf 7969786163542802956324) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 9328459800) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 774704900767809564) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286921) (lf 918839882200711232) (lf 5973286921) (lf 5973286921)) (node (lf 1657385143260282928) (lf 6272586616372495335436) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 139271) (lf 918828887084204043) (lf 139271) (lf 139271)) (node (lf 103915728511117) (lf 85770363551772) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448841) (lf 112158642454604) (lf 5436448841) (lf 5436448841)) (node (lf 3195139) (lf 7305658332095684329492) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 123151745466379) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 119853881704488) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 936825696562053132) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 7305676349792728727578) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 123151745089560) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 94566456573996) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846534) (lf 8781388844198808289288) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342681) (lf 7305703377987562766374) (lf 3342681) (lf 3342681)))) (node (node (node (lf 319495) (lf 126450682494987) (lf 319495) (lf 319495)) (node (lf 88859811120682653817520134) (lf 774704904928591900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 981890278997311552) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 6494001588452941152268) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 7113965579) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 5771788328) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 119853881704534) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 7969687076654419230742) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 1026940568519524363) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 819749693805723692) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321745) (lf 5903624711100845686792) (lf 6510321745) (lf 6510321745)) (node (lf 3391797) (lf 7305658338692754096160) (lf 3391797) (lf 3391797))) (node (node (lf 516127) (lf 125351036878872) (lf 516127) (lf 516127)) (node (lf 15235326147) (lf 7114129460) (lf 15235326147) (lf 15235326147)) (node (lf 6778593321) (lf 7969786148149640167432) (lf 6778593321) (lf 6778593321)) (node (lf 3539297) (lf 7969930279830390702118) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 909831590682116158) (lf 548875)) (node (lf 123708011454623) (lf 126450682888216) (lf 123708011454623) (lf 123708011454623)) (node (lf 98530627489893313900199942) (lf 8043645207327418089526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 7969903241739952013320) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 94560953106443) (lf 1138699) (lf 1138699)) (node (lf 58826892337187) (lf 1008892084880998428) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323533) (lf 126450683002952) (lf 130306155323533) (lf 130306155323533)) (node (lf 1693419988264583256) (lf 8781559983183671934988) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715081) (lf 105561572507659) (lf 10805715081) (lf 10805715081)) (node (lf 12886352016) (lf 1026926274868150312) (lf 12886352016) (lf 12886352016)) (node (lf 66526963769431) (lf 1026940570264436826) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 7969786155846221561878) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 125351439925259) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1008900880974020652) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 7674521149379438624776) (lf 7181459491) (lf 7181459491)) (node (lf 3359043) (lf 6494001601647080685604) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7969885257028256448574) (lf 1597579)) (node (lf 11208532131) (lf 119853881704472) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 8265123229802647207990) (lf 5973286983) (lf 5973286983)) (node (lf 1958094) (lf 8781316788803793485836) (lf 1958094) (lf 1958094))) (node (node (lf 112710479126669) (lf 125353654517800) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532859376786292748) (lf 981870487788011548) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 125352782102600) (lf 7449731143) (lf 7449731143)) (node (lf 2105581) (lf 6051252713483388846100) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 8456306699) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1035940071326973992) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586635) (lf 1117018059967381604) (lf 6107586635) (lf 6107586635)) (node (lf 3391773) (lf 8781587010278994346006) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 774704900767711256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028256) (lf 8486484153190006341676) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 936849888569327652) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 9060286488) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 918820090991149084) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1035933474257174592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 7305604284502109274124) (lf 1007735) (lf 1007735))) (node (node (lf 385035) (lf 1035922479140667403) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 864785690750451752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 8412724216084984234060) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260675) (lf 8781442893991406600212) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 126452897726550) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 1035951066443415592) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620443) (lf 5534653800828964536328) (lf 8523620443) (lf 8523620443)) (node (lf 3162411) (lf 882806692369694746) (lf 3162411) (lf 3162411))) (node (node (lf 846763051944411276) (lf 8456044568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545760) (lf 1026920777309929524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720617126) (lf 7231871349203642138632) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277149) (lf 891813892429758502) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1368199) (lf 8455913483) (lf 1368199) (lf 1368199)) (node (lf 100066766635142) (lf 1116978477548339228) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 8486511185782886891584) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 7305676342096147333132) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 100064618414134) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 126450682724392) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1035951066443415638) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 1117012562409111559) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819341467) (lf 94566456131628) (lf 12819341467) (lf 12819341467)) (node (lf 6510223393) (lf 828743704423596040) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 8781442900588476366880) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 100060390408216) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 119852807929908) (lf 14161633475) (lf 14161633475)) (node (lf 8120770601) (lf 891813890416492552) (lf 8120770601) (lf 8120770601)) (node (lf 3506533) (lf 972878685991010346) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 972885284000301124) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 981896874993221656) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263053914246) (lf 1008906378532159542) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 5903624713299868942348) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 100064618266664) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 1116978477548503068) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697804) (lf 1008926169741606984) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303956054201) (lf 6051207677487115059220) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14027071633) (lf 5771952139) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 112155286896680) (lf 3557187603) (lf 3557187603)) (node (lf 53332287234073) (lf 1117012562812010586) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 909828289865531414) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 126450951569419) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672815) (lf 1116987273641525292) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 6493947543058389352456) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 8781397866791225835556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7674755369545411149892) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 123153758814232) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 9150566945342316298294) (lf 5436416069) (lf 5436416069)) (node (lf 7449976913) (lf 6272568601973985820684) (lf 7449976913) (lf 7449976913))) (node (node (lf 112711552835717) (lf 9329000488) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1008892085552283676) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 136347495776328) (lf 16040730831) (lf 16040730831)) (node (lf 8523735103) (lf 7305631310497920057364) (lf 8523735103) (lf 8523735103))) (node (node (lf 1220629) (lf 1035940071326973963) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 123151745466408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698561738) (lf 136347898544234) (lf 14698561738) (lf 14698561738)) (node (lf 3522845) (lf 7231844337501482516506) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397525) (lf 1026906483658555416) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421857) (lf 8412724198492798189612) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 7969714090555602108424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539277) (lf 7674737337554715590692) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221601413) (lf 112155286503435) (lf 13221601413) (lf 13221601413)) (node (lf 125355399856260) (lf 1026906483658653724) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007667) (lf 6272613637970259607564) (lf 1007667) (lf 1007667))) (node (node (lf 647215) (lf 94566456066059) (lf 647215) (lf 647215)) (node (lf 8707709974640019669132) (lf 981879282806915112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912791199888) (lf 1008918475173527628) (lf 114912791199888) (lf 114912791199888)) (node (lf 3449251) (lf 7305766418486741418004) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 136348502523990) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1035953265466703912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620431) (lf 6124949611188743929864) (lf 8523620431) (lf 8523620431)) (node (lf 3375405) (lf 7674728324857902694426) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 981879282806915096) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1008911876090232884) (lf 4765294659) (lf 4765294659)) (node (lf 6913040425) (lf 7969741112153366380552) (lf 6913040425) (lf 6913040425)) (node (lf 3277151) (lf 1071957877524906022) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40134926082057) (lf 864776894657298443) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 9150404801462079504412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827885064449117683724) (lf 105561572851776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523817079) (lf 7453277316283856453644) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 1035927979182309430) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 100060390408232) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564237461) (lf 125352782102614) (lf 14564237461) (lf 14564237461)) (node (lf 3326221) (lf 6493992586751244533782) (lf 3326221) (lf 3326221))) (node (node (lf 10330573015638421454868) (lf 119855223881739) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12013887643) (lf 8412535047308448284716) (lf 12013887643) (lf 12013887643)) (node (lf 123709622460577) (lf 7674512142180183867400) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211583) (lf 972878685319921696) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 105557948629016) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 8456421428) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261412394) (lf 1071957875511640072) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457387) (lf 855785096081817648) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 1071957878195994672) (lf 90117)) (node (lf 53330676293661) (lf 1035933474257109016) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 123153758814260) (lf 15369543875) (lf 15369543875)) (node (lf 7315742797) (lf 7674728314962298044424) (lf 7315742797) (lf 7315742797))) (node (node (lf 79791760605869320014209030) (lf 1026906483658555403) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288670247) (lf 8412580074508629049372) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323595) (lf 1035940071326974024) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800631) (lf 972878683977744396) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 918839882200645643) (lf 5436088337) (lf 5436088337)) (node (lf 4362477585) (lf 1035927976698888232) (lf 4362477585) (lf 4362477585)) (node (lf 14497120404) (lf 8412724223781565628506) (lf 14497120404) (lf 14497120404)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 10404098780955983101962) (lf 123154362876000) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104465551409306) (lf 8265006130714777223212) (lf 104465551409306) (lf 104465551409306)) (node (lf 140752589619360) (lf 6051207670890045292552) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375425) (lf 7453376406470775062560) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597573) (lf 3219847) (lf 1071965575314260038) (lf 1597573)) (node (lf 1008911880453062800) (lf 125351037157400) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453701) (lf 8043699250522946633782) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735087) (lf 828743704692031500) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 9328721960) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 918820093004709916) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1026943867054456904) (lf 5436465223) (lf 5436465223)) (node (lf 140754200232120) (lf 5903651739295679725588) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1812127763) (lf 125353386082376) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 126450682888232) (lf 1466515) (lf 1466515)) (node (lf 12691900407449987383320) (lf 9150621011627589025888) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162395) (lf 7674728322658879438870) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 126453166358630) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 981879282807259180) (lf 12953575607) (lf 12953575607)) (node (lf 125909316706469) (lf 7674539163777948139528) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 7010555471708161441828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 85770966892568) (lf 8781587036667273412678) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 136347495776280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 1035927978309894198) (lf 5973352521) (lf 5973352521)) (node (lf 893009) (lf 7674521151578461880332) (lf 893009) (lf 893009))) (node (node (lf 7527046286980976582794) (lf 94561490010123) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 1026906485403975708) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 1026932871938097228) (lf 1712209) (lf 1712209)) (node (lf 141303889002688) (lf 6493992585651732906004) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10182836929063844724740) (lf 119855827861590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 1008926169741606952) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869901) (lf 666609718919331852) (lf 6241869901) (lf 6241869901)) (node (lf 3326241) (lf 7969732114849716273178) (lf 3326241) (lf 3326241))) (node (node (lf 88521223348365) (lf 105557411561496) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 1026915281496997932) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726941351) (lf 7305649318299359805448) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178841) (lf 7305676356389798494246) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 123151744958475) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 774704902646890524) (lf 56628540153895) (lf 56628540153895)) (node (lf 981896882577490058) (lf 105561572687936) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 6493992581253686394892) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 125353654517812) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 100059182432296) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1008926169741606998) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 7674755343157132083220) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 1008926172358901850) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 136347495776296) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153246644708950046) (lf 7453115184498247565320) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3178801) (lf 7969732118148251156512) (lf 3178801) (lf 3178801))) (node (node (lf 253979) (lf 4832264216) (lf 253979) (lf 253979)) (node (lf 13356277955) (lf 123151745351732) (lf 13356277955) (lf 13356277955)) (node (lf 991333) (lf 828759097586614280) (lf 991333) (lf 991333)) (node (lf 3440993) (lf 7969885243834116915238) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548871) (lf 3539313) (lf 7674737344151785357360) (lf 548871)) (node (lf 87046200935750735069642768) (lf 5771952152) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026932878448541828) (lf 136347495776308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 892973) (lf 7969885227341442498568) (lf 892973) (lf 892973))) (node (node (lf 9195012228) (lf 1116978477548142603) (lf 9195012228) (lf 9195012228)) (node (lf 2751766537) (lf 918820090991411228) (lf 2751766537) (lf 2751766537)) (node (lf 130305886871693) (lf 119852807929928) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130743) (lf 7674737324360576057356) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1035933476740448320) (lf 10805715085) (lf 10805715085)) (node (lf 12886352044) (lf 105558888153128) (lf 12886352044) (lf 12886352044)) (node (lf 5839052823) (lf 1008926171754922074) (lf 5839052823) (lf 5839052823)) (node (lf 3195157) (lf 828759098526138390) (lf 3195157) (lf 3195157))) (node (node (lf 87421711769747) (lf 123154631475296) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559213) (lf 918828887084433452) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 7231799291609604079624) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 7674755349754201849888) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1071971072872398928) (lf 1597575)) (node (lf 2886000675) (lf 1008926169741606936) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 1008906378532274230) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902862) (lf 7453151215494289850380) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 119852807553035) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 85769021210652) (lf 59926403915789) (lf 59926403915789)) (node (lf 647243) (lf 123153758814280) (lf 647243) (lf 647243)) (node (lf 1007725) (lf 7231817312605183361044) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 136348502523976) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 112155958018088) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869907) (lf 1117015861346893920) (lf 6241869907) (lf 6241869907)) (node (lf 3293467) (lf 7674755344256643710998) (lf 3293467) (lf 3293467))) (node (node (lf 51129505521677) (lf 136347898544139) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 94566456410156) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 6493974564656153624584) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244363) (lf 8781442902787499622436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 94567060045848) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 85765396955164) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 105558888218688) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 828747003226963980) (lf 974965) (lf 974965))) (node (node (lf 253969) (lf 981879282806915083) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 1116978477951549468) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223437) (lf 8265123241897275113548) (lf 6510223437) (lf 6510223437)) (node (lf 3219847) (lf 6494019607249497178132) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 125353386082390) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1117012562409111592) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 101166210785318) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 7453250302382673575962) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 125351036780568) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288670369) (lf 1116987274044571692) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 6272640657369000624136) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 7969786164642314584102) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 126453166161944) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 9150359765465805717532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132727140427) (lf 9150566950839874437184) (lf 51132727140427) (lf 51132727140427)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 136347495333899) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 119852807651368) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1117012562409111638) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 6051252714582900473878) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 1035947767908483083) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644513974) (lf 94562832252972) (lf 16644513974) (lf 16644513974)) (node (lf 6510321697) (lf 6051198663690790535176) (lf 6510321697) (lf 6510321697)) (node (lf 3424565) (lf 7305676353091263610912) (lf 3424565) (lf 3424565))) (node (node (lf 10805829787) (lf 126450682724376) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 136347495497780) (lf 13624729795) (lf 13624729795)) (node (lf 991305) (lf 8781442887394336833544) (lf 991305) (lf 991305)) (node (lf 3391845) (lf 8781587019075087368230) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 891820490707484740) (lf 286739)) (node (lf 123705863938193) (lf 7114129432) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 8265006136212335362102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 7969930263337716285448) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 94567328481320) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1026906483658915868) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886822541) (lf 7114244168) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956299993) (lf 8781587004781436207116) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11879456905) (lf 112155286896651) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1035933474257109032) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1035947769519194202) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211543) (lf 8781442895090918227990) (lf 3211543) (lf 3211543))) (node (node (lf 14698127515) (lf 1117018059967332363) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 1026915279751938092) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 7969669054559328321544) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 828753601907441700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3359103) (lf 7969930293024530235454) (lf 1335443)) (node (lf 11476967587) (lf 119855223881752) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 8412697182392592056374) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 5682272791614206427148) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 126452897726504) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532857727317475340) (lf 9150566931048665137180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 909391) (lf 126450951569480) (lf 909391) (lf 909391)) (node (lf 2105533) (lf 6272613642368306118676) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 112155958018059) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161687) (lf 1117004865827602472) (lf 65425170161687) (lf 65425170161687)) (node (lf 6107521051) (lf 125352782151780) (lf 6107521051) (lf 6107521051)) (node (lf 3440925) (lf 6051252716781923729434) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875817996) (lf 85766739034136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1441187619047604256) (lf 981879283881033772) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449927751) (lf 7305631303900850290696) (lf 7449927751) (lf 7449927751)) (node (lf 3375437) (lf 972878685588357156) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 4832034827) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 85767678656540) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 1116998268757803072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 1035922481624170540) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 94562832187432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 8486511192379956658252) (lf 123709085556881) (lf 123709085556881)) (node (lf 3285391) (lf 891813891221798932) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 126450683002891) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 123152416636968) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510272591) (lf 5682227753418909384712) (lf 6510272591) (lf 6510272591)) (node (lf 3195179) (lf 891813891624452122) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413179532) (lf 94561490010136) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595480224) (lf 1116992771199516724) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162463) (lf 909828290939273254) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1630343) (lf 85764591550475) (lf 1630343) (lf 1630343)) (node (lf 126455045701766) (lf 819740898920677404) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1008911878103760960) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 7453250294686092181516) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 918834384642424843) (lf 1140957193) (lf 1140957193)) (node (lf 26941189365801) (lf 7113965608) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564352197) (lf 123152416637014) (lf 14564352197) (lf 14564352197)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 1117012562409111563) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684976283) (lf 819749695013699628) (lf 12684976283) (lf 12684976283)) (node (lf 53332287299617) (lf 7231790284410349322248) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 882806692772347936) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 981884780365135896) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 123151745466420) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 909828288926007304) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 7674737340853250474026) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1071964475802632260) (lf 1106053)) (node (lf 1008894837821505680) (lf 1008918473160097816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177349128326) (lf 1035927976699035702) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 6051198665889813790732) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155211) (lf 100059182333963) (lf 1155211) (lf 1155211)) (node (lf 94569476931722) (lf 85770363273244) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 1026940568519524424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140754200477912) (lf 828744804740546580) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14027202705) (lf 9328836680) (lf 14027202705) (lf 14027202705)) (node (lf 1499315) (lf 5771952168) (lf 1499315) (lf 1499315)) (node (lf 66526963769369) (lf 8486529217773582450784) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 936849887629803542) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 126453166194790) (lf 1286173) (lf 1286173)) (node (lf 69823216672799) (lf 94566456295468) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 828747002958528520) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 6494019616045590200356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3473791) (lf 7969930296323065118788) (lf 1089541)) (node (lf 12013854883) (lf 1035953265466703896) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 981884782781349942) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976881) (lf 6493929530858903093260) (lf 7449976881) (lf 7449976881))) (node (node (lf 112711552966797) (lf 136347495235595) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 9150593952646429409308) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 8456585288) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529086) (lf 7674566191972782178324) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29139004465171) (lf 1035940073810214988) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091763) (lf 125351037157416) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698561690) (lf 720650715021967368) (lf 14698561690) (lf 14698561690)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 1035913683047514136) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 1008900881645305900) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 6125057697579801018376) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 7969885242734605287460) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 9060401176) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1116978477548240924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 9150503900445091135552) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 828750301761896460) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 9060286516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 1008900880973791272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 1035940071595622476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 136347495612427) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1117018059967332392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620383) (lf 6272523563778688778248) (lf 8523620383) (lf 8523620383)) (node (lf 3391789) (lf 7674737332057157451802) (lf 3391789) (lf 3391789))) (node (node (lf 4228128799) (lf 1008900880973791256) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1116998268757737524) (lf 5033730115) (lf 5033730115)) (node (lf 991335) (lf 8781397851398063046664) (lf 991335) (lf 991335)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 918820090991050763) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 864776895194464284) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 1116998269160849472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147479) (lf 7969786150348663422988) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 1116992771199516683) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 918834384642424872) (lf 3288703017) (lf 3288703017)) (node (lf 14497235140) (lf 126452293746774) (lf 14497235140) (lf 14497235140)) (node (lf 3162383) (lf 828752501456273430) (lf 3162383) (lf 3162383))) (node (node (lf 10330573011789929414664) (lf 119856096591962) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466222563498) (lf 9150404810258172526636) (lf 104466222563498) (lf 104466222563498)) (node (lf 141302345441441) (lf 7969660047360073564168) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244351) (lf 1071957877122252832) (lf 3244351) (lf 3244351))) (node (node (lf 35736342749213) (lf 105558888153112) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953832472922519257092) (lf 1008926169741606964) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 109412288167125515646877738) (lf 7305766411889671651336) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506539) (lf 882806693846089776) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 7305766433879904206896) (lf 155653)) (node (lf 53328528744465) (lf 105560230330392) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369609413) (lf 1117018059967332404) (lf 15369609413) (lf 15369609413)) (node (lf 7315742765) (lf 7969876220142187741192) (lf 7315742765) (lf 7315742765))) (node (node (lf 79174032212100) (lf 1035913683047514123) (lf 79174032212100) (lf 79174032212100)) (node (lf 2751782921) (lf 8486367050803601473564) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 112157300195400) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 7305766414088694906892) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 105562176667712) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1116992771199516712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401671) (lf 8486511200076538052698) (lf 5973401671) (lf 5973401671)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 123152416636939) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581245) (lf 8486367059599694495788) (lf 1581245) (lf 1581245)) (node (lf 140752589553824) (lf 6124994647185017716744) (lf 140752589553824) (lf 140752589553824)) (node (lf 3408193) (lf 7674737335355692335136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138823) (lf 3375485) (lf 936859785516154954) (lf 1138823)) (node (lf 1335331) (lf 126450683002904) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 8265060179407863906358) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 7010429357724455305228) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 42334217805837) (lf 112155286634507) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9150503880653881835548) (lf 26941055082509) (lf 26941055082509)) (node (lf 663631) (lf 1035951066443415624) (lf 663631) (lf 663631)) (node (lf 1040507) (lf 6051225691885624573972) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 126452897726536) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 7114129448) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 1035951068054077536) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 7969876227838769135638) (lf 3195163) (lf 3195163))) (node (node (lf 51129237069837) (lf 136347495776267) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575583) (lf 1008900880974135340) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 7969687068957837836296) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 7305703376888051138596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 9060024344) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 8456585240) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1116992771199942710) (lf 48933703852041) (lf 48933703852041)) (node (lf 892977) (lf 7969669056758351577100) (lf 892977) (lf 892977))) (node (node (lf 7527046286980775231620) (lf 864785690750451723) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 1035913683316555804) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 112157300277324) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 828752501322055700) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 119852807929867) (lf 10537312403) (lf 10537312403)) (node (lf 135802505339063) (lf 1026940568519524392) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869853) (lf 792710508083281932) (lf 6241869853) (lf 6241869853)) (node (lf 3195173) (lf 828753601236353050) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 4832165912) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171377) (lf 9150620983040286703660) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 7674584199774221926408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227993) (lf 8781415882289246978086) (lf 3227993) (lf 3227993)))) (node (node (node (lf 73735) (lf 125353386082328) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 8264916049926136627228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 7305649320498383061004) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 126450682724363) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 4832264232) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1026940568519524438) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 8781587009179482718228) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 1008926169741606923) (lf 18143619768341) (lf 18143619768341)) (node (lf 12886417590) (lf 8456585256) (lf 12886417590) (lf 12886417590)) (node (lf 12913288357932333383710) (lf 5534689829625983565832) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3244337) (lf 6494001599448057430048) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 5771788312) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 125351037042740) (lf 13624713411) (lf 13624713411)) (node (lf 827465) (lf 7305703361494888349704) (lf 827465) (lf 827465)) (node (lf 3490145) (lf 8781541983078813581350) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 7969885249331675054128) (lf 155659)) (node (lf 87046201075363972919787536) (lf 119852807815192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 47833655337027) (lf 136347898544180) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315693613) (lf 8781541966586139164680) (lf 7315693613) (lf 7315693613))) (node (node (lf 9664798854) (lf 1116978478823964700) (lf 9664798854) (lf 9664798854)) (node (lf 3288670217) (lf 85767678918684) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323589) (lf 123151745466440) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 7969885229540465754124) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 105560230330379) (lf 11879456909) (lf 11879456909)) (node (lf 11879678096) (lf 981890277923356712) (lf 11879678096) (lf 11879678096)) (node (lf 1777753) (lf 1026940568922259546) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 7305703369191469744150) (lf 3227925) (lf 3227925))) (node (node (lf 10671595675) (lf 1035953265466703883) (lf 10671595675) (lf 10671595675)) (node (lf 12953559197) (lf 94563771940908) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 7969930276531855818784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1071975470918910040) (lf 1204363)) (node (lf 3422871587) (lf 1026940568519524376) (lf 3422871587) (lf 3422871587)) (node (lf 5436416071) (lf 1116992771199778870) (lf 5436416071) (lf 5436416071)) (node (lf 1958118) (lf 7674512144379207122956) (lf 1958118) (lf 1958118))) (node (node (lf 81000834017453136196747268) (lf 119856096297000) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068262641749675245580) (lf 1116978477548617756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 125351439925320) (lf 7449731147) (lf 7449731147)) (node (lf 893021) (lf 7305604288900155785236) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 136348770959432) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 981896874993221672) (lf 1499191) (lf 1499191)) (node (lf 6241869899) (lf 9150621013826612281444) (lf 6241869899) (lf 6241869899)) (node (lf 3326235) (lf 7969903249436533407766) (lf 3326235) (lf 3326235))) (node (node (lf 51129237020685) (lf 136348771008632) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356162593) (lf 8265123224305089069100) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062975421309026468) (lf 828750301493461000) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260747) (lf 882806693040783396) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 94560952975371) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 864776894657396764) (lf 55528894341157) (lf 55528894341157)) (node (lf 50033081294923) (lf 981890277923422272) (lf 50033081294923) (lf 50033081294923)) (node (lf 958563) (lf 7010456379322219577356) (lf 958563) (lf 958563))) (node (node (lf 385041) (lf 1026915279751708683) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 94561490010152) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 9150566957436944203852) (lf 6510223433) (lf 6510223433)) (node (lf 3227907) (lf 7305703368091958116372) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 125351037157387) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 119855223881768) (lf 105015642841255) (lf 105015642841255)) (node (lf 12839366271999406604316) (lf 101166210834470) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3260711) (lf 7674611231267590848538) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413228692) (lf 126450682626072) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197695665) (lf 100060390408244) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071983720075411622) (lf 6494001586253917896712) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 855785095410728998) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 136348502523928) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 85766739230748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 981890280339488832) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 136348770959412) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 123151745187880) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 119855223881814) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 828750302432985110) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 119853881704459) (lf 48930482233367) (lf 48930482233367)) (node (lf 16644571321) (lf 1008900880973856812) (lf 16644571321) (lf 16644571321)) (node (lf 6510288977) (lf 6124985639985762959368) (lf 6510288977) (lf 6510288977)) (node (lf 3473717) (lf 7305703374689027883040) (lf 3473717) (lf 3473717))) (node (node (lf 10805829783) (lf 136347495333912) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8456306740) (lf 14161600707) (lf 14161600707)) (node (lf 991273) (lf 855785093397463048) (lf 991273) (lf 991273)) (node (lf 3424613) (lf 7305703380186586021930) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 909834889216999492) (lf 548883)) (node (lf 123708011454621) (lf 136347495497752) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 918834384642572342) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906480301) (lf 5534689831825006821388) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 3489988619) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1035913683047874588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697860) (lf 136347495612488) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956299961) (lf 8781623033578455236620) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14026940553) (lf 5771952135) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 1116998268757737512) (lf 3691421747) (lf 3691421747)) (node (lf 48934106505241) (lf 1117012562409242714) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227927) (lf 882806692101259286) (lf 3227927) (lf 3227927))) (node (node (lf 14698143899) (lf 1117018061242564708) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956079) (lf 1035922479140896812) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 5903651732698609958920) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 7305658340891777351716) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7674737355146901635140) (lf 1597587)) (node (lf 12013838499) (lf 1026943867054456856) (lf 12013838499) (lf 12013838499)) (node (lf 4899528713) (lf 8486484158687564480566) (lf 4899528713) (lf 4899528713)) (node (lf 16040902862) (lf 5903633720499123699724) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293049477) (lf 126450682626059) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786243596) (lf 8412724189696705167388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 1117019159478976584) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 828750302298767380) (lf 1941693) (lf 1941693))) (node (node (lf 14161240211) (lf 981896874993221643) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 112158642372648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 1117019159479009382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473693) (lf 6272613645666841002010) (lf 3473693) (lf 3473693))) (node (node (lf 10478164980977407000588) (lf 85767678558232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222913568) (lf 9150566939844758159404) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449927719) (lf 7453205256490795139080) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 1071957877390688292) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 9328721944) (lf 10000375941) (lf 10000375941)) (node (lf 94569074278532) (lf 981870486713860124) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385855918090) (lf 105561572573248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 8781343810401557757964) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 1116987273641295883) (lf 385055) (lf 385055)) (node (lf 8707655931444491223180) (lf 918828887084204072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329751244) (lf 1008918473831350348) (lf 123159329751244) (lf 123159329751244)) (node (lf 3318163) (lf 936849887495585812) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 126453166162006) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 1117015860944044072) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620439) (lf 5903588682303826657288) (lf 8523620439) (lf 8523620439)) (node (lf 3244331) (lf 936849887898239002) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 864785690750451736) (lf 1302559) (lf 1302559)) (node (lf 9445602263833815416992) (lf 105557948629044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 843877) (lf 7453232278088559411208) (lf 843877) (lf 843877)) (node (lf 3211615) (lf 936849888703545382) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 85771235426332) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 8043600157037493141532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140365) (lf 1026926276613275712) (lf 51132727140365) (lf 51132727140365)) (node (lf 958517) (lf 7969759128750899150860) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 981884780365135883) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 136347495333928) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352149) (lf 1117015860944044118) (lf 14564352149) (lf 14564352149)) (node (lf 3260685) (lf 6125057705276382412822) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 1117012563684425818) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819259547) (lf 8043600165833586163756) (lf 12819259547) (lf 12819259547)) (node (lf 12986944727638820388896) (lf 7305577260705321746440) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 891813892027105312) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 1026920777309929496) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 125351037157428) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609034) (lf 936849886690279432) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 7969885246033140170794) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 909835988728627270) (lf 1138821)) (node (lf 1008911880453079196) (lf 112157300195352) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457193447558) (lf 100062672257078) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523735147) (lf 6124985642184786214924) (lf 8523735147) (lf 8523735147))) (node (node (lf 1269899) (lf 105557411561483) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 8043699236229295472668) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 1035947767908483144) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140754200477880) (lf 7305586274501646270484) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1204243) (lf 119852807815179) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 119852807815208) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 1026943867457142880) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408153) (lf 972878684648833046) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236565) (lf 1117019159478976523) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 8043699245025388494892) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 7231817306008113594376) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7305676355290286866468) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3539327) (lf 7969903275824812474438) (lf 872488965)) (node (lf 15235080355) (lf 125351439925272) (lf 15235080355) (lf 15235080355)) (node (lf 5973286981) (lf 8486511180285328752694) (lf 5973286981) (lf 5973286981)) (node (lf 909393) (lf 828744804203675660) (lf 909393) (lf 909393))) (node (node (lf 6346382602072256233604) (lf 136348770959400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1008892086894460956) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 136347898544200) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 7969714097152671875092) (lf 17249018081) (lf 17249018081))) (node (node (lf 29139004497941) (lf 112157300195339) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 126450683002920) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698496154) (lf 747672312786239496) (lf 14698496154) (lf 14698496154)) (node (lf 3211553) (lf 7674566195271317061658) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638235) (lf 85770362912792) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389089) (lf 9150593961442522431532) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 6272631650169745866760) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 8781541981979301953572) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 119855827861528) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 85770363011100) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 981890277923536960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 7231844329804901122060) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 9328721972) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 1035922479140667432) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751184) (lf 1117004865827848268) (lf 123159329751184) (lf 123159329751184)) (node (lf 3514795) (lf 7453376399873705295892) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 9060728918) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 125352782102568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107619407) (lf 6493884492663606050824) (lf 6107619407) (lf 6107619407)) (node (lf 3440941) (lf 6125057710773940551712) (lf 3440941) (lf 3440941))) (node (node (lf 270367) (lf 1026915279751708696) (lf 270367) (lf 270367)) (node (lf 5033746499) (lf 112155286896692) (lf 5033746499) (lf 5033746499)) (node (lf 843849) (lf 6494019600652427411464) (lf 843849) (lf 843849)) (node (lf 3342687) (lf 7674728331454972461094) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760533807327459983364) (lf 85767678558219) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 864776896133988380) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 112155958018120) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147447) (lf 8781442889593360089100) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 1116992772475125814) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 981884780365135912) (lf 4362477613) (lf 4362477613)) (node (lf 14497235092) (lf 136347495776342) (lf 14497235092) (lf 14497235092)) (node (lf 3211535) (lf 7674584207470803320854) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421454856) (lf 1035951068658057312) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 104466222563482) (lf 864785691287486508) (lf 104466222563482) (lf 104466222563482)) (node (lf 141302345375905) (lf 8781316786604770230280) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277119) (lf 7305766425083811184672) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732825) (lf 981890277923356696) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953940559313576148996) (lf 1117012562409111604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 8781505937789120135176) (lf 1941613) (lf 1941613)) (node (lf 3539307) (lf 891813893100847152) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7305793455477668479024) (lf 286725)) (node (lf 53330676293657) (lf 105561572507672) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931077) (lf 125352782102580) (lf 13758931077) (lf 13758931077)) (node (lf 893029) (lf 7453376393276635529224) (lf 893029) (lf 893029))) (node (node (lf 79174032212100) (lf 1035913685531148316) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786647049) (lf 9150449837458353291292) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 1117004865827602504) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 7453340366678639755276) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849055752) (lf 981890277923356683) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 106114751766673) (lf 100064014286888) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401623) (lf 1008926170412744794) (lf 5973401623) (lf 5973401623)) (node (lf 3457297) (lf 6494019608349008805910) (lf 3457297) (lf 3457297))) (node (node (lf 10404368998033204142090) (lf 1117015860944044043) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548461) (lf 9150449846254446313516) (lf 1548461) (lf 1548461)) (node (lf 1153045214162190496) (lf 6493929528659879837704) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440961) (lf 7969885240535582031904) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3391869) (lf 972888582535184458) (lf 1204359)) (node (lf 2617548835) (lf 7114244120) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 9150503894947532996662) (lf 4899528773) (lf 4899528773)) (node (lf 61030076833839) (lf 7231790286609372577804) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 80999653353768227677749252) (lf 9060401192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 981870486714236956) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 123152416637000) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 6272586620770541846548) (lf 1007723) (lf 1007723))) (node (node (lf 10403094675) (lf 126450682888203) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 136347495497768) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16644833497) (lf 1117015860944126048) (lf 16644833497) (lf 16644833497)) (node (lf 3244315) (lf 7674737329858134196246) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 136348770959466) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292319) (lf 94565114232876) (lf 12819292319) (lf 12819292319)) (node (lf 129757741859012) (lf 6051252706886319079432) (lf 129757741859012) (lf 129757741859012)) (node (lf 3162443) (lf 7453277329477995986980) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 2684551179) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 136347898544152) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416009) (lf 1116992771602710582) (lf 5436416009) (lf 5436416009)) (node (lf 663601) (lf 6051225687487578062860) (lf 663601) (lf 663601))) (node (node (lf 139275) (lf 94567328710700) (lf 139275) (lf 139275)) (node (lf 130304007577765) (lf 1116978477548781596) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1117004865827684428) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))) (node (node (lf 10537312389) (lf 123154362794070) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 1035947767908483112) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 936825696159399948) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 7231889373497756303386) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638221) (lf 5771690008) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 1116987273641803820) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805189808295) (lf 7969732104954111623176) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 828759099599880230) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 126452897726488) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 8412490002516081475612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 8412697187890150195264) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7969732107153134878732) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 126453166161972) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 112155286732840) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 1035947767908483158) (lf 6107586579) (lf 6107586579)) (node (lf 3227913) (lf 6272586621870053474326) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1008926172627337306) (lf 13745439023113) (lf 13745439023113)) (node (lf 136352328261814) (lf 136347898544168) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 5682263782215928414216) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 828753601639006240) (lf 3375413) (lf 3375413))) (node (node (lf 253975) (lf 123151745187864) (lf 253975) (lf 253975)) (node (lf 14161584323) (lf 126450682888244) (lf 14161584323) (lf 14161584323)) (node (lf 827433) (lf 7674638242969750470664) (lf 827433) (lf 827433)) (node (lf 3514795) (lf 8781559997477323096102) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 891817192172601406) (lf 286731)) (node (lf 123705863954589) (lf 123151745351704) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 864791188845625398) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315497005) (lf 7674755336560062316552) (lf 7315497005) (lf 7315497005))) (node (node (lf 9664798852) (lf 85770362912779) (lf 9664798852) (lf 9664798852)) (node (lf 1400875) (lf 981870486714122268) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 125351037157448) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 8781541968785162420236) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 1116998268757737483) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 1008911876090232872) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348809) (lf 9150612001129799385178) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326229) (lf 7674638250666331865110) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 1035953267949748324) (lf 10537361555) (lf 10537361555)) (node (lf 12684992669) (lf 981879282807144492) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 7453160220494521352200) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 8781587015776552484896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3506557) (lf 7674737351848366751806) (lf 1335435)) (node (lf 6644097059) (lf 1035947767908483096) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 100064014549046) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902862) (lf 7969660049559096819724) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293082253) (lf 123154362794024) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532859376786292772) (lf 8265123215508996046876) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 647239) (lf 1117018059967332424) (lf 647239) (lf 647239)) (node (lf 1711434936395595868) (lf 8781343814799604269076) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013723795) (lf 9060728904) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 1008918473160097832) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241869851) (lf 1035953267077333092) (lf 6241869851) (lf 6241869851)) (node (lf 3375389) (lf 7969930271034297679894) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 85764591550488) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028272) (lf 8412697176895033917484) (lf 175926223028272) (lf 175926223028272)) (node (lf 129757741613220) (lf 7010483398720960593928) (lf 129757741613220) (lf 129757741613220)) (node (lf 3293515) (lf 909828290805055524) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 105562176487448) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 85766739132444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 1008911876090298432) (lf 58829979623499) (lf 58829979623499)) (node (lf 958547) (lf 7231817308207136849932) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 1026915282369413164) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 819749693805658152) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 981896877409255500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 7674638249566820237332) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 125353654517846) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 1026943867054456872) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510305367) (lf 5460866824533992112136) (lf 6510305367) (lf 6510305367)) (node (lf 3309863) (lf 7969759136447480545306) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413228684) (lf 136347495235608) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197630113) (lf 981884780365135924) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108012517094375590) (lf 828753600028393480) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 882806693175001126) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 136347495104523) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 1026906483658752028) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458688581) (lf 8412724209487914467392) (lf 51132458688581) (lf 51132458688581)) (node (lf 135255098540210) (lf 828755799320117260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 927828394321723526) (lf 8456142859) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 7449600047) (lf 125351036878888) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1026943867054456918) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 7305631311597431685142) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 119856096428122) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819341483) (lf 1116987273641361452) (lf 12819341483) (lf 12819341483)) (node (lf 6510288929) (lf 6493920521460625080328) (lf 6510288929) (lf 6510288929)) (node (lf 3506485) (lf 7674638256163890004000) (lf 3506485) (lf 3506485))) (node (node (lf 12819112095) (lf 8456142872) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 1117004865827602484) (lf 15235342531) (lf 15235342531)) (node (lf 598057) (lf 882806691161735176) (lf 598057) (lf 598057)) (node (lf 3457381) (lf 7969786166841337839658) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 936856486981271620) (lf 548899)) (node (lf 123708011454609) (lf 8456306712) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 100061330079798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307430383788) (lf 5682263784414951669772) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 352267) (lf 9328558120) (lf 352267) (lf 352267)) (node (lf 10994736874783114616842) (lf 85769021095964) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 936861435992506508) (lf 8456421448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905775325369) (lf 5903633724897170210836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879587985) (lf 9060401224) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 105561572507688) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 119855224012890) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 891813891356016662) (lf 3277079) (lf 3277079))) (node (node (lf 14698111123) (lf 125352782102539) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956063) (lf 94565114118188) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 6272586614173472079880) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 7969741127546529169444) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3408255) (lf 7969885260326791331908) (lf 1597603)) (node (lf 15235063971) (lf 1035951066443415576) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 981884781439172662) (lf 48933703852101) (lf 48933703852101)) (node (lf 909421) (lf 6051207673089068548108) (lf 909421) (lf 909421))) (node (node (lf 112710479093893) (lf 126453166161960) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 8486511165991677591580) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 126452293746760) (lf 14027448519) (lf 14027448519)) (node (lf 17181802684) (lf 7231844334202947633172) (lf 17181802684) (lf 17181802684))) (node (node (lf 7748434236364146507923) (lf 1008918473160097803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 119852807929896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 1117019159881777254) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 828750302701420570) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875768844) (lf 1008892084880637976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421873) (lf 981879285223211052) (lf 106115691421873) (lf 106115691421873)) (node (lf 6912794663) (lf 7674566185375712411656) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 7674728330355460833316) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 112159246352408) (lf 11074117765) (lf 11074117765)) (node (lf 125355869642914) (lf 1008892084880736284) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 8043699256020504772672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 6051252709085342334988) (lf 1007715) (lf 1007715))) (node (node (lf 647199) (lf 1116987274916986924) (lf 647199) (lf 647199)) (node (lf 8707709976289488486540) (lf 94563771711528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322190992) (lf 9150593979034708475980) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3350935) (lf 972878684514615316) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 7114244107) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 123153758814248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272543) (lf 6051162634893771505672) (lf 6510272543) (lf 6510272543)) (node (lf 3309867) (lf 972878684917268506) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 94562832187416) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 981890277923356724) (lf 1597507) (lf 1597507)) (node (lf 6913040457) (lf 7674593206973476683784) (lf 6913040457) (lf 6913040457)) (node (lf 3244383) (lf 972878685722574886) (lf 3244383) (lf 3244383)))) (node (node (node (lf 40133852209157) (lf 774704900767711243) (lf 40133852209157) (lf 40133852209157)) (node (lf 126456052375686) (lf 8264961085922410414108) (lf 126456052375686) (lf 126456052375686)) (node (lf 100344827939109294114947140) (lf 1116998268758081600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 7305703363693911605260) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1008906378532012043) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 8456142888) (lf 4362477615) (lf 4362477615)) (node (lf 14161584277) (lf 123153758814294) (lf 14161584277) (lf 14161584277)) (node (lf 3293453) (lf 6272631657866327261206) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 119855828156506) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819194011) (lf 8264961094718503436332) (lf 12819194011) (lf 12819194011)) (node (lf 141302345441489) (lf 7453151213295266594824) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522871) (lf 936849888300892192) (lf 3522871) (lf 3522871))) (node (node (lf 855771900802187414) (lf 100062672109592) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530236715075) (lf 136347495612468) (lf 55530236715075) (lf 55530236715075)) (node (lf 109412288176133265261609002) (lf 972878683709308936) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 8781541985277836836906) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 936857586492899398) (lf 1204357)) (node (lf 8265006124671624773776) (lf 119852807929880) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457663250566) (lf 1116992771199664182) (lf 126457663250566) (lf 126457663250566)) (node (lf 8523735143) (lf 6272559594774731063308) (lf 8523735143) (lf 8523735143))) (node (node (lf 1400971) (lf 105562444922920) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 8265060165114212745244) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1117012562409111624) (lf 1695823) (lf 1695823)) (node (lf 1153058410315055288) (lf 7674521155976508391444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1543675923) (lf 123154362794056) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 123151745351720) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438467608) (lf 1026943868799320160) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3424537) (lf 1071957876451164182) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 918828889097732140) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778560549) (lf 7305604282303086018568) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 7969759141945038684196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 9059893259) (lf 8781560015069509140550) (lf 1409359877)) (node (lf 12013887651) (lf 125352782102552) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 9150593966940080570422) (lf 48933166948361) (lf 48933166948361)) (node (lf 909361) (lf 7305586270103599759372) (lf 909361) (lf 909361))) (node (node (lf 7526974222789667537028) (lf 8456044555) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 8486529180390187106332) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 981896874993303628) (lf 16040714439) (lf 16040714439)) (node (lf 17249018049) (lf 8781370836397368541204) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465157) (lf 1117004865827602443) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 136347495612456) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 891787500862357512) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 6493992588950267789338) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 94560953106456) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1008900882987483180) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 6493992579054663139336) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 7969930278730879074340) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 119852807421963) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 774704901304713244) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1008911876090413120) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 7305631306099873546252) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 119852807651339) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 1116987273641295912) (lf 3288719399) (lf 3288719399)) (node (lf 123159329734800) (lf 112158642618444) (lf 123159329734800) (lf 123159329734800)) (node (lf 3547567) (lf 7674737328758622568468) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 8456421387) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 1117019159478976552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523571287) (lf 828739306377019400) (lf 8523571287) (lf 8523571287)) (node (lf 3457325) (lf 828752502127362080) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 94565113888792) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 5771952180) (lf 5570650179) (lf 5570650179)) (node (lf 843817) (lf 828755799051681800) (lf 843817) (lf 843817)) (node (lf 3375457) (lf 7453376409769309945894) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605864921497911300) (lf 981870486713761803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782949) (lf 8043645193033766928412) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114897932) (lf 981896874993221704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523800679) (lf 891813890684928012) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957257) (lf 105562176553024) (lf 5435957257) (lf 5435957257)) (node (lf 3288702993) (lf 1008906378532012072) (lf 3288702993) (lf 3288702993)) (node (lf 118761350267028) (lf 8456585302) (lf 118761350267028) (lf 118761350267028)) (node (lf 3244303) (lf 7969732112650693017622) (lf 3244303) (lf 3244303))) (node (node (lf 10330573015638421438472) (lf 1035951066443415563) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 104466222497946) (lf 864785692227010604) (lf 104466222497946) (lf 104466222497946)) (node (lf 140752589619408) (lf 5682272789415183171592) (lf 140752589619408) (lf 140752589619408)) (node (lf 3309887) (lf 7305793446681575456800) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777241) (lf 1008911876090232856) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940561512800755716) (lf 119855223881780) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 893035) (lf 7305793433487435923464) (lf 893035) (lf 893035)) (node (lf 3285391) (lf 936849889374634032) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p31525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a2883d10701b5437617290dca337046c8cc47a990461ea28ccc09f01dd118605084608df7019406d86fb10421b8c03f800704b9442606d910902a51e7e06d86fb0dfe208440a86e30f3e01f4004841088cb0284232519780e203ba8cac43b099d463e0f08095231d464e071830ca3230cc4009518f82460cc4893518d807a02aa8c5c0e30621462637387548d9f03f425486cea30b128403283dd2309461e0329185885e104a8c1c0fd095e16dc367517da2fa036a8c0c4bd0c6145fe08580eea2fb1bfc373807e8e0b1c1406d517b80ca05ac0a9517981c20c328bbc32d04e145d637387be8d9f0a3421a833380ca1b3a197c333065e418a8b9c50b224d45260b59148a2e31bec06d425d84ba099a8b3d16701b5203e414880f0cc145be2bc84dca2db016c0a4516b80ca09f4020807a8ecb1b9c3b251158b8a18d2876c0650086110403e439f83aa038435c839f0e9f0eac188401380ca1bac3ed874f04ca004c00390ec8dd7019437587192229441e883826aa2d31ae41cf51678e021df63ff877ca2cb0a7418446cb8032036c36586c88eaf1f6c3ab415f80de057a8afc06f024a457a3cbc8150f2d458e11982d6a2c301bc8afc1ed02b91e963c087a4a2bb0eec188515b902a1e5c1ff50a78386429a395c77f0fb61caa3a4c74901b5456637e80da8da7036c3698182a0f3036c26790790df5455e89f83b4a1fb08c487e513180b644c28aac6e70de5454e0918150a2a3153c68f4293812e0a4a8a7c2f90769453616982d922970434188514980ca03ec0ec820902a2451e885873ea28b03841885143822e0c428a0c7c10f021be220cc073096e0f8c20c46f78eae1f6c37b511f81360434162911ea27f206c3c3513d8d5e20644148826a27710142d6513980de04940af513786020eba40dc81d10351c0e38180da8c5716c431550d98216436289ac4b90c6144ce25c80ee8daf042436b513184620952897c0e30c61437e03781f521bd44b607686308ea320843a8474b902a1d2a895c1f506860582894c73f0dcf2054373416180de0582890c06905024482893c06701b644240ab5125823215e41105123809e420a890c03f00f51bc641186f0a0c7198435790631019447e02b80bc8ea7208c3a95107a20e1d2a881c21507a91d2637d88210ddd1b5e04d804d01791b563d280db0dae1c12363c7490e9e1b1c36a86e30f46440a88ec6ff01b51b3e06d86fb0dfe1b1c36786e30f3e440e881807ea23720543cf51198386086288bc3dd0a16105a88ac07b000a0542889c04f01094446050910f896a03ba886d10901b5441688280daa217205438a51098e2a441e40a86fea20b1c0484a8150a207002420950d98136070c86c471190421c42880c067008203ec0b590ff80f6436e06d90db0dc543f6038834104e11ca63ff8728a1d343a43a450fb83be054287cc8210e911c9641187248f3720843cd46d38e4a1b2e41186fc8017061439287290d961b4c37e87ad01b6002c22850f78e521ffc3d650f58e76082a879c0e1061143c60848084a1df04940ad47178e2e1ffc3a650ed82a201ec875c71121d3208437150e78e7a4396411870aa1c71b543a750e1906e1fd641487f4a1bf0d0c0ad425d8e9e036c36a870284af095c010825ca1bb08ac1324763860a036c3b190db90421bea86cc0550179435e038823104e1022e036808a900b01c411882728db71b6c40250d580e60f8c20e506f804600dc12a483380a641ba412c6bb0dc320cc3708777904a1aba36fc6df0eed08f611d823d0cdd434e058849c8ed320a43b450d18f0e0eba867c4e909f9433634586bf06c61a7a36ec7e50dba1e2c1d850cba11e00e2864c50d09f91dce3c1876b906a1dca36cc76b07621b643c350c7906620d43b350c5864e424635790910ed51a463388690a187187c2079042a183053c19b4811902219823e5c7cb106a1cba390c6dd0e4142fe03c85151b2542f641a87caa1770df41bf8321053542e639990b7903a1daa85ac0b10426073a859c24105351b1630884050929139e29286bd0d35137e27383fb00321e4c41086c489ab135407184dea1631a0c1c98334846b08d41198380a15f0e04856c09f04660a6a855c129029141de1f59076a153028425d83eb08c9429e0928148a147428c709842d1c15429635e86a2a147110c2188e08a14305240198258a13f0e1c1c0509d87161ada84dc0e301da086a84cc0730831021e0888086a12f1e8484ac7ff0e2d424e07380eb0071424640e882aa11f08d411b866ea11b01cc25d8418a11701b408c8086a11304440f68218a10f1a243505085822207b410d508382221f4e0368086844720843e9421d8446038410e508180da044c044507f822e41f61e58310a0f7133c3cd907990421eea83bc0a1097611722bec57d0d6d41d636086b6a0db02841f2906ca0e712dc20dc07307c6106a838c4b709b941be0368115010d41b624084b508b941ae25b8418a0d31abc1d7882710521e12833c38f0d6d41961c686b6a0c720d441250618d52180c22785f88fd720a43f5505f8d52150c307905d855e416e357875f100e20b282cc6150d6d415e3548543089e14d282ac5c504f1414e40b9051906a20ca827c6710cf6145c348504d826a0662825c6710cfa1a42824c4eb09da00e213cc23904f1411e304854708ed411617e860b055d) (ReplayFast.packedGroup 6 0xb841d6839ca483010c07e828d088201fa91fc2e1075a1c0c3bf839ca47b03dc23880490e2948ee0218429082640268d3807ca00f4024806843f200d40262148433201148e602680bea46f12e431752358c2a126a919c66f211e00e42ca825aa46307941988150a45f03e40248473015548b608b9223223148ae2bd86b68697057c1a5906aa45307d40ae522782360c32912c035025204ac21085bb8b7617043375223a1b20b2c90c434b867e0d2c1f7c3ef07da19ba90fd0d903860b2c90f46d3812e0b9c36950e9a1d2099a910c0590a05454e19891530e2e099290fc2c90afa486410e50118af2135278ccf19202148761dd920ca4370c4490cc3cf07921ada90bc4b70841474616591d0a42b420c0f6801f02b9484e2a7820aa4231d2c132520fa1d20992906c11b0621482e25287a6a41300cc0a45207878a1ada902c03d087611cc03e9155a2aa02a28fcc3a9071247e28bbc06f22ed480e1df9142a4030ba488e51ff822e13628fec529031147ee0f08182a3f30c6c1c051f787b210428fac20b01521bc439e51f383ea20ba8f8d129041547be23980a8a3db0c943b48785075d15ce2b9820a8033054c84a80189057042c41542cf859e0b3435b51eb87c642628f4c0370815479e3d387050dc61e9403f80090821451e2b785070416451c0a951e58a16055a87ac7a721e9478e11a8254a32b465410551e1805209528efc6b70c22095a8eed08f04b5476e373807ea3b300fc38551d78da21d9a8eac3d90825474e1de8364a3a3124406042d5897e03ba168c2d50d6a0b428dfc6070fa146e63dd84cea32b45c439f518f8e1601f28c6c1f502c1461e38890faa307043c24780c0a2f71bcc8b8c70d0281445e35791138f1a0ec21f4c3e907ce19ba883c057059e124c060510183c61e9a850c07b21d643ea823c325066a1dac3b34835809e1f4a418c7b7101920be092815c905b05ac87d482b89ba46fc26c435f80aa070c8dc435786ae199c1af46ff80e21bfa005c09900151c56049871484bb01a412e44e580d2441a26fc4e509bd1b3e04c86ce90530b7c8c146c780d61b1a413c1d92201208e07f919490430bac8c7481d8956445a40ac05b21411d260398748902707648bd48118946461a403c0932319200602d825480ff019403f407b80ca01ea040c065010101f6032807c8107019404145f98d4e17e22fdc6a70bf517de35385f68beb1a9c2fa45a18ce616820c1c0950305099603482648157024c05540ad812602b214ac0970529061604a8184831302540c4441380d6104a053c093014d114e04c8452882301ac208441780d6105a20ac06b0829061e04a818684d301a4134426d80d209b2133c06904cd09ae034826a82af019c0ab415380ce054a0aac06702a90546033815088a30264228445581321152054c09301511ffe2659046865319d419443278cea0c9a195c67506550c9633a832488af026422b45358d5214d235dc6a50d750a5e04b82968ff301bc88947ed903a20423bac81d0ee91c7e40e871e8fcf20743f647d190521f423adc8290eb51cc641487308d9b205436647c5902a1f123a3c8150e8d1c3640a870c8f4f20848b8478f90421e9a3c6c78f0f191dc63c787708ec31e3c3b047398f1e1ce23f2c7e70fc91f3e3f387ce8f6f1f9c3db47378fce1cda083c807020d1fce40387f88f6b201c3da47ef900e1fba368c8350da10f8641a83e08fbb20d43f947818f021f723e4c7810f911f063c087c08f331e043cc47db8fb620022a6c7ff0a991f663ff87d88f8f1ffc3e347418ffe1d02364c8230d911e5641187948e8b208c3a246af90621aba406c82f0d5d1f4641386ae8f2320b4357470790561aba330c8130cc11b4640686608a9b1f442a643e18f220f82083c707020d006636880188d9b1b3400c46c98d92006286ec06921b943ee091806721f5471e0eb91c6a167027c85950ab80b642aa835c07320d5473e08a907088bb028422e40c581360312060c09b01814156038905484e301c4138445f8142117a231c0a108c509d6038827484e701c4139427780e209da14dc09f0535058e0378162811b01b404640bf813602fa05ec09b0179030e04d80c282bb01bc0ae504d813a41320ccc09d03311076039841c883f01cc20f508d87d642328e6c053210509e603882788e171b94411870b0281472e30886b6810f01bc04351c982ee082a877c1ed00de43ba8e3c095024206740c151c5891e13628e1c2b323831db43afc8070ebd448607e9120a37f12442be51b98216026c05f80bd043246e430a838b05a546f610d91b7043146ee0f68160a373042c04d80bf017a086c10c8615059a41d28dbc6c1236b0e2c82c4087809a021a8d9c6150929454e0f080690662454a8b3c55f0aba459c1d0442180e610828d8d10b0ef51dfe3ed877e9e333f4c1988f18a35f15545d147b18f021ec2391c8210e4546b6013803304e145a61d59168a357049c01c415b80e207b41a3815aa2ef07b40775115897e4452380c0512101022603680510111036e38080daa1e3013403690f08e93046c25b80ee810b00a401080848e2b1d24055408f80a6023a37fc06501b6019437f88150e2a45da8d4c44f1639339e2aa8ce6a2ef45dc0a851a78f361b8a8d2c78f0f1a0ed28d1c7250f39468623384d8a33f12fc31846fd81b61ea437e519d8aaa)) (q (ReplayFast.packedGroup 6 0x36229cfd39d273e35c4037806d274305946c4539f80de4e740368daca73b4e740b581711d354e7675a81671dd9055e136871702ad4e6e6c881651af14e660b38f1aa72f08841c6821aa72b03ac03980710d124e4e31885d0a7230ebc9c7c78d107923461c788d09d3f05ac0b88e9e90cf01cc0388435050a3f82432c867270621929c6c2831b7d4e2e6d482831b554e2606f83109ecb0a141468f64a70f01cc037806d1e2e37c40b58f749133229c0a78898a70b0a0413e8fa0a70701cc03893818b26173a9bfc07300da37c47fec2811ff94df600d802904b14dee07580df09b94de60108270a6ef1ba43d0842f0822002403e524383b6490a9bac2df04b91b1e3638266a6e719a43368242a6e30a6c9b7c31b26db0e1c1be536b83e205729b4c3d9084a10429b3c2ed04cd476e26791db0f7d4d96029808a89ff008c0158031006e412427f5363897e10829b0c0ed01c608829afc0e30c654d76244935b87ca11729acc121034606129abc23d04e14d561c486b6a6a714cc0c446f785ba1bda9a8c06703ce1c0a9a7c3f30cdd4d3606f80dd07ca017401c534b80ba102a9a4c1e502ad4d1e3c887f30be91f363f987cca68b1f743b3534382ba0d824a9c38512a54d060388273005e03ba3e5c7cb036511de3078476a13b1b0484e533f809e022a99ec68b0d354cee0f79198a673164c2d347f18f6e1fc299bc60f014a11fe3c887b508fd4cd6358849d0aee13ea418c54710621ffa999c61b0b1a17d2998c38f0c2a02ec16b532f87260ec2996c05901894cae80d8df90852408a994cdcf1f9e10a47e853279f823f4c2f98fd8a64b267c2ef88bca6471a24990c6bf0d394c7e38390e9a16e0c927fcd0e900fd3c2e7858fc706623fe298ec5250d3d4c6e342858d20c54c66982931912ce15544bd53198a9e157c4c55317805e09c298ac0a1013a199429f4ea99d6a3aa40cf8e22a6270c9c3b8881f0d214c4630986b6a5f7026c04f82d705a2184c97d530f8fde1db2986c315261704f41935309862a0c9a759c09b013a0742471ceb1033e386a458c8e3048e093445848e3912e09244714ea7813e3a9c984819f03463aca984cea70136027c70f819d1cb14c1e22785f4a1831a1c86053058142027429e5303813602740e753018bce22f279ac03d00f53a9e04d809f013a392479a81a71d4d4bfe3f985f6a5fb0374188524d8952493297dc01d005e096297cd2610bed4bde3c886db0c914bce33e92f2a5eb182440652f3866e4bc634886df103d4bbe26e8498a5db0bc432452eb81ba0c32974c23904e54b9e87692e5a1d60542155c0590181090633a87690fa20aac195423f847e090433752e38cde09041c052e1812e0b7438152dfa5320e3c05f52dd822e4b6e1e58308a5b3048c88452d7813212ac3d352d585d607a488e52d3821a0ae406052d18cfe1aea967c11703de03ba966c4870d6d4b2e25f841ea5930f2c1de9004a58f162c2d052c5a33203bc04e8380a5870bf48345009a0121042960ce2f02de385295fc6bd257b0d9434f52bb8232042c7165249894610bc9248414a57300f423680a8a56f14cc22846f785421bda792c44508763c9237bc0a70dee0a4a0c1c1df0246060a95ac7e510194ace0258140a31f10fc8c752b1823e048c70b52af8d921b92884c067221146268c48292a55b08ac14952ab80be00e2954c599254f1a3433752a5896216cc20952a383e204b40b148e589762392886c1d9221a0552950c54b014a11fc92a81b4a53f17dc602c39113430a3c1bd499d8596266608680c092ff42dc3c3495387460c6c1bd48d18176074a45ac8b515ea179c60248b58bda178c57748858d7e1ada434c61d0d7511e646887fb08f222d439b809312a6221404a81b3133225fc0ff886892d71cc43f048b592a6221445a899d0a9225fc292847891a3268404c809711a1254e936896b12a62682948c6070eed4a0627d925f8cd2169a4ccc8b50a4a26724c6c7f324fd24e627484fa924f149486748e587d6108223cc479252213ea23cc479080a26342f2892691a349fc4cc447987ea249c45a899d0126025c49c8609253e151c2a5897f110a1af4472847911a24a043ac925ea50322d44ce86bd0fba0e2494086b688f30264049838f0d6e184c4c689990992495c3d98478a53f0fd404980991272182423e87b513421a94472929d8cea1e4294dc7fd0ec2411294cc10f01814a5e18a877106494a560fc8582a527180492b5291934213a44a9896aa4ff17fc93f528f89d21402940c9a10132025c2fe9280a51b13a4945c4050a0117e630287770fba17e2944c6c10afd4a1e18a8393066d4a163c887f30bf54a0e3ee875892a7157c4a95281933249fe30e85f8a4fb08541e8527b8e6e20323d9c7dd0f6549e60c9853aa4ef132c93ac60908f549ce0a38500a4e3165c2ca8038a4b3152492c526f89d214e2936c19324d713a429d52698426083c077526785fa0ac2932c3870d6d22d62f688b4a4c71d8415952618fe61e4292fc2b3048e22d292ec3850d6d496e04c809324b5495e04c809724ad44f689e8690a4b7132c23d5259812a024c10181b2a4af162c2fd52558f6a1cd2929c0690f46446c871911d001e099a8bfc09b22fd494600f8254a49f016405f524d87ba10d4925c4132493469c03f524780ce142c40e909702ad49160d380a6a487) (ReplayFast.packedGroup 6 0x362428584af01d61e9420b85b10b7218cc6fc4eb59ba22564117801300e601b476e8dff1d6a35d27c3c5771db21ada75ac07300da10e470485771d6a358476c86b71e43500c9e94eb580da01cc21c8e090aee077407a80491e423ad435b4f2181d6037c039806d00c600a426c84670c2a120c14d8e071bc212ac172871505420c346f24edd802608bc4ac85251fd23b3276cc0eb01be124426c4ed3885a4f82766c06f00da109c6c54eb59d6a4ffa764c3cd241937464ac822f00e601c40368dd3084e37424acc44112b13ad629293dc838b07149154e9d854a02aa6bec57926f5256621a822f00e625646bbc4472069256607580df09ba01cc1178435002601c47ed806f1e4215e47bf816b050a2112482c50b10b5212e2b187810e3508be009822f109610d403684f901d6037c0378d65277a142c6bc84d70a4a2562425c01309f2212a42bc06f00da07740f38d80909708bc009884b120a3a7421a81e7095e03ac038806d00c635e46b688570902123c2bc85b71aee353c6b4881d01ea446c88e82ed0c6235f274ec06f00da10d46b24905909608bc21a89049ae74e241e6c3cd240d241603680eb01be4f8a42bc0930132353c2448d76909710b4117c073045e212c76f807300da111c6ba484b89f2004a117c90500264dec27c807300da4fd42bb86b70af2037c037801b1aea3a7475c816b045e4b7c714852510ae4f7442180a5070e212a117c06d00e635d40378e9d03ce01c4764806308ce12042478edd1c520264255822f1d5a01b40398d7501f601bc74e80711d92037c0318385070e0dc41878ed91d9a0cc491f422f82d603ec1174d6f8ee20caa4a1c53d0a66250a482c905002603ac06f807300de13e47698e9b0a1635bc8b78eb49adf01bc74d806d1ae205ac42d4905802601cc03684f91ae23b4c2178ed4909f213c6f8843f2025213e21984251bdd08be091822e8027004c427807300da428a427c43500e60982009c905086a24140398071002611247f14013920a01cc0378013078b11247944013878a2414039801310571124806401383ce24149bd80eb01be01cc031802905be004c0b7816b1dc23e1c6b7857d27ea40dc41593ef09b248d4746903d09560a6c91e82a11fe9004e16f8905050203f40f391ff26f6004c8c8832d1ae601cc77090311ade4e942c186b7077a213c07580df09b21854a0053a581d21b041d4537f81fa0a0416f87a722121b8c002807aa3ff241403983c500e201bc8ff90211e3a3f5c800850b0502229a8ffc07300e201bc2198f171fa24dfc6b9c507114d24169bd807300da2414705806f1b26142c0388dd9078a37a414188a6920b24146b78d7327ea10c4039806f00da363435b85070d7a25626b9c07300da10c421e8dfe9adf1acc0e28582920b0f14039806f00da35bc6ba8d711aca35ec28584251ae64fd48ff8905114d47fe07580df09ba443636086b7078e160a4a3c50710b50f164a391ff221a0f149c451ff8d661ad407580df09ba160c90c920c928f03ac06f807300de01b44a3910d23fe37c46c48df7084a37bc26e93f50afa4f9a8ffd10d01d6037c039806f09ba47fc8108f170a0e4e928ffd10d00de10a42198f1d2032142c9fa857d27ae216a886c07327f24434219842f205144368108445203d40ce039806d086a428a4a3c947079a4e227f4c50b12b317ac4ac4f8d8882112481b4947a3fe160c9c4937b07764ed47c6891f00de01b46dc8e131b2615c428589469f1b12bc038806f00c610bc2198f8d1fd23cbc81980fb02d6142c420910ca76b4dec0399405123e4ed4820540580e601bc0368db31c1615bc6c68507128d47fe35b80eb01d2037c1e582210afe47fc30a830ea807009c00d838f02914fd607580df27e9500617e884aa7ff009c00d8148a7fb0bc414093aea7f707948c841c5804e006c0e28148a7f301cc0368df11bee10ac6fa53e7a7ce36b29e9c0df00364f4a9fbc27b26e94fd624684d8a7e7037c18653f183260c6c1be53ef81d6037c24184d8a7db195419353eb90321da498453e9866240ba130c44708924102117c19f04c108b6117822d0da14f9e0b693e58a12216a9f1c4dd1af14f862138e02a7bf164c2d453dd871a0db29edc2eb232117463b4832a8b9b174433185cca7b303a406f82209ee713e478acf1502d63dca9ebcf1d02d63de29eac429202d4f4e0e480bc84c3024c01e80a90de61bbc373910b0f4e01ec1308150a787069c9e153d1a7a23cec0d18e5ea7a3069c0ce8e50a79f1c440a853cd80e601bc9e5ceef02ce3ae29e4c2c90611443619882eb22194f1e30a80bb09394f161ee8450a5b3077c96c4d6790321da41924d559aaa35a46a7819f1acd35569e28d55034636529e2c1a7033a354a9e1d17b01514f069dc8df0a77f01cc036842d1be14ef6039806d085a35d2925c017000e492a9ddc07300de01b42168d8ca73f01bc036939ea77310bc21d9012a76f1a2c1b193209133111c2f7806d00e601bc44c8d8ca76b4ecc039806f085e3ca40b58f86a767133443051ed862a47b29d8c30107693bd62848ef4a4770f6491d53af80e601c40368dd31f2b3e541438fc8a75b09ec13e8de8a7574c3c19253a987b20fea48fd3a9123e251c28c8916923f144c28a891ea7532184428850f10b54e9e344869aa74b05bc42d4905860224129d1cdf702da))) (q (q (ReplayFast.packedGroup 6 0x18a117c48109b108ae0f3814d8a16054a031c22f029a01cc031822b01d6037c223916f203d08be0a6801300de01cc0318f1702ce251c810406384560534039822f0aba20ac2ae839d002605341e2813900e60984421844902ce03f4039807100c63f8c81e82df224220fc3714843a19e41b241fc1e725ad0f16039806f07891576009814d045635f42ae4781854a029a2aec22f01d2037c039807100c61e040b3811f107e210c1de82190336111c7f0900b05be03f489081e70dc61c4439187a702a615740c2885d03263d6a421c78100e601c422388671fc2402c81782df01fa4fea3c0c07300de21b21cec22b029a01cc7c68d7d07391d5617e83b4873b11046bb422f87964e22115c14d002601cc1178f750f023db411593f3059635ca115c07300de3bbc08f80711ed204e49e6803f1cbe03cc115839d0de6029c14e8d611ec21c2c8b5439d845601cc0378eef023e04e49e6803f22e108ae0398e5f01e601bc777811f00e23da409c93cd007e037c9e887551efa079417583312462464438c827d0efe3d841ce83ab06120a7415b822b1ed51d5606f807307760ddc7b59165045701c40398f6904560b9407982930eaa1b9c142807a8f03004c0a6822f00e604e40388f6905024f34422422f829a01cc037822f0f02216c42181d910db111c7934843829a004c0b8807300e201bc4368fe11e4e402c421912090db0534009817101f600fc039807100de1334105873f0dce1c346f6912110da3c126f6c07300de3c34436c11f0281216e0a684470f0208bc0a6801300e601c4037901f1fc23c9c08f938907560eec9f491489087047c0b891d88f0308bc0a6801302e203ec06f807300e201bc00d819b034e06743c08fe11e4e3a2c7ad81d9017a0a74421911f05723ee47f9916b044e0b948c4484380de01cc79380711fc2402c421912105024644371902f0ea20ddc9568ff2908701cc16f82eb05ca40141bb8fec8f03111c0a6473d81be006c0e08dec845f077407580df045e1372262c27d1f4908be0a6801302e203ec01f813901be006c42d873f0dce01ec262822f0e7a4b7c42180df00e6006c01488d1061a09546fd473d845e1b9c0b8803f00e601c4037873d1e0a047c8b8473d845e05c409c80eb01be44847c3884309b2037c03988d1091e0c3480344c5829a004c0b881390e7a074c26288428e7b0534009817101f600fc39f86e70e7a1bc407580df0f0221b48d080a89bf74ff49d7916b1f49358600d91e0923f0f34184486d8d6a01cc0388e7f1cda44847648e768f0305c406f807300e2069c7369121070a0e1c3c0485b8ace0534009817101f6037c039820b041a069c1d5822f27a213141c383711d0a0eb43c0c3091ced13160398013029a08bc0d38171098a4fd42208e88898b01bc0398e3f0d6e15dc4a38e8c845f066c76e80df003602fc24781391f0e140a0a6c07300da004c06f806f1be2363408f814d10b6382c2628db302ca07640a9910b0e7e08bc3c08e0910da03d40808d611bca3e1c76c83cd279121b62b3806d00e601bc6c681d902ca082c79081a71f0e35823c0c56700da01cc0378d8d03b2047c0b2815322161cfc38d878101d2009c081820b033606746cf81990a5212942b1486585be036a420c1a701ea02a2262c07300da216c705806f1b1a047c43284c526f63822262d3d900da01cc0378d8d077a37ec0f280711ba60f2c6f282df0662210408284c5224e20840498d9f03763582432c07300da216c705806f1b1a149408f8841042a0db2420c07100e601b46e9806f1b1a03a406f821904360f2c1de857903ce37946fd8e0905be041419884a51082449a42dc06d00e601bc6c6816910b50536036807300de36340a6891e838b1c34393414d80da01cc4368e09045e004c0378d8d1be200ac00d8865029e05940a68db30af614947ed86b71d6a1854309840b03893ad6252807100e601b46e980df20623ad416f82eb1bca4b241874eb5a38e01c4039806d1ba6018c014911d0e963fd475a51c780e601b401480971d6940c606f807300da041496d8de49feb08ac17290dd0bc209b27edc3c706d93c86036807300de36340ec811f00e2374c790820b0e7e1cf48858725246237ec1b891c71b3d3c86039806d034e358476ec0df0036066c6f6c387017925660d391f490db08bc036807300de363400989591b6605946f6886580da01cc6f885eb10da1a5c2ee85e510c937b6036807300de247c6c64ddf8d36374633284fc9abf011407a93c292b301b4039806f1b1a15e448fc5071c1522662d388618cd21402117c06d00e6004c6f8806d00e601bc6c680e901be247c705852726f638241178db304420d8c44c93b2845f05942b88860802703ac06f801309ba08bc4ac81c580e601b47698dff08723822009c959045e004c074807300de01b403180291ba2357c6ef8ded1bfe36cc6c68d750af207140f38e0906be12946b0804901f211cc83f8de505be1c5414e82a11d6b0a6c6f04ded80da109c6d885791da50d7e91690d905860d7a6efcd5f12b208bc009807300da37c46f78dad084615e46fa4d5f9ba22564117801300e601b40ee8eb51ae237c46f784af08460f646fa8edd1bbe357c7908f869bbf1be407580df00da018c04980f500921c1417582e509b237b46ef84670152067c1bb8d9a9dbb01b40398df100de) (ReplayFast.packedGroup 6 0x178c2f28cb8a4c3101c939525b8716221292bc5012493049c0a45247802624aa47fc01311fd491633d902ea47b04e419340eb862a0ca2015c02b01d548e635e86b6a2af455c34850df8d060e4c35d40eb81d61192764c3f308c91f36764864d0c9e17ec3e685349d931ddc86f90bd1d9148b60f8812d033148ae08c84dca44b1b6498452078b2647ba902c55f19e547fe10181b6a3eb4edc13885cca3df1a242e451e18c3e4caa8edd0b7065547665ea8393179942fe0a790be8ba3174440c51d18abe33c28e4c02304b1471e11985aca38b133465d51a1881e3b828c4c05f093945c69f5904aa2d749fc30e91658fe620ec35d515384a616b28a4c6a52165451e85b8326a243187c968511983d603ba87bcac70bb62b1286fc6a7250942e630386ae91b7004c46d50b3a4fe17fc9304a0183fe2802851c673206540f610181b092d7080c2ba896b036140ce35386010b164a12818c6071a6140be288913ca017080c433500781fe476a802c54b266d3fd60ee91468da70784369439d82020e724a1c0f512853fce07f93769fd3044404646f781ee1bda7f1c06925a93f6e07d91c89f2b183c9504f8d81fe49227c3c1e7248d3df617383a09edb0bac8a94e9d897e48926fdc66b1bf537b608b8dec808f011c74e4f6b83c64d4a7b4c0f923dd3d6e02292449e4f182492d4f2181f2481278bc2e705252076035881c90db1284436473d821a1cf2420c04510813c1630092c69ddf04b49b54edd8bfe4cca76cc10f23a1201e07988069d9b15042a3893491b3122c16188d891d3024c04b888910ee23a444148d991b23b340604ed387ca1402766c02105353b2632d85349d13064c29e4e85832614ec33683809c7f38fc06080c501c649b42304e3f80460154947846291b3038c14d803708bd229685c83268f7304e428045f9912a1ee471f85f9114a17f4444890d11b2261492d925524b1236645286b10bfa025404c809311b215fc2c184c303f211ec92a81b29c7f49b445286750bfa02640498e851d6a1e447448e3e9d6b1a9435489789d1317e44c286b1098623642bf4e858bf222942fe925b0f6a19d44b686a90f2126a64ab854f12d91ee644a85f90f7226142fe88a524b61ed42fc86750bfa1e4435289a88f7322542fc88a50d6217f404a8099012623642bf8583098607e410a847b0f721ce40d988889253093415948d98bf2149449485eb134917e62fe88a50bf2026404b8e8524ae49fc46c8613132d3a162fe86a71cff19d493045f98d4e19d404c80970bf20264049809720b60ac432087911c7f1ed423d48a58cea17f404c8097114a184449e86a724c249fc4a04991a0b60ac2452c8a50cea17f44c886a724c2026404b927f132d23a692b824d24c61ff2452ce3f11d218542f388a49c7f17f404b8093049a0acc3ae90b70ec219d419286590d5d23a62f3889091c30c6c1ac4895912a23a417d88e11185384627d88ef8cca1a6a474c8e9112a238446185fd0132024c04b82b10eb21f7493f88ee91c3184c2f388e08f3f1e7c0018011201137ee1be8383070e42ca6f6c3cb043d09a692582689baf19ac2e74da58cda0d726d0d0eb00f9364608780c28d8f492c3634d7da73a37da525c5e5149535de346841c9ae735cc65b861b197535ce30f861d1965358634685930b9129be5378d538bb617b45914a6f964e177c65a426184c2428a52fc381056e42ba130c43504c129665258caf0bda2c82525c5ef0bd62d6a4acc5d50bca178c65a4109821248e238ac0f9094e1c524a8c66f07d2247e2cd803890db0f6c234845090b70ea41c2838090af08e414d44c59f2a0a04262484583da042c88c482b825a437a3c0c7811056297c1258a669057091c1248a6e8f03292452c824d14951cf615c855d80b202f21e2c21b213a08620dec08d0116038c011909880c716e49b34013802606f4031843500de01b42188d928027018c21a806d037a01bc009806326f610b46c8439d834e1e02009c063086a0e742bc806f00da06f403180131b02215c2ae885d078a216c4158d50878b12bc037806d01be006c1e292df0e7a362c23384851afe0f646c78121033a14cc22890f7030920ae037806d037a0e74031855d10ba15e442b8d8101ea0e1c03681bd00de01c46c280630b6e12bc41580df1ac2360c482891f1b0d15769fa8ecc873b06f41ce806f00da4eec6c841bd873a21b40de801300c615740b28844929703ac31848a7837602fa422c06d1da635f4422486d90da06f44158063002615740b388a71fd1251e29d8464914f1a5c292850b128e252c2f488a6928f03ac06f807100da10149c184d712a216dc6eb4943808a2562482c22727ed21b6216806290cf4ad42ba485d8aee1ada42dc0950126025c036885b1aa60dcc6ad485b812a026406f806d00361cf496f84851b4121162138db0837b0e7400981bd00c605a49f241bd837a157241fc3b50aea1f943c541bd802606f409c8502837b018c0368013027220ac0b28db9206601b407480df10864fd4708937b0afa44342858219037a250c6d2482b802601b4415883f108a059c0b48df6908b20fc031806f00da36242198f1c907f004c09c882b273e01b4031806f107e36242178d7d273120fe036882b0026059c09c939f1afa4efc6fa482b80da01bc1ce8d890abb241403143c581d6037c8e2439d886a)) (q (ReplayFast.packedGroup 6 0x495c1c293e7281642340ae8885090603ac5d38bc881d703ac3528d33238a33fc1268a1c81d7152433a8707101a42dc39b81b103fe28f407589f696a715245e08675178e34e49de8d30958b254c1d193c8955751449368aab1591289e3f894551a39287677e850b1f711fc64c1945124da13a429d81810cea112c5a98a1d07ea10141f29113173e117c26a84bd144e337c5e48ac9238a1fc47ca4a278d4a20c466e8c85240e133466290c319b52876a28926d09d214ec5a9819503024e2433a844b0a0204e456291131c7e277c66f8bc91592132c052815d19fe1354721850b1d15277e87b8b9f0d4a203439b87b7144e06c40ff8a1d2822277a562d45109d213ec2868501027249b429d898316a606043088ac51a722b248e2896b277631e2562d45108b213a4936853b16a64e240508ac50c162e9e2aa8ba6958b13a45dd86a50c22140409c81810cea203439b8ac5036a028c24e84e909ba037c2d385af0cd6198c9194ca7854a0caa562c61115892eee3088549158b4ce454b85dd15892d4e0c084e90cea112c5dd8d2919aa18442028ca724ae4ce4a058d210c5a2394679861f081e3ef41238b529307260c656465799be195c5644983a8a249b4274853b03024e2433a844b130633545cf944f07ea4cb426a914719be2f2456491c5106202946a45147a1ee451aa27d45124da4e24274853b0302260c5cf844b0cea335487b944ea28f1a9440685eb0e6e1edc6428b9728222a5a87bc5490a8e2a8a66acb9f19a9260e050845b130643dc3059146a1ef13a420290f70a92513a87bc4050c221a3c99c90f693071014308898328b200e4a0585aea8b3101430885970b4d498e9318d30a8af153c67f54558bca329a902d2051a0d514e1f28462973f18243058b9ea8a3514ca28919d1a2d514e68392051a5132b62f185eb19592f063058607178151462a7855119fd513e28084fb02721434328544d8cf64deaa25c2fd285709348f651478bd62e5a1f9c4050a021844015866b0b2e0fcca148465024e03b425a942b033119468a386510cb24c4aa24c0550179511e20286110b4d2ae666f854b157151160ff81b09573195c66f4aab9572289e2aa8aaa940b152433a94450d4a203439b8a27288e04f450254478a9206c40ff8a04944f152433a86a5101a1cdc81e813d0aaa289aa22c5490cea31e45e48d33049a1fc4a22903c8fe304f452246578cea2f2469980a5049a511c09c850107ea11f43f887b50cae1e42a23c675036a51163998739216e1abc32c8328a81f19d43998739216e1abc32c832699ab34a466a8ab917761a94a07503d8a9240f2534cac10c1a29a24b5c54912d5510e2a78c96a8831544939543f849a092c56d5225827a07f49124cd7a87e150c2a08cd6a87f34242a38ccca87b30e463583931a3150ee42b9342a873122428154378d1a166c3375435849a092c56f4cf58abe154467a4abba86a34242a28abaa86b15042a48ab2a86701e40bf543190ae0deaa0ec6690cca5072a17c0b7285b101c24e542b8142498401c83e5093a06fc280542985360e028a3c671228d316662c85410a8e333aa13c315262550960a7824d1df544f6338913c98b333642a18d0a98af315c62c854318c9315e2a0854718ad508e33c94218cf633b2a0fc54114a92a0653f854115014b5635684fb0a02143409c869125aa2062a0ec26f0ba54ad61c492b52591506e1c8837ea7db19c438390b709f61404286813927da4deaa07c54b281d1ee685b87e706521ee42d048a5862a04f445281b4a83313a427d90cf07ca4d2aa0bc139261150565df824716ad451e9bd87070caa451a919d40b2465504e1238b4ea61f4c3c7824a678c021814533540f901a029439b87b7281d5046052940f88fa06d43dcc3f50f71348e69593b51a452a86a0785470a922a82a07ccd10a962ad2a06c68d12a14cbe101932ea81713a4a04c05f00b61402a03c675252d50161c99068a1c318949da90e125a1500e18d868b0cdd500685b93bea38f471c14d53ff8cce173a9fec31b07054fee12591ec95a309341258ad0a38f165c8e353f984e2173a9fbc181051e0e029f9c55f19dd4fbe01b829aa7d7080c91253e9821602f29a2d34506494c7e33a931ea7cf0c6c4a983a30d160d8c42b8358a7cb092c57053e3874e466296ac7690fea4b54193530fa61e0caa9f0d39121bd4f761038866a7b319ac85753d786364f4e346835ca79b1e1c38f817e9acf359c82553c990ae2382604cc0d0c4a30223f8c47d0fe216829e1c24d277f0c541924e8587123a129a7c3f1269d4ef612686a51adf35bc35753bb870a22129dac58d0c4a17d29d9c11b06114a5e94b86ae81d7093407553af870a0c6c1d1837ca74b080c88b539f896a15fa912c39324494e66261857e9d7f09141924eaf9d5e3afc0cf8e30a71313c40cb853aa70712d422f537b8cea44f29bbc31b2551444e1f584bb08bd20f6889883ca6d70c5427190629acf0c546b353478d4e162c3009346a6cf0fc409a909308c94cde24084b509f613ac2748464a66712d426e52df8d12174a96dc20303fa28d22e8c5d10d214b5632e85faa593028482484fb09fa0f94963c14500714ad605083e509f200e40c781d0a55b345467e855f1a714a8623284b5093928065008a82a50b03b41d451ab814213ec27e83e5235549ce2aa8ce4a4c7) (q (ReplayFast.packedGroup 6 0x3ef618a8ce31456053c09c86bf19c61a0430e83270eda1d9c3b786db20a21c8435d83911f7a13ec2868179193207e426492ed07a53ef633284f50d3511be6188ce31996140427684d5193228ac0af84c9029e3cac2378f229f2b2eb417e8efd076630c277ecbad05fa338c3408cd507223b4e9c886ba9d7f1da4192824716853a2e1d1831b268539f62f68b4292c7258c4b38611093602dc71fcd230b4d352617d8b429a4719a42cb8595258e1402689cd23080a48142ff86a50cea0e24689840519f534c612383249a4748140758cf30bfe1a9433a838919f6344e3c887770fe6414485e8d310c3a113c8308ac10bea0a3c1c8865b06fe060482b4cfb8a8634c2679c61109360e2467d81bf19e533ee2d393d90b5d33ce308889899e31a94227854322921e443bb828f0fe641441bd83911581339e18d89a099bf1a44286928099b709bc66bc5cf0b96331625f90988ba318449aa43b3a1be0e4c9c840eb81d60ecc93685d117932edc2a78baa8ba303ac1d9926d07e715448d740eb876649b485480eb0d4e19d4225860507e633cc23084bd240e174462c87910fe633122e8c6a70aa217442a387910fe64ed467345d18aaa32fa1f9c0eb07661744302926d07121a9c33a8bc919be1abc3b883f30a9e346461d867d205d0fce93683f308c60fc41f2850102724c2461743f38712184420283f30b5a09149df8c2e97931814353867508962f243c886af0fe61dc430e8cf30bea118c2c4865d07e20f942808139065209142d54c23851e506a5e4c02b0a8e1504679846319ae308c01b802307e20f9433c831525921404286813926251746302926d21520e2435386750896174466a83912302481c5e487910eee1fcc8288ac1198b3b74689854f19f52f2666f85412152481c302844b21c2339a2e8ccdb063618141c486a70cea112c36186b70c22118c01b83f107ca0a6c9bb837b072217443c887f317924fb476e8d36979343842a88ce6876749b4662926d01d60ecc66d90a907121a9c33a844b0c0a33c43c887f317922214308846108c612f401b91f51a463b746924d23a76a47446824bc9979231e669585eb19552f2635386750eee42f482886af0ee21e443f98389089631e418a8d23179134ce91e85009a470c54308840507e63afc2d64c7998f230c2678c0eb24da0ecc66d90a9071219d42258d23110a1844230846318b212d425e803723ea34cc18a868319e2338c6658d05193213248614cf18a8633c46694d339862150c6124d23a4da0e246918cdf99be3162691cd33048e49b46918b429a6749b407583b319b6348c6848c3119c60c541928771103e413c5154d238a86348c698c55f1981348e9368cf38712337a678c6a71dba16343fb852b0fd9336e4a98cdb27de118a66fd44707e719a41f94cdb880a18448e38952876749b41d98cc5975a2efc551c55f17490ece93683890d4e19d4225860515461e443bb87f320a242f41d98c6518e631e630e927f158217d414783910cb60dfc0c085348767112c35386750c0a2a8c3c887f324da1ddc82890a907120ecc6628cdb282a31e45604cdb88963b7466a8391158246049038d24998b1a9c33a86af0ee21b0c66286b7062a18445e4c32708c604e41f88ed2876749b455186a70cea1814357877107124efc6628bc90d4e19d430287910ebe41141478777217a414435787710fe60e24225831b076633541c083290722060432f8ac10a6a342a662c6a70cea1e443f9844b0d861adc308846307e20f949f68d2326ee30fa551c60524da0e2422585d1173e0bf45518cc5282a31e41d787850f061fd48288edd158231645a98d24998b0bf493690a9198a3356345831b0caf0e2432b4cc588960e441d791810f0a1e0c90387f520a23b746928cf1174f187434086ba973f3194639855f18bd2a8e936802b08960bf45518b9f174e04e40a391db07220bf4302926d0712112c3ae87f7208a0ad476e828f01460dec19092b518f231646928611267131e61c98bbb18612e9e3028ba7216e4efc5e4cc3118822eee2af8c2a974f0bf43ae8ab9056a19b419080a30a02102495a4b9f8c0a47b46188c410a8643846128c3d16a71844202933895470e2418d83b315460dec14790451593476c3ae4aa38722476c17e90d087670c6c3028389089604e455c83b306f60a3c82287590fba17ec32e90e887670bf430290a90712112c1c89181240e2a8c1d987850f061fd48288edd1a4a2b0630e85f50ca61aea551c13905fa18140fc81d301462a8c15a4ab985fa0e243ae8787208a0ad414780a306f6074c1c881f907651746015844b0d861adc3088cd708c2118c62c8c570cf2038c25e803700460fc41f2861d05fa030418792c90a024b5473e850d02720a8c2e84aab8d4a1aa468b4aa38ebe1e241d74a27848e4efa50ec67d26f528163e889f78f0a0ed24efc203281e06da4c1c60b178d1fc63058bc88caf0df41bd818d031e50ea243d40f036903aea28926d09d214ec0c086750896260c3f88bc1144e03ac1fa84870c2e43dc32b8ab90d4a20343db87ff13be337232bcaa315921a9441844879782121c32b926313bf4eec50246579582179454b40eb944e1fc45e0945124da13a429d81810cea112c280813901d643dc4ef865681d7514427485010272289c3f88bc1130649b429d819503024e245558b53140a) (ReplayFast.packedGroup 6 0x19cc9614c038ce61a9c3008777217a2efc67b91d709c62eee29a93f720652e9e6018ba717e52dde5fd8bad1a1643a412682fd0c3a1faa405c58b0d4e19cc5cf880b16da2efc5d68ba516ee187427190df26f620e2405c2fd1826310430e8c5f049a1fac86f8bba8fd7162c300883710761fac3ad87f50db63c1415a85f51016192262fc55f17e531062c586a70ce62fe66208cf717f2300a609cbfb186230bca154bd998e6319462f8bd918261a049b551d78c021a9c601824d254143a66718ba71a1530ee660855f19b130be61883931a150fe666583f919312fe6126831509c61a1c8eb93be979302dc0e94bab8c3a43a2555c24d26850fce0758bc907e62fe4555926d175615042aa85e7166d2ede18a867326f61ee627087b89757154435286730d7e49742fe8707216e4f9c2aa8ba3278630a2555cbf907e64f9c35f926d24ba17f498d8aab0ce61c1c5db854f17564ed46174bb7976e30ec9dac24d28014dee18a86870fd94dd6951815f00660c8ca145343a7ca2dc297fd4411a2133262a78cc890cf132c43343f381d62f041f952a188960bf433986af0ec20ad405190450f221fbc78285f307ea4a848e852ed8fa233a63c2875487e70fcc631c0eb179349b4a208cf90a9e34422d0c3f50b41202e05183f508964a821f9d26d17920fcc5e4867324da4bb497f82fd0a8215542b48ce90c3a1924405878d18c54bfe55587d10f0a318e17e8fbd25ed2f26339926d1792318c97f931b8a82179c5a652ff95561f443c28755040e28ce5198c6d8a9e28a2631cc6d0a9e318a863d0c7277d3b761268edca5ef1544977c555143d4bb62a8846e97f349b45fc51658c3a45942fb4e7d8c3a39f42fbc58b0bed39f63fb87f3216e20ec73e8326a5c718742fb4ac9849a2b2415952d5a5c650a25e0c5ff17814b4622d86de93230bf44c852c78492270295ad26108021b7a953c5e50bce2b4a950c4c3092d4a7e08881d2a5031e442c592fe8e3b1da438e42d580e60b52829c69120a61aea931c0ed09ad495e10389d8a47b17b457c52338262057a8a7c785229d481617e82fb161947d625a8460a3c743943ce51d185fa4bda404c7e51011471e1808ad8a38b3e548e1c05903a146be30e90dea293215c8a3c34106f543de1d4837ca1d3186c69250d1a1a22e0c1808adaa1a30bf417d8b0ea18b1a943538d38a1870c542ab502f8b2616aa7dec20707693e560e681d102160302796c593254d2aae3538aaa9dbb470c1924ecd85f60aba75fc3150cfa0cd273ec6550d7538fe17c83ae9a93026c05080dd01ce4bba428c01310a134ce04e802512b9345e36f837a9a27027407283a912b933fe04e802f285133ce26584cd17b933b62c6861b0bed03ae93680ea99bf337c4f1851317bd337e28c850f13c903ae0758bff948a2fe66678bff0a9e2fe2667c5550aa22fc2522cbfb17e6157c601497b8712154c1be81ef039925de2f585ed15c9258e2f58be292bb0df41bf809f0dbd20c604e809f06fd206e0a78f2c90070374072822126051fc61c486df00721ed60c794288dbf0c8419180388ca33b342fc45578cea43122a9c1cd03a2042c110451b85fa2ed2263c6a90d4e345223fd2a1093511ee08784dc866f1ddc85e905681d749b407542ff880a08b61f2845e840b0c842cb866e81d734cc07585ff0fe103ae69982ff0cea0e2423d80eb07ea1014201840918b208144bd8d17199e34644bb8ca10d4e131c67684d508fe143c051886703f2074c0e7814509ee13e40c68039146605742cb8f2f2806053c61d42058cea1aa41fa94570a9e19442028cc881d711ec0758c590a36333c68c8ced099628cc2898d170d4e19d45db86af0dbe1dc4676877712f2219c2a98557040e081463693e718760c54343814f066e0ce4401832505d608b498d824704b9146e2a78c970bde2d02075c47b01d60e24308849b0a3633cc2a086a90c221b1426186750712219c2a787b5110a34023dacc63040e28a228dc0b7013618441c489771a2511ee522847b0a3617ac650451b8cea1a9c20283f50a36194622788308a3717ac644447b948a206c62c851b0d4e11eca10937a88f7146c353838912ba332422786750f221ed4265886708f607e4051865103a52576353944c90371844075849b19fe291435386750e0e206c4ae867b19bd25764ae80b70136258a67fc0b7013618442a089771c7d146e288851b1451194609c8650948b345c2a08aab0cea1c1c40d8a45209e33fa699c2ff0aa2155464585ef166d34a628c93dc9a471634312929f25a1260e2ff89829a27348c44c913b037e478a679c50d09f6140c334866d037e42bc89d49639a46511a401c4e10cbe34ca237c55518b90bfe33a82ff1a522efc68586a70c0a11bc1fa840518b233646558791089e1ed4264847688df0bfc6948bbf0c0a1a9c68580eb0cea0e2467b84e319e6316466c87910d5e1ddc22787f30ee242f429a8edd030234942c985ab048a42bc189832485ff48142ff8d13175a187417f84051996326426485eb1a123e5463293e718620c542378ebf100511be6a4864887371994279869a85ff18745d689650bfe1a9407586750712258c6658e7d1a12338c3408f9518ca4f9c61883151f7a140423784e10f221abc64c8a2b20c64c6c36d87710dbe13240a78591064a0cdc19c8649048e0e6c2b082ff26e9))))) (q (q (q (ReplayFast.packedGroup 6 0x4e40a384c106260c8418d825b26ea0da489f858b07be2e944ac85571872150c67d8ba087bf03ac292814709820c8412d838906360da41898139005643145cf852f03260f7c35b8d0b090625642ab8c39068a09342968fae8a5f0c841c4829b06fd130627a8147005603ac29290c5173e0e241be837b03260a3c49592ad18163ed4260858b0ce630e42d087f70e0e14b42fd437586da0d5a015c0eb0a4a0e24015866d06360dd49238cd90a5e315c6bb81d08a5f00ac18d8cd906ea03ac1c481470a5e185c06086b70af6073a66cc0e1075114be0158321028e096c09c80eb0a4a0c6c1b4924706ea0c4c8628b9f00c2256461c8557068a09342978f40868b0d145d4495997ee2ff4058c55f18190186336930525a214fa015c0eb0a4a0e2401586b10aee15ec495806122ca074c058850100b213066018958816303ac1c481d3016249b427587b5074e149433284f30cd243c40ae892b19fe302c7da89590982015c1968cd706823b147af8efb1f623eb46e081650206077408f92e6898313ac060904901c618c484c941c816303ac87883a707121494495942f01624b1466c8c030a0218b42008489083a130266cd42f071203ac292926d125633fc1c88b9f0cca19a42799049092a112c854918125365074956904f19b1459607585251256051c27a8c0301d614944ac4c03871233fc6014fb5849a2ea45da83458abe2f2a030c0eb005649b42bd85770d6201841a24d7785561402605c5e517d50f7e27a84f9037e4cd21a2c389285243dc0e681cf004200dc07080ed09f2119424a80c080571ed41c48cff01d6149435b86170056498460583a7068a0e0449583df1a16140420092cd092650340e9862d083a1304934492b8bca24aa685c1b90b090d16930839101d614945cf8389051e0ddc14d90b525aa00dca1b87d30cee0d146bb8d0b09f2124c0e84d0b8c5a342c69c8d3523c232e2685d16519b332f469b861b2655302e1c486b70c2e01845684c09978e302c622944b18ed2b46075838921ee083c6854061831a0ea2015c0eb07121adc30b84f5005633640e9402b81d61494332866909d213d4922818d075213cc1c881f9042644940dd830f092e460494d92ad01d6149427484f3092e42a4015844b09ea0e2467f8b9f1f6a091456883b10f0a1fd47598c09209202340304c09a83a413c5558c089f6b095c7d08fb10c823ed294dd18121520d042e98958a48b1ed407583890702073442b820f075205741b6835c9dfb3bf40dc8582a3af01649f7840a998333045d0513f978e302c6228cfd284a290a759c58b0be9315e33683891d66315a568cad117b543a67d086471f6143862af8cc6977f31ac5df8c7aa0c731ac55c8bb4a09f43842f28cb48fd71fac68c4efd8a0612342bf4e8b8d1a172a695c393075d342e66c81ce99f7309c2958ce099b31adc2488584987331ac5da8c39287a512a66ac0791b8d33061248b328cc31a0c1c98cc08a5709343398683280e4f0c18a87710a5619823f5cb9f071231ac5da8ceb05fa1a0430e8bfd049a1fac35d839106f60a3c94d85f69983187417e8ed298c70e4c41e90de98c31ea43de43a58712064c1be83a50fb12f661c986e122411f661c48cff01d6064ca1490b5005203bc22c8e8889a70e24075861724710f7e26984d101dd03ae1ef80eb0fb20f7c6314a1d862a2f6450e4c5f827213f262cc6712489315e95a8500988330141d74bd98a1a2f6427e43378d4e150c19b4bd98272155a48fc66909d6335a1efc5e307bd16662cc891e87bf2f641ef926d1857342467a8d2a982710042804c03a55250dc3f84bfb8a020fd49d58f0497b3178c5ec45a18fce42dc1958325027219742d0850097b32f642a88bd907be2fe62a78d0097b32f641ef926d0aaa33aa5ecc3df24da34625dfc55f18c12eee2f38b4a976f017c8ee47ed862a1a0c3f64ba78d1a3a2a5d2c66d24f11d6e3ad8784973f18343008bc696ef1e3c3774aa38ebe0a3c1574a45861e043408b81ce90170ec489f904e8fb349b41f9c7d91a050f7e1f980eb07be49b468183df07e603ac3ecd3f31a3d1ee61c9861d27c10f7e1f983df28a91b4606d87d90ac50fe618d943111c10f7e936858b0c021a9c33983f310164f9c1ef8a4507f2157c5d28c2b17e633041268683062a150c38387b920c50fe65fd8bad1862093418a83250eda1fbc1fc8f0487bf0fcc1ef854d8bce2ce21efc3f324da202c9f384670d4e162c522855f0b161804353867303362fec5d68ce31862093434083150c3a2a8c2a68bb70f5a1fdc2fa83250ac21d9c22883df0da12a8e3398bb70e0d29163398d0b17f22efa405d26d07e60e244058a45063633541c88aa316ee33ec405926d07120fcc522831b15462e7c1f9861d1df92dde55186010d4e19cc3bb905121d2157c6788cc09547180435386731a1633dc62c8cd909c61ddc22790bd177529161f9926d174e29145518bac948b0fcc93686730d4e18042c5880b16ee2e9c522824d05fa18746098cfb0c021a9c3399407268e113c6124ba79a1631045df4b7798ae2f62405c3f324da202c66a83911806317c5bb9033174e475c2f38adaa3af093430082fd0c3a1fac35d852d0caa4d145604ba796da2e9c17e93908f6b0e2401987b4a067179c5ab4c5f8bce2c3a601c38910160c6c5cf8b771806157c5d286010d4e) (ReplayFast.packedGroup 6 0x184c6dc439f85de0e7a7abc06722093d0e0ed923e994f043c90d49f783b22fea409c43b008601f2355c16b1fe610bc84a8813002a001480442a9994e090635582a9048227da653c7d10e0e1e1485b8ca707693d062a187069e0b04648994efd8bfe182466e4edd8136028424d4ed7813a028429f4ec58cca199c09b4d338712027404f80e523f234ca75ec5950806169a741c7250dc939f62e1866e9cf70e3410a81d29ccf1a342e74a458dbe291401c4db98b2e09442d44d7d825607426bdc039031e25726bbcaeb089e2b9a6b8d2950761344e9ce8dad274235c267fc405093933c620184eb0a0133ae04e809f0701330635981d2981302846044cad995a3fbc73d82a31f5132b6656829f054a39d2656ce6705423e7a241c1910905317e070926298af017c2d34c3980923da2605c03324a130261f28038978b2f1475e8d7b02d63a82601c00d0f4d2fee08f8152978b2efc6c981711de52efe0b281671b712e961ae922906b12e7e67a8ceb0aaa342236cc6d906491cae09091fb0e563df2568c18b039a07b409b4ac98d064a1a55cc50b25b1291e22d8494948b05140c7897a9143004c37b88a09487199466b49598d1a0c7c337492b807e01f2432c60f05691bde37b8dc1270a3e4a407c35d0fe304c4337431f863a0c7a3f5c05923051bde3f586f6863f0c7c01c47ef8026228233cc67920a51fb6034937e8fd70a1c13d8dce8fcf412401c814509f91f6605d84988f6b4bdc515855f14411e7e2aa8551166d1bde7e393851bc5195e035879e8a5f1dd441c4129825204ac337452b86ca1a7228dc6890b9d138618f8358874b0e947e382851bc5130686390de890713c429d43a585060a346e74345899a132c63f421397b60c0457a4061805614341098345195a00ac2868061068a130467e8cb90a2a290a1a2c5e30056143403083a50636120c3f584e10bca0d12270ccbd1a02145452344838056143426043a5863603ac1c48193074a42d41c0942906fa134401493e2874b0e943ec40618bc62f04015850d0ce601848628c090b16120c5e58b8716de2dec1c983150d0621a441b8769101e0c9c2708c5e89073024862926d181630e432b852f0b1614aa1efc4830d6d0e96075820f0b010186015850d01d60e2491c86bd00c2199433384fd09f625641ef406181d6143495f402b8bc603ac1c4802b0d821adc30b80eb0426149492383a500c2146c5dd46578bca32f21d2c0eb04260e942928bbb0a4a146e2f28375997a0d162af8c94842703ac0c1c6c1042a160a030c66d24c2064c030402b8bc600aa058c1930a7d00ae1ba926d255a1fb418d80b124da0dd48628bc1005619cc1c48b9f1f6a060c28183f51e0a1fbc3f3879120c6150c5d08ab918b5060e1c48375178202c43f6831b24da19cc5cf8fb50c2e00ac0758139028e060c1098181063649b4862867306564c3c3b8876907ea1abc3c284fb09c219941a28657177e0e441d7851b0a864382109c389039e4a642c0418381d60e2418d87b5033615f40e181b922c242bc1c08f431dfe3efc7338857012a077c0c18067094a03e45228f970e5221947d440b186ea49b495687ed06360dd43da802b0712084c37b80b1039a074c0c690f102ba35f456840b1842602c237bc37506d902c60758bc106ea1fb418d926d0fd602c40158139028e1bdc0df87f1159213ec1fa892b261e300c12685d517892b2627584f708fd1fc63588efc8def0e241be8381039e0e4414780a3159239f45e5421386ea1fb418d926d0fd602c4015836d06361ed4075820f02ba084c1c48cff03363c745d281b9037613f42818ed71d0619942758407008a195c49583770fe20c3c7f882250dee40025d2c31b065a0e240cd90af28520e047ab8fb3044a215c0c1824b061e3f5c393900105be4842058c0b117ed2e7e5fe8bef19e230324acc389041e06e487b47ed80562f041ba87ed181243145cf866d06262e9427e84fb12b204e41fa8c39261e155c2a18cc0973f03ac1c4802b17820dd43f68c09218a19cc936895918723ed45cf83690b022fec28181d3021e0aaa5fdcfb30272051c195825b0ee200dc35784630a5a409a5cfc389041e43dc0c081b909fa13841a2833721c11fb660480eb17f649b43f58367173e162c86286730b024cdc2688c0b18ae4a8c81385310fda4264685c4eb19f7100427d47ed9e3a409c810852d0a161c1c61687ed1a01315e1c48381039e0a3c6854b9f97f60da45cf4bfb871219b427d92610802491c68986de973f0e2407593751e3a083c10990f70372140c76b84070fa637dc0b38ad18bca28521bac02b01d61af41ba866706364af21bac02b06ea130607586bd26790f7e246858686eb03ac35e8389247200ac30b8efd15a10d1668c833719c100ae075838900560f7c1ba86170d6e15ec0e983450636195c1bd866523ae14021a2c0eb0712074c051926d0a4a2e7c604895918720d1412684c10cda0c4c5fd44c186f60a3c67d437587be03ac2928375248e315a1bac38901d600ac29287b506fa0dec0c6885702ba0dd42604c09988a31dc69c8393181113060758525071200ac1be819312b230e41bd828f07be2e7c26081d31a17028c1a28cfb9dba0c54297c5e5183d13060758525071200ac1be819312b20da41bd818d0426449414d8233061e50d487443df81d614948628b9f0712)) (q (ReplayFast.packedGroup 6 0x25be2a4900a91f3096c2ec896f11f225560738635005e09d44aa937491f3039c31a89a311f2266c30e83931bf925be0738631240d25562db85f291cf435c9ef48d381ba009407280e725a218c42e648cf870e0b5a458c6671bad21ae04f809d070637ec9ff47ad9c36167c713425b84b6176606e801d0fa5096e43587ad12de007404f802f013a0c6c84f825b11a616dc2ec88cf116209cc6dd45d992de16dc00e802f04b61eb42ec802f04e6225c449824d1b75234e00e802f013e027418d909f04b6254c06e898f11ce234c1268273116e0c244a7d38d1b7521ae3d6896f01ca00b400e802f0be616dc47c886b02c622dc12c894f029e09fc6c145f381ce18cc01782750142375404f85f31bb616cc4cd494f8b6e25522f9cdcb0be6376a3d6c7ad12de142c45485e7129d35460739392932b067c10547ad8f5a265407380e5005a058c346835127251eb62d8896f0142026c04e8d7f1aa2363c29984af03c60f7470384510f561eb488d8729082e104c9ac8505084e35946c984f91b15381e0508d8f01363544018801d08ce11c42058d8a932b26546ee868901ce4c5c9c94de1824620726eec09d013e4ff26cfc09f013a367a6dec09f013a0e1c1bf4d9f870a0dfa40ec81d23463daa4cad3011329356e6ad8dbd054a37724b7c09d1b3e027c6f080a11c0e039c3188e0d254214f42f9896ea6eb38342da8dd2a6e3039c318536b813e37840508e071c1a17cc4d392071335485e47292170931218620288611ebd4da635386030a961f42059c0b3070e185416c82db0532046ca16803895032a042a4854518c94d1e1c393450532345a523c4e9080213ec2bb8a46a68b00e40cb895ca687116429c51538c2610248a9533d8b2e09447af53378c26101405d926d1d7a11fa99ac6a70bfe44f218cc31902760c9a995c5490fa130062668bde96db2bb4600824916d92ee6a1f941317714c6e3cd87c2a61f064c9d751a7a34e42ba94dc485021e4a6a97bc56709b51e4e3cd8792a5c3123c927481381fe204a96cc6070c12330a813c04b204d28ce3da8a33147147a63468360901f0d641ae81f5101e05727dcc299213d37166e284331f71465601091e8a1bb015401c814501893f9630985a89f93044410d4e6d880a13ea14acfe11fca3f2414a8e6c862f0c5c19350ab80ca03f416e80daa07f00dc017802900420e2468b500fa5020a1c1824fe7823e07648ca4f3780ba13ea5e8c05b215605240cb837c96b73cdc5ad8bd09fbf18442d74f39824e04ac29d4f05813e3c1279bc1a717a13ae680785b71f992b06175826a8dc303cc03f464b8d4e17fc32587f30bea2b0432686e08c9720ec3c8864b0d753ade25b841e9d5b3ab4144827f1f8d3ab67d082831f25397672e8fdf0b663f9a72ec5b70b6a40fa727ce4f0346067472e4e4f9c9e069c79c4d2d9a5a38a2755ce211c3a385c70c8e291c5601a486e81d7020212a487192e09cb7008c3e94e4b9d56067c75b4d2d9d72067c7564bd19cb606747254b5b83463cda2edc5db1a5a2d6c2ea8b5e8bb717b42f185db16b12de696c8bd1048e2de296cc24b04922da2696c5e70bbe34b2968d31701dd4a060209280a58b0a3404152bf808201f278ed3a302ee05ac78e4de99bd205dc0b58f109bd337a46c34ff3a57e05dc7f94de982da37a295fcdc702da360a95ec03108154ad601e80a6a55f048c0a952ad82460612954c38d039d4a862998e068ecb14a40cc43058eca0c1294dc4b509b14a1e205803502914a06143807aa4d3142428f526387ba12a42095251807a01f2922c67d0cf6305a91fc0e101da1362914c5091415486e3608584a3f7007c8fd4b319662029456e510f80be00e4201910ea423025c04a8e48a3f700d420551e582ca388a3b1c09705ba0a7c3b145879066161a37cc7990df1478608a808c956f014412c8255150b184c2d349bb956e26ec1038a84a3af179454a518f8d7a161a2b9c1030ae5460e11c82708aa7154c0f681cca2fb04441105165a4a6104c544c011002e097253ec4750569281e8908301272127ee2aa89b593f6081c10189b493f727ec0ff8a7c937b26f46398a0703fe2a224dec9bd157a07f451c49bd840e080c4de4629896618a289fd39f0a712b565d085ed15a944ee2868d66a21f017c12d47d58d624ce22b1c563030a1c943ea45618ac2036a882c5450fa11ebe02f8c088eaf19cc940475180ea0e9214bc1eb013a046488742958be60b8c256846d052e0a84004800708a60a543ab87ae852f11b415085f305c6041405586ef0ea20a5a874c06522f9438601f8121033a03ec741c1851d0601f2863c1e70a0e2fea85ac4af26d142be25483dd0821418e09081d703093f6e2b781dd1fb5414e01f918e87730f0c1dc86b6a09f079c8f2502787b210941fd5009821e12d424280bf004611727f9c16b1dfd3fc607e807e9fdf064c336837c9f6b0e241be48af915e004c48b8555125d3ece2858fd09f6301c4037866b0cc60d727d7cdcf0b7237c24a5d2af00fd22be4a588ae92fb01cc038806f0d1a399c33583609297252c4be451b8b2601cc038851a92fb25f403880730b9925f62ef897c9f5b08fc9b84f9f8b8a09ca1cec04507393df60f08f7c93ef05944fb4f69817648d2759c6011d6517de30085f69ebf184489d404781ee011a7adc0f51eb53c9e2a38f269b73) (ReplayFast.packedGroup 6 0x266e0128e371c4a38ec4cd8e1e9c6f0b841778e369c770b741748e379c4238c408d84b9232d09a621a82850b6e09a2706d1831c3d381e138803302bd37f64d78dfb8516386c711834721ad379e08b91769bc341f47104ddd8c7a38b26ebc63f1c41055e006800f02ad1d1670a83511c49076e07180e101ba076c6a781151b82293471641db845209142e28e290b6203c40718041086a0a2c03f924d0dc61b9471581db0e8a388414f824f0f5a191c1f28e2d0902117a0edc11b1c5a076c25184a71c52171471841db822e386408d8e2d01e2038402085b1012e375c7148f8d03b60b9c1748e251c6216f42e18ddd0a1638526eec35102c61fc609787f083b7019441387a71c2a075c0ed8e171c4a0d449514dd7823638b40208447135e16c437190f91bae38742e289ac9baf08a4172827d04cd375608d8e2d1bae044c6a7811b1c5a045c70c8dd51c3a37847148ddd04e5378608b8e190226353c08d8e2d01e2142c3554ddd806e038c2104dd78942128c71588e51c51375604b82e504fa12944134d3f82d634fa6e6c50b1a7d372e3cd898f20aa09e471485b1086a10526e4ce2321fa386a38bc015002e054c38b82669b8301b408980ee9b7f387c6ddc2b7061536ae04b82e7223936a616f82e51c42466c70f4d9f87de41aa6ccc3e92555363e7118d8b868e38526bfc08504e51d3e3a7820c9abb38547778e169ab7108c9b28e269ab316dc2094d578c8238824d1c1112576353c4d18287008226ba6a8c3bb1c4534fe0b18e149a7b0f2c7114d2d8c8238c25adc01f210529363238e20935f03fc03f49ad8c7a38c24d1c42f0846353c8e68e26933f0d1c711499ba306263e1a08e229303387c4bfc3771c2d22de2da88b712eb000c0078ff892bb191c71649559c2a4b048c8494fa5d2387a49dc1d502c1242e16287ea91fb38fc4bf8d3091f323e4702842f207523e621184291c2523b65ad8ea891c73de46d6816f1dd9235e0b7817502ee3a5a467c8cf05460a7c71d48cf9c6e0a8477c48c19e2a37ba45ec8bd1dc611c471648bd88e611a471548b98d72322245bc2ed050a1bea458c1df212a1ca43a0815324260612456c4b3104d20fe2a4883e9153005420848a391460a1413f8dc091473e4c1458dce913f227c6ae82831ab1227e142828d1cd1225e7b2938a912747842ec487584fe0a146e4485b90ea216a446c88d1eba0a146d3488d851609fc6d4487590ea081c0ff8a4c90eb2c3c0fe8a5690b727244e18203135d176642d85d9129d219e08a883490b70a24145827f1b992126089808c866f180c19b47518a8e219a36ac4cb0ae918be050809f013a0e0c336853e877b18441de41b1901a1cdc0d843bd880a3b72012c0250bda17ac45143678d66200a012c0e700624264012433b85460a8476142d18c2a419a12dc6670cd617220d2c60b258500be2a493a4804b096c06e836705a20cec012831125f500960d2802505a20374184828b051a0194050809b0122007404f802f013a09541de8fa11f4e3cfc7d28e631f3609cc1a3834109520f7421a80f30b623be47d1841303be0b9c36a433b834a009434582d10d660cec34e462591c63a922f9ce571e66068c758433b91a6027c04e83bd06824ff20d2c025065a0b4407280dd0142026c016801d013a227c2f9862506820cec44b88490cea33ac1c488d310ea052410c88c10612224c0fe813d1d4e1a947558ea3034a0aa2312c68b0d3a1acc47c45f39bba0096168836500490ef606e801d005e0c2412a85d8804b009407280e701ba4b4416880a1005a02741d483bd0be61a7498a81630c6a18941428f031fa63d147e88fd90b663782312c8c1115a157c45445f3804a00c400e809d0d6625721dec6891aa10b4601280e501ce03749db92d1013600b400e809f005e02746cf838510b6199c458932107760ef431a930302920b4412a85d91172230445b8897109221d4312813d1d5d1766142828d05163e42168c09b003a027c01782d10be609621b3c25b117a0a2c146828501ba007404f802f013a17641b393fd11a60c2412a8f9106823e821b3c25b117a0a1414585d901ce039401280dd25a20d9c18887508bb323b404e93af1b3e23f41c889ad062a1a0c823437f8c26427214ac2031409096e44688cf06fe096c992868b09ce17649db80e70c5e0a543088d48852b00bc13980e701ba136c14a88b71216260449d83010996379a14ac29511ae376a47cc31b19d50a5604f88f90142397404d85b50b660a5247cc8f90b6a16cc7e148f99fee16dc7e248d78b6e3832467c88d119e0dfa469c09f013a0c6c84f48cf81ba0c449db9324911b0dfc12d93711ac10dfe469837f25d60dfc2ec809f013a22346de909f077625543339321133d223697e837f8bb20dfa443d3d11a5917ce04d809f0c26233a1bfc88d06fe096c07380e50136027c04e83a910b618cc4aa83850cce4dac4cf85f326420ef445b93030506221c6ae8d99033e36aa446c37f005e09c4072809f013a22c442d486b9ab621ac6ab829f1ab921ae15082a31b7d0dfe12d85d911f2223404f809d06fe21ac35a88e6911b096c4d386a711fa027c017809d133e09d44c7838306fe36f4476866d0cd61ad41c488d71dae16a4446860512ea09142a2929691f3096c2ec8d9f11f2266c4aa890a933700bc2c9868927f1263e69f85b71a79))) (q (q (ReplayFast.packedGroup 6 0x34406c811d006a007c013802d0b6210b4209879d0e4a1b7c7b585bd026a385a31acf871c290dbe016802701a200d400f80330dbe0dbc13985bd8b7a39f21b7c03501a2047409884f1026a38542328e171c5618d42d885c5103a38a2069d36d10ae0e0a068ce1d05da38c43188e1d05da38c425e8e2b097e38a41ee8027115a38b41728e1f05be38841758e2501b2034c068811d006a007c01686df06ee0dbc70b8f6b0e4e446c52f8e1b044e1b340208d4f1ab63562456c2ed1c62020425c8da89043079c0f18d5c8f930b9c70f471983ca1b9c033823b1b56387c371879b001a00543d382eb05c2387471088491a9e4ba42d885c5102238a237dc1e500ce08ec0b586430df61b8c373879b0e2205440068015094e38c488a8e29094620446d585b1129d1bee11d844700f9190e0f280670476000c00480050082054470d871b221620143d285b1102238a42e28e31094f129c177911c869702040ae41a185023fc20adc11322b9053607d817700f902160ad8e228103053404280811c5a0d2c71480ed087622da042c0811c5a12940a687c91c320204716823b010a38740d080950006003470b81f103e63854712816b1b4248c20d0c7c91c320204716823b0e32021470e81d51a82350c14286fb05d60b7c2b88e2503ea07cc4ae8e151c2e4ac404186e90e8222c410681a10c8641a23e4c0811c5a08ec38c80851c3a07547f481eb03de353c70b8e25012a0bac37d82811c4641fc710423b81fe040c11d47198b620d2c714862b81da107a1a5c0851c3a0d2c70a81f51c4a0bac0408e2d03da3864081814b1a9e10bc25187190b7218ac7184719850a1b1a315c0ed0c551aae21191f68697142c0408e2d0696386408184a301c21aac0468d4e8697020471684a3010a38747f481eb03de353c70b8e2501fe142c410426b8e361f2428f4081810205366a7814b81c20232040c0851c3a0a140a680fb1c3207b40f581ef1c2a385c712833104d6052c7b68719212a001c87186e9010216c4560426b829a03ec70c80ed01c245bc601414d8e9a021470e828503aa09ac71485b7086a45941758e2512ba0534875808284d7021470e82850e9a07548468e2b013222b41358e3112ba389455b8e15198a00d41a58e22956f0bac19884e50b624b2a4aec1ef03ea38640b58e14915b4234715874d01da22b487688b7a3d6389a456c099010a38740ea86e30dce1c8c7f18e2503ea07cc70a8e1725624d4a3a6c4af1c5212ac3a647ada3fa1192144c10101fa08ee70c8fe91a9d05360ea81f503e63854958814c82ab03f4940408180f6020407f8441086a38b471390731c51052e0f681eb1c2a43ec70b4085810a22dc71140858efe0212091c98f1c4902160a58e311c2a353c13580850245052e70a8289029609c40aa8f9f065a38a43bf8d4f02d6386471181eb03de4ac4712823b209d1dfe4248e2123c225720a5c0e100421f4c0a580851c290e7e22380ff094a43a211dc7130e361d4c3d2823b044a08c411c8e1b1c3e3c5c14e829f25ba388211dc2731f3e16c471484af086a209a091ce1903de38940f58e170512052c1388155065a38c487d84b305de1c64091877f01fa0e7a0a5ce1903de07ac11d8239070502166a7828901f605ac0428e3102aa08c470d804100f61b8c388814b03aa07cc6ea92b102a502166a7816b115a02140208e1b1cba052a042c16b0512021407d81d50f5a01ec00692e48f5b09ac032828903aa03ec04290a121fe385c17781f31c490a261448e1501c21eb46a787d30042267c13847ad851237ec70a4289956e0cb41448d4f0f5a09ac0b580791c6238646f081eb046220149588f9f0b6238a4827850b095e1c6c3d28414956f0384138802104621f4c6f08d4e851335fc13788491c420a2470d805104b2164c55b883312b935fe0708d7e8f5b353c070828b051a386c7118e2121ae0d1c1a08e15029641f470c415584e63e7c7148271065a16c40ea80e10f5a353c21a84af133e38542858827212e05523d6c7d326ca014481787ad139537861458e1a980738bc960817703da386232bc3ed0a0109ae71188ad04d6387432b8e15116f0d1c70348ad896212b4714874da11a38aa135c5b5050a0bb40ea826b1c2a07b470c80fb116e10d422084471c52389c20c8e2c84d70bb40ea816b1c3207ac0f78e171c4a0254198826b09ca1d3407e877d073f0e7c710465782d6386432b8e22904f142c20a465781c218fc6f04085865a038413891830462387c70d809705d2195c45680851a9d195e1968271004203843e9814b829644b471841f79a9e38941d682e101f6435c70d900f053a0a7c42b8e1e8297375c6a780fb0296385c2598e691c4a075407480e500ca195c1458e1b1c4608c486b81f7100a0cb41a4833d1c5216fc33781351b32389c87692e718061b8a32bc4b30cae0cb486b8e1b0dff209c375d183012e387a32bce2501f60754375877f073d07de07d81d501c210d428584af0cae0b841738e211c3e0adc186414b83f2052c0c081f68247048c04a81d50dfd39a607680e101d2353c06682e905de387c7128239267607d40f98e191c2a385c0b58e5d1c36010414590a11cc70cb41384e5d874e435a72bc02501dd38ee07f90e8915b07bc4568e189bab38ec2e28dd49c7700dc9b18dd58a1638a20edc2e91c620b7471081db1ba9) (ReplayFast.packedGroup 6 0x8ee3bf8d4f086a009400b823b0d8e386c86b82310d1a366471384b100861e9437689ae8c6b0094040863485db00943bf8d4f01020bb470e8413100a386c04286c71c521d241a18e2c810b1dfc6a7801701f6055c0428e18847b08f413946c78efe353c21a8041093e005c040807f0dc61e6c20a88271b1e3732176c02d1c620094040826981de0bb4012877f1a9e020424f82690b8638a431ac7491bb9170e21a86c684d31dfc6a7812302ad00b6012877f1a9e02040168e2d01de08ec223849f097e12f47148e2b230a02643d1911b0f4a438c37685c30b8e49340208e1b100a09a470e45c78efe353c142828b1c3a201470d45c3810200940168e2d0efe353c25e8e2b097e38a48c287a50dda1e8c871911b0132127c223823b04d238742e185c71bfa01f470a8e2320fe22c22e3c77f1a9e005c00280430082389c70d90d704623664196834f0c6909a63bf8d4f002e02041428fe304d2020c712832d1a7e0ea41df8e188963128c21191d4882f079c0f48744868722b41a180812681104e0408343232d0d2e0b58d8e868709dc08b8e19023638b4136ce23065a0d1c1a08e150df638920fbce1503ca25520add1691c49055e0ab8e15004a0a24710823b1c5a02043a48e29086a142c505415781f638641448e21047638b404092c11a7a4492091c0170695034621a92a480c7077496b402d823644ca00bc8111c5212bc019802d1c3a398c0168e1d0246018c70a81e7102238a428580171c2e034408e8157224e025c1bb8e1e82af00cc0ad4123805a387401981570246056e0fb85b104e5048e71288111c5204740318e1502ae079c28580d1224e048c71886b912bd055e01683431c3900b60318e1502ae0cc40168e2482af2044714815b1c6216e40318e1503ce142c068811d03ee055c893402d805a3884040832d129e388a0adc02d1c42018c70a81e7102238a428580171c2e034408e80810b8e048c893815b0662386471283bf022e063c10c4123802e385c01a8099024638aa0adc02d1c42171c0318e1503ce2044714850b01a20474884912702d647941988d4f02b63892016c01f005a022c6a7425da362490a016c28900c638540f388111c52142c06882810b6e00b2091c4bd032e1192016d2531512105a00bc8111c52018c70a806701a202540ef81231c3a00b47108413051216c428584af0e0a1e9420b801707b20974713828126ca353a016c26d1c62018c70a8095102238a40688027005a02042e384b101de370408b811b1a9e3864716816b09462ae2258c26d1c62018c70a81df012a2044714806701a2127c25e84b90e0a38ac71687a50e05104e1368e3100c638540ef8095102238a403380d11c420a2425887050f4a104c25e84b91c5638b4381c3dd0a161c9c2084413810209b4718802d004e104a258c26d1c62009c0168081093e104e9af80ee84db204471481231c3a16e40318e15023a009c016808104da03c411d80ef1c5a12d440e8e2a84db375c0318e15024638741368e23066238944168081129d09b64088e290962018c70a81df01a2025403387050f4a1c0c87181231c3a16e408e8f5709ca09b41418017044e38842098e1b00f21c046a7482d902238a425881231c3a16e40318e1503be0254068811d065a45cc0fbc8111c52018c70a811d004e00b404080f1047603bc71684b51f0e38aa091c03304e600cc091898f04e1048e0c088111c52018c70a8027005a02044d685c7156e127c25180ef1c5a4aec091811b022a38643718e211a9e1c44416816b065a07da55bc063102206044d685c71c2a077c04a8e2900ce034408e80db212a0d0c82749ad9d8a096c2e48669026d267e25b8e2c92bb04cc09a8354929f0eec1d4493b81c6426245bc2711c3922c60b58e189023204425b8e2d115b12fc4d64811806a42623e4d2411c4d0e0e14081a1000e09921a1c0331cc5018e01680270102018c07783431c324aec1c18e311bce355a1a1c3831c6212cc1a1436f86de38aa1a1c12d1c2e075c1a1436f8b6223921a1c36f1c3a01a40968e17012a034401680270102018c07780f101b61ca41a18e2b023a00d43d644ad8a5211921a1c3831c6212b401680270102018c07780f106de38740968e1701a204741a1438380c618c21a1c069012a078c06d87291ed5018e03183831c4a0dbc70e812d026208ec2e38e2d096a14fc1a18e17047638b425a8e2b0a6612dc71885cd1c3a08ec71684b71c5216e45a343438506388490e8e2280c70e0c71280631c460d0c49d4063893e038c1c18e2506de3874034812d1c2e0254068801f01b61c0c88e872921c6446c4568e310f9212ec25a8e291c5a16e4408801700c60a0c7108d5106212046071881111611f260968e17012a034424f836f1c3a01a406d8729023a1f22458c7d31a9d22b608e84bd0f933dac715479d81020a0c1428e211b82353a2e3c027005a0204078823b01de12e47164383825a0e440978033070616f69b6829a86df267c8d643558b7e171c33741239c5a4aec08d81151c3238846a7816b086a4b12068c0d1006609c406883551c620bbc091435581a20474019836f097212fc25e8e2d1c5238ac2de8275065a1c9c1aa8e150a16413c84b90ae86ab00cc06885bd04ea04b4098835506a238947d687c88e4f10bc6ad8d4e8b7b0dbc25f8e29097a38ac1ee84b91c5a)) (q (ReplayFast.packedGroup 6 0x389400b8e1f03b6372200bc0811c4a01dc70e8017024638543bf8d4f001e38640b5802d01e208e41bb8e17214200ec0208e1b056e0952040c02d023638b403b8e1d002e048c70a877f1a9e003c70c816b000a036406a80f105de190c718807b0dc61c649e740779c46048c70a877f1a9e003c70c816b005a03c403b8e1b008200141758e2505be38841dd82e51c3e005c1b2832d214225fa03bc00505d6389416f8e2107760b946df4017800a1dfc6a780171c3a0b7c17582e504fa38847128e1f1c36388c1dd8dba802f003c70c8005005a03743bf8d4f010201dc7128e371c5a09b400b400f800a00b408b8e2105c2389416e8e1f05c638c416f8e1d01b2048c70a877f1a9e001c714800f0dc6142c6e5400f805a045c71080071c5200141708e2505be38744d18dc8800f00141708e2505ba387c1718e3105be38744c79054800b1d3400780071c3a001403bc98f002d00160038e1d001e048c70a877f1a9e00140b58e231c320d048e94005824638540028343001e054403b8e21005a07dc95d4005801e001c70e81510246385401680f10efe353c03290ff000a01047ab8e1b065a435a003c02d024638543bf8d4f000e05ac70c92bb022e2932003c15b1c42003c0a88007005a048c70a81d91c32191c95d400782b6388404281231c2a00b407880e30efe353c03287a7223a43fc3f686e30e96001c0418267081e16c420f8e2882b70214007807702a3025c04a898080ef048c70a802d022e38640ec811b1c5a03c4071877f1a9e01943d390ff0dc6010c04180771c4d021601680e301ba1e7203bc42f23d638a2007c1231c2a00b4078877f1a9e38940f2800f1c42045c70c816b00ee09a470e4077824638543bf8d4f005a003c71081171c32054486b8e1b0dfe005e3bf8d4f21ae3782007c1510efe353c00782870502068470d82311c39003e01680f10efe353c03281231c2a38940f2800f223a1d2c3d386e302a2038c0428e27002e387419893db09ca0e0c17685b100ee055c20d8e28802f05443bf8d4f002e010486b8e1a802f05440918e151c4a07943bf8d4f00ca00b4078800f0f4e1b8c00b808121fe34fc70c92bb21ae0ccc70d40858efe353c0218084801f054471281231c2a00b406f8017012e0264001800f1c3e38ac0ad8e1b04661ebc71381a1010a1b8c87c825d21ae387212ec33104c906863bf8d4f050222da042c02d01e21dfc6a7801701020d2c03d92bb0109056e0a881231c2a38943bf8d4f050e056c70e83311135056e37581518246385471281e5005a03c406f877f1a9e005c19681a11c3a0b5404b8099001a387c715823904ba389c3d78e1b02b638b495d811b1c3238840b5815082b7005c04b8e1f04720264715802d01be1ebc70d800d00060cb40918e1501c6056c71083330dc61c448f5904f1c510cce3bf8d4f050e00b4078844700fd05460a890eb2501097616a800d00060cb40918e1503ca00b4078877f1a9e0974710811b022e38b470c843b02d64b9403e425d85aa003419681231c2a0794016877f1a9e191c95d8e1902d609740a842d5865a048c70a81e5005a03c43bf8d4f00ca1e9c37182ed02b60b543e48e2085db00b4078877f1a9e019471692bb023638647a18e2085ab048c70a81e50efe353c01680f101be037400b815b1c42388c19e83490512386c0208287088e43a2144c2311b31056e016877f1a9e045c0ad41a18246385471281e5005a03c43bf8d4f034209a614293da83430cb40918e151c4a079401680f101c61dfc6a7816b1c324aec08b8e2105020a2471391eb1c5210bc1348003001e483c0d0428980860d2c21d90e90dc6003c87c8264847716c420a402d90420b54716833305da38a4016823b1c3a0b7c3bf8d4f05020a241a88e27008610ec874897501320dba1a8c2ed1c520f8c1768e2921320b5471682ed1c5200b425f8d2c8697010c21d89ae85ab0bb4714807305a90d0e0ec8e1886670bb47148073010212942558e2d222238aa176c821005a08ec70e82df0efe353c140828905da16c425785c285db00b411d8e1d0efe353c2db8479105109a603287a7223a43a48f386e30e96001c041814f04c908ee0388081047638b48888e2b05da09a471442ed847638b403882d5810212dc72b4269847638b4038802d0efe353c040802501de12e471885b305c62084367423b805a07de1788a4c805b00b4710415b84da38620abc42f135d021669f8e18805b1dfc6a780170102009401685b10b8e055c70e8413100a021470d804102b638a42d984351c6201fc25e86e31c561e6c8578e230a16362c6e6415b8efe353c1a1899e82af00b401280810b6a16dc71882d51c5100b63bf8d4f005a01c470e82851166388c016915d0efe353c0388e1d050a01cc714806f02ae385400b80811c4a25f417581f703ca170c9ed84a31a7e388c7168e1907964492016c0250efe353c00b8081005a056c142828b1c3a386c711919721ae08c41a4834721fa127c19e81571b32389c220823b1c5248ec1a5907f1c3108ee7138e251c6212ec25b8497117a22e20adc02d1c620094040815b04d238720adc2ed005a38c4012877f1a9e005c0409197093e18d4714825b047638b425a899b1c56056c86b8e1b0d8e058c0ab415b8efe353c1ee80d10f421df404c8435065a105c19980fb02ae38641a8815b2285) (q (ReplayFast.packedGroup 6 0x8549fa918e84ab22bc29280df81be1fba074c6c1071a440a06fc5ed248d01c6301930680db09f4780402990d632b40b785c6802700a400d80130fde01c403680df061209542ec406f89ce14946e8401380e201b43f780df0622214400988ff00de0c04450836d01d2225c28d8de881d303a406f82210cf20862450c7ef00e201b406f831126fa176243ac38927e1207e30990668afb184c2be480b8d523d0233dc38f0176185416d4679871e184c91c46438a163c42178c0cb00f901ce0ee820a8027236c1788073248e214443a8139002601c4037806d03b61c149c3850d122e19ec989831511e20d5c9eb8391124a24bc2dc867885e301cc923801311fe07e4428880b11e2236c321904b103e1e346b383b5048a0bc4450480b80de01c41ab83910026202c48b487580de01b4689885080e701c4037807310ea3ec4a0148a180e201b4450451b8a4a22ba039c0e9075223fc0098d5900e601c4478892f12460e4c28d8eb9124935669ca80130baa24926abc2871bb1354602e91c2977313a482645cf8cd6199c33693570b9d0ce612f8338913318442028898825304a427b88b896db165c11885a88c4b2ee45b645f38be618926a7c09d223117ce2f981a7033a391a52cc55f1719178e6a785e314b1353e5258a590bce2c9a49dc3e31275350e04980991ca5322e2b88c8a8c9718743254d41870e0dea055c4a108da133c8a080aa9a7f025c04980991ce534f682485009a6f07847be87790e4a061a278c4f109de00e2544c669151134d631f8ffe9a67015c12c4d2d897a117a68cc095220133b628388b09917128408180632371300e07080ed09b930062a8944297e70e141bd4b718d4a501a555caab15ee09241258b7086770cec0024be9a12e22c25ecc09705ba44723abc11b09b9186e3ab861a977f40f42a4927a907b20f48904b938cce19ac2e54b478176185423f4b23897a4d6a590c6090eed2bce73686691ebd1be637c83b095a71464a194ac186024fea00ec01d25792ae60b68d64956f03cc79a4a89826e166238cc7191ede18fc7c747198c8e18f47b842eb8cd61c62173c2eb05ce3f02526cb9f1a3126be41890ba916f075c45b45f783ae17da20dc0430835209e2578826935b17fc97149a3812e42aa030c59d00c100ae2ce802a933f12a49e246ab89461aaa4cdc1ed2249265607992508dc300f4370416982d2431a4c7c5052169253e0ce9062806300c44a7435983860d621b7c1b906dd2606049921092ff043c97047cd8d521f324bec3891af525d630591d08e57078439549298c1a24a24aac169177d253e00e8d3291f3151c93b45378a6e4d9a473c3e30cad238e6458ca10aaa3262425c84b17f5233e84684190931042e085924e917b19c433a8bfc914f042c45348b980b6432a45bc0f5132922ce0a4805d127122c60ef92ae915b0a8495a43c180b20f94244840a845f12d411743b7876e0f0435b489b82da3fd243ac6651b49099613288f9086610ac2128e0284cb099443a843f086e382243ad035088a37fa132c265206d20fe9e0901e905b149435e857e9053051c0a285989043080c41f46d58a8e1b5240ec2d101d520461808a048fdb112c93747d9830249aa3e4c68911ce4e02121c26f04851ec629284fc8f5f42348d947a38b263d7a3bfc77f17d11e7630a92648eff17bc579426584ca41023b9c60b1d991d5e30e861f1a69186e69b861b1a711d367bd8f1f02d637e23a5c4b909b91d26052854b20b60ad22e3c5c7119e38e23a2c11704411c7638e8ad28e5b053c19c4727829e0d2a38ec72d0ed21e143938b730e3a2df418083af07262e6a38ec5e717261c7435f86890d3613e4817472d96d61c9ca0b8b728e4f1c9c34592a7172616a42d586b109f21a6a393c66b0cd22b4c2f38b931e5a1c762ef8b948e3308f41ae47059ece3c0c0b58dce8e0707cc1d446ff8602469237dc52521491be63b983348dd71a945ec46cf80920fec37c80a882fb019c032817c8d8f0e240e946438a2e245a31ac1d9041518060b992b28bef05c487045c78146233c77b82a51e0d170e1f790988187042c06145738d82497206bc61d0bed033e28f87c30f8a1e6c39f841101ae033c10544e5895e15bc28284112636147a25fc4b508b9106e21f8fdb2252053220bc1730ae6439c95944158242414a209c4ab256d0f4e02d805703a10e0e093819886df049c0f5819886b3042c1a8c055017d0d2e09e81790e3a4c221a4c3ef08390d0e6008bf286670ccc2ea85dd16410cce59185e516b10cc6028808a85db18043ab42e58cea41a216fc8751bb60a2c7cc42d5880e140215bc38f03990ab642b91e8851300d4011814884db3c6c76a81671be909a60f58fc884cf1b041c6927c84cb23e421d8e0a84bb3bbc1ad42398c2a13620fbc0710511076e78e88e283430ab40add1c1064905462ff8cec8247184c2d640d9a122289a042c61501d5020605b8407093501de30a87d8807719ac3318358805b12940f487a6802f0e341e94009894a03e42368533030a1cb439487b10dea114400480a8801f040c9054007821a0ae41864005800e0cb403b8e1d02463854002802d21ae386c0ed8e0c800f048c70a877f1a9e003c70c816b000a00b407880171c420b7417080071c3e38947148435258a0ddc37191871c2d005e03b8e1d000a048c70a802d0102) (ReplayFast.packedGroup 6 0xf0c9b08bbe8a2332942a38c828767101470b43698302229217fc2ff0bd61a3c01283690bc6164c3098db91c363f9475e82450fce25dc89d8e7c86d317ac6e58b530c8a0bfc6e583690bd6164c6dc802522a6245c3f889771cfa389450e83b31c550da62f582ff1b96184c2c98fe5213a09144bb8e7d1ace17b428842ff8c6e0bfc6ea868f0bc6164c1c483690cca19b42758cd710ae0dec381838086d3145c31b867112ee0e246ea82ff0d1e17ac2f183691d4e2d4c01291711ace19f409c839119e214048e284092546064c68b8b8f08c6215c12388511e3119f618a867d1ace3a5c979827f1b7519c62f586711cf918de17f85eb1baa1a3c2f18b53248a1a443a48a8b152e18dc17e8d2b1d491d2634886718bd639a452c82ff0bd61fc433887ff1c162fb41c981a48d2317ac6ea80250d1e178c5a982ff248a39a43f88671183a2dcc6078a73151e305434882fd266a02943c883910e9214343af824514860ac49ef840908060a3c35a8d168d231fc45b981a5181d0bfe348868f0bc60bfc10a86c11d4e0e344bb8ea30a1a060a348c0eb05fd19162f68b188a2f17ac2f68e310a2e2c6a17fc5eb0d1e178c5a989630c8a0bfc752464597ba152c53642ff8bd61a3c2f18b5312c618dc753864509d21f2c36086910a1a290c867913f1bae0bfc924853e8d231a3c2f18b530c8a19f40128d670d22509c1228819102e04e481787f520a233c420486df171621a4147839117e52e2e3f6927e92c717ac73487f10f961b04753867d0d1e178c89e850d1486258c52ccc5914b22e6a521c593205e140c27d913120de290a4b1c6710bd61fc434785e316a60fd43ff93991c311ffe2f587f10ce239a43578771144e28742748e468f9717ac34785e316a636647538e690fe219c440686af0f6e1dc43e58c5917162dac5cb8b91089e4efc74287fe8f9719f42f5868f0bc62d4c6cc8e690fe244f433886af0ee2258c12287ca92c71a3c2f18b531b321fc4338902f07ea3aa44b18cf31c313aa63f886710d5e1dc451385109d4f17ac73e47cba77e1f2a5c7cb8b0a862e3a5f0cbdd0a862f82752ca9b0a96322258cca4f0a962c62751d1711ace04e412281d3205e1fac2c24e97a5e23afa745c393165134ae1c98d2b271e21a2742c24507ea40ba73ecdd5247939a62ff860b172d398e10a80ea9cbb100c3f34e0b8bd62f522d1c5a31c15395e02b805b03a5394e2c9938107c6335a710c4031c41385e30888991fbe051470b4e378d824192278c4f10a7137566a98dcb1c6e184c3468e2720de16946058dd509d217b42f58e4796522c742af8b1a9c6f372c711c5930d1a009475e8e230b4d38a671490009c6317ac4e24e2f96c22d442aa8b3c9c5b1a9c5b24d538bd6354a715c5ed0bfe2d92714c28d1bed389e2c9868d004a40bc204840319b6376a6eac0251ba938962f68b089c47335c1378e218b2610246ed4e1f880a135270ed12f0e95386e00f84090b5f385c2d74e1996d62f748028a6c9c2f3af401285a70cd2198c6ea4e159aca169a706c9bb03fa080c51b4e0b89e619ba288cb1b0a222c7a2d7c0250b5e16a4703c4091ac937f619893650b5d37ee202925f1cd937a62a78d24843f038c076821e9bc301640e942ad86360e8c9d78953245a0ab26eec4e90cdd376e48b895899f7375c67d4dd987c63312470cf1b02d637d212ec31b11c209740694d3385a634cc16b4dd79e6e13f26eac8b90a01374630787489b9b18244054dcb8d1e178a1b0ceef06c131fe1378e668ea318243a848258d4a209254bca7b0a963122547ca730a963052545ca630a962e2a322cc7f15162a3a31bcc850a962a5a1d9c6450c6e0eca6e4c1651fcd370647185510abe32326dfc38f0176073a00bc6c1042a005a6d5cdab149d36ee4e2814f163536ae57c8ae5138a144c58d4da9a45a0d826d3d1fb1a7931663f88b6b171e13a450e47cb8fe22f8c62c8bde8e4f1f2c29a451383fe144c3934da59e7222ca63fc5450a9631fa545c543151536865398549183104de09b82d5007136666cc854b0a9232026ccca910a8e2a2a5f2cff31b323d8c0b78eea8493091c1248be49b333fcc6d34d8fa8323a2264ec54118fd236e65285411939214646d8b188aa70e3c42841299dde154a009c013025134f60098d3c9a9f004c6a744f1802613c2544c013151122e600988b89053004c4144599802616626c5c013222135fe0098d989afb004c9a34959802625626bdc0132689359600992708167004c0594d5d802643726adc013221d35660098f049a2f004c68b429780260a5a4bec01312f929160098a449813004c60447e780261f9a18fc013063d1b7e00986de99f7004c8d54cad80264b224a8c01312a12efe009933a925f004c8cc492580264b3a491c01322fd03be00980ee8073004c01c49178026412247fc181177d23c610193b091b746a459248af8f3a0182450c013017623449e38f69052e074244bc61524b5214630a80bb05b11fc635386a519750316062932d00aa1402058c3891fde02c23f7c66d01611b761018a0e8a3718fc1d743e78dba15d2184c29901760c241f383f124690c26009838912fa00e41bb8d7c84ab004c7429279053213c206fc013013600e48248cfa804f09bc745401b8fe20572009c0df04aa004c35f869b0cca22bc013801b09f613f40a4838d2472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472a630cc450c3a311a615c6751add2f164aa8c6110d92ae6239907b0961255625084691045235e3c7886c91531c443cd850b095e22a411543d3859e0f4a3adc3f3185513160af8161003e03843e9428785f60c044ea427b8a0e1414786406d80da0a1c262827b0eb614246c244c59b8614246c14287898a0a1c1408ef482e72f1446b8ab912aa05cc6c04ab991ae2ae46b4406d9dae142477c806d1b0d3bde4da8a209de348cc27e4ad195a22b5c17e8b0a95a30c0456842af85f20aba775d379011536c67bf84351b613b8e2f783329dbb4d849154ed78eb63e9275dcebb1b6e059c7784e5b883e10740718e5a9d9b1acc66081d103d645f2765c647205536ee3328dba938712bc7e849bf937e0bf44e14e8d881e029474642438532090a54fd14305b52a4654f8a909d8b19a48a989169d87239475b90d509292e463458b909d83103c7c44e8f8c5a3a3a75fc4051fbd0a8e1518fec9c0f381c5474ea983fa2aa26dec67515dd2e963468ea897231af498e49d3900a2e9219dcdbd09a90016002833b054a3b2a125cb91137e092c4e948e78512239a75cc033003e00d46ed4eb1905e04a24f0ca6b027a2782757c28914853ab69a784629d571ac435a83d49b7719a4336880e97273bbc9354a45a4c229123f3cd0b0fce101c0a38502919f4234467849a8e932e4c3a44d119a2234e25c8c24d258d1d263a48b911b753aa69e9812517493a9e30e877e893b045424e4ea5853240fa751d1cf092d3a7e0739098816f02dc8c44e99896a48aa5e4c14717913a5e08a90d29d0b00dc8e44a77a77e1dfa2a0ca770a9215025c7cb8f0a92507a2a0c54114e939f635287069c1b13f46eb928709f51d265c987489aaf10146ab48a1871e2282121c59b04852e462a08b908c6f1b0431b4137948604da393c5450e4d037e02a80de84831ab412043098756383204fc09f061139a66d290ce9cbb0bec6e84dd3853620c26c8c6c126aa0e8c6e9895281873644061921a9c9f0bec15a4d65849a2b7218ec61327bd048e2c981230806454c18e8d6498134c14274895889e33024278436186360d841be40ab81f202aa547c669151e1402175c66905d535961218e2090af0c6c1c283a312a6215c6b2431d8532376a121c31d048502be36f87e7007213e40574e4ba2a6397223ec54b08f936a66d4936c9c7f4ba48a34e3191464204756484b83ce212a6f2cd49122d0b5e878870105ad161e02990830b0d374e15d80169033296c59980a515bd1d6e2628dd304f63792157c2af0eb638fa1e9c3d31f29015e02b88189c5b18246684e2b9c562acc2a18aa49c57152c2a28ccc951319ac544447fa51a11fa5d0c60b0c122e82712c30122ad386e56385491a4d38662ff90309c2f113c3e64a9f899a132454f4e139c9e392c0024d679d3e4e6a50dca1b1acd055e02081569c1705ac74c4e0586763b026b2cd6506f9299610381fd14c90f9e10383e6985f30bc6324dfb86f607cc1c045c78b8e059c4354ddda4de28ca6e3d2a324d5087e10f922a9b8312746ded333093536ee2a48cca8dbb1b744fc4a039c1a280a688cd270aaa33f2615d1511a212fe60e1849a949b2e7c6158bf9149935f68c9875690cb02944324d2b9a56112421e84431c052cbe26684c9165d35ee7978f251b2535766ae8b1e9a5734ac21c84411c25359e50484cb141d35967778356943713342648a1a9abb15545944d3d9a7a373a6abc4fb077a245a5dfcfd702de3c0a427c84f177d354e6a985b50b6e408a6a9cfd10b663f626a1c74d0b6a1c1269ecfd1085e3f52695d03b088e381268bcd17275a371c1408fa89a2f3f2c6ab8f969803371c7df842f1f750fbe1f790930b85238e6e088e3180232aa641c03f007a0012609c0fb041921864308447087237ba41fc83f18264f546fa4c598a16408a5dfcbbf2031304e9dc84231bdd2efe6fb8429204121866fa8441202d11fe23f88609727151c2a1854b155d11fe1de84050c2233c423f80571a7a4cf405e80e3021e11943624b918a8a150c54f4b8f94ae15145a1494b850e252a53bca770a8a30c25c5d0f11b9d299e3538a66970717fc3e84b7f827a0cac143817e963307fc5c14b07806e09d2568c2fb16fd2ad646891430cf52a7699b80ea952f0234878933f253d2a3e0a381451ac92a2e4308f5f028e05141de8d6495074f1c604807694d318b48164a678c0a4caa500c15f02c204bc56847498e922a724b1c96325b628046374a59883a29461f684fa84ab4c1412a48ad81e622b2013c59b004d291e04a8d42948713ac60942a98cea0aa250ec6a725f1252e03290fe8167037405948e980ca252a295c6bd0a55158e0f1856287870f0c47442ed8d4e0bb220ac1750829003e0ee800e8013078c00449b98d62291a317c62f1af5266604d8d5c92fb36f46be48319062345a4bbd23f02c1258e54189b9040e2ad2459c0230172017423f48a58a5e21a2428ca350a9226e2169c6b10d660b4a40cc2c51331205e2cc8ddc8fff057c89c84ed09f91f2e0b0918d03da0f42381c6111bf51a46348870314a11d262a08a9e8e07150c52a46918a961514596468f95fa157c583467d8d4a38b2338c1271165199e336866726ae2e4a1f9d44107e519160c780388c6f08442c2451780b600e21e1ca6714d10bfe17f8d52815f0e3c0c7897d03a2427c0e680af0af6) (ReplayFast.packedGroup 6 0x39ac08b8fc7192e0384071810f1faa15c47b389231cd604446e781171f8e22b440386f3005b1b9c1464001821e3f5425288ad00023f4406e8e6b00fe3d9c08881171b9e3f1c01e85171fa611b401680ab05e6401a28bc1111b9e00f408b8fc7021e3f5425288ad01e2145c26790070f7a1bdc3788807053a0a8465a4517821e3f54071846708e6145a2b4d15f1e0501fe2b48dcf022601fa2b4c569021e3f5425288ad01e21eec3df84cf08ce11b42398fd31f9e0f9469647bb80ea07e445680e110d91b8627c8fce8ad301ac0878fd5094a22b40788fd90dc23f1c08b81131ece373c3dd8fd307ba11b42678c8b0f7e1ef441387a90ad11eee7ec86e11f8e044c08b806b0fae1eea436c6e719211f5e3708fc7022e3d9c0ee81131b9e043c7ea84a5115a03c407186210c462ae47e788270f7e1f5c267856508ce14a49ad4827915a038488d86e7104e265462c8f028f773d9c049810f1faa22b4070800f0dc6324a370c10f0c823f520abcdcf0dee055c7c94517845a3f3a000c0011cd60376086807f8f763f1a000c8ad00021bcc37387bb1f8e045c0898f671b9e265443681711d8d000600086e11fa60fac06e807f1b9e044c0888fc71ece0b8c16e8fd91f8234b423390a9008e21047c98ec71e7208cc28b407f81aa22b407887bb1f8e045c7b3807f1d8e05c40d391f1132901fe0878fd5094a22b407880e310da1bb43e0807e90db01d445680e110da2652370c10f1faa129445680e11a321efc3de86e70f521bc43708fc7021a045c0898e6b1ece373c236884118fa2652436c82f0e091b860878fd505c20b747e68fc10dc224ec7e746e190da14cc66b428d851a1b8268cc8ad021e3f5407884cf08da3462000c10f1faa000468cce6b021a32563238fc68f77043c033c6471fa900060878fd5094a22b407880e301260004781806703ce1e9c3dd807f899e11cc64a4001821e3f5425280f101c603740008f670222379c6e78fc700ca01fc68c8eef1e8901fe01e88ad01e21b8c146807e805b373c01e80651f8e024c0878fd5094a22b4078846d0156133c15087bb1f8234640168f4506ee3f32000c093021e3f5425288ad1bd6003c03280011b9e044c7e3908d1fa602ac64bc29d054a325a6f5c8ad021e3f5407887bb099e11b46e2d08d1fa522b60878fd501c622b421c8c95a3d63f3a55bc6411f8d22b60878fd51a7a3f44211839da6ca3f3a087c11b021e04547e38e6b1b9e32541ce828d156d0e7608a8dcf02323d9c0878e6b02363f1c45684491fae0e747638dc5083211047e74dc589f24ca26bdc047053a325e1508cb51f2522b664b88ad1fa5325e08d8fc7021e39ac08c8f67022a373c1ce8ec7211a325a456c1191ece0774078811b1f8e043c73581151b9e325437487410dc6019403182e105ba3f347e088ad0412067c66bc3771e8922b608d82f71f8d0e7637286f1034e0e747ad88ad1f260a7465ad0ad1f81325e7e88c9501c21b8c454882f1e05325608a8dcf02323d9c0708c8e9927373c7b38c91932a323e3828c5982e23162646cf45190b3bbc7814c7d8e0a31664178ec6989713e47634b6d96da09c2501c67325210abe1c4831b032621d41c08391051e0aba342c6850726187c76943098612280a60bc4e91a16375c4be4831872220c25afccb50bde2d7a5efc60b17bd2fce20286110b5e302c75f4bdf944e091c3b6875f1c9d1dce1238772971b1a94a024b77969e155459d4b1b890241b411784d5232a47ec9a68926951b03ec87a4a0b98b23c7a48dce8b15f124662ff8609190924568ec8bec80db01b468b48a587b611c42098b770151199e72d90d5083a3adc01a815f1af5171e0ff85490ae900162e380051c09008601092088c37025c90045a78b4e10d42168db68b4f3e142238db28ad70bfc30d45698c4e114a295c55f03d111d686081e888d743043ba87871ae10fbe2aa81e887331a2434e43358b261a2486b8cd684bf35cc16f41e983d232442ef8b1a83d32c6c0f485e7191d07a62c9825f171a184c6dc85a703d2246c710425f963607a43058bdf0cea1a343f882fb048e17b464a93b718960c6c5a98c7d1cba2a341c4825f034a301482e425f8a8e139c64641e984be186448c89150fe2305c19a8b8d0c162c6c17d8bdf0cea091c513876d0ece1dc43af86db20a20ad464b86830d761abc324839903d2129423a856901f241e21a3c64908d617d219acb1b0c26164c2d38db90bda325434482711ca5097e58d83471896324c5ef82ff0bce3254647932306c61a242c98c170b96325c18a825f23060cd41c8866717e50cd634188a506690d1e64985ff0602325c17f8c950d12179c64785930b96097c1a38bdf075619d43f88c170a560c543418393191a41a42b586f8868f324c64b861d06020bfc64a85e7191e481c34485930b960eac01394030636170c8c5900306820d1c50581bd01a63c4c6f5813502ce0a2c1f78ed100b63eaa6e1c42f190530066008dc5088a10ac6e14cd58a2a3352275c4eb0cca19a466b84ed0cda1a6c28186b103ef07dc9ef425384a6094401c436d86ca1a2c1b64c83990601f26f9c27b201926ee07d8082861326ec18481ff18e124be35986b10616451449782d89b3720a4280475b9be614cc6cd43f38eb60fcc67c4db19b62109c2208db29b0f02dc12c4d6f8cea091c6b74d698d82)) (q (ReplayFast.packedGroup 6 0x2e005926f01a1002e0058001018103460048a32818312d426d4051a6361482005c00b00a203047e8841909f624e4332869f05fe2932060c0511fae00240608f6701a23f3c21283d909c903462408fd301823d9c0288fd708620f7400484e48183014400580c1091a034435b40d5886614248d3899481a33f5c00480011066373c219939703d6285c93587b481833f5c0048fcf12720dbc8af8f451e06141c5f4898e80a3119c004886709f2373c7e7804300a203047e8932927521e64376899500fa39ac07e921f1f8d030625b922a80a33f3c4338dcf000201447b3400b88ce00040058f6701823f5c06888330902373c7e980d520e23f4206ac00908660f7427240d189f61994336812b1b76057c7818fd70012219c6cf8fd1109e48a2060c00110ce13e46e78fcf00a30144838932880a303ec021800900fa1b943ca93a907f63f441eb906a8017002400584f909023f5c7e984f70a720dbc7a28533145628342878a1e80171ac491584b517f2426a004c1251ece03046e78051024a3d9c00080091faa15e40058c030435002e0928f6700123f542bc800b1cd603046e7803d01e600040cd84dd09aa12dc25a84b908ce3f447e98fd901520f74379911b01a1032e20c8fd0818300248f08fd48157448c7b3402d829204ac27d400b971600247ea80ab090a3f4c2488467024a3d9c01681bb1e8a070c76381210336059c0ba8f031fae266c0f183b924323f347e384ab0a660b8407e800a815702ac00484d51fa902ae0928f67005a070c76380091faa15e47eb8175171500b60048fd5024a3d9c00090f11b9e00b410d85791fae2efc0ba80ab1d8d00b68788dcf00ca00247ea897f1f9e04947b381d503d607bc0f68f451f9a3c0c04a81671d8e487c1ac8fc708ce121407e82e11fa60f6c25586fd082500260608009024a3d9c00082e70442373c11d8001018204947b3810f05ce08640e380cb01aa1b041d58009044200b47e8829d078a0b3c1658fc70dee0c140ab42e7801243c40168fd1024a3d9c0f68f030a16130c69e81e8838f043c0608009024a3d9c00082110442373c0e3823ba1b24fa4763801f02ce057478141c7800204947b380090182043c10882211b9e03fc36083ab005a3f44251806b059e0f147c982c30596071a110c109237a1b5a087c00921e200b47e881251ece0004060821b03da3c0c28581eb1e8a02540f78fcd03aa426c10e84a300d600242618dcf1a7a03fc0b38ec724463f1c32082e11fb24474319911b047503060168fd1094601ac00484c3024a3d9c00081c303763b1c7a2810f1b9e34f40b3803f1e0607b4060822103c60b9c0b08dbb0a010b9e1d58dcf01fe025417383b924323f347e382e1074a38ea173c0590002441c2498f930556267416181c79f8e1bdc3b18fc0818300240928f6703863b1c0878dcf02ea3f5c07f81bb1e8a071c0168fd1094601ac000857b0d6e078c1738fcf00b2441c249899d0182055c7e382c30dce2f647e042e7801204947b381bb1e8a070c763810f1b9e05d47eb81e30af6159c0b38f0303da00fc01684c31a7a048404a8fd105ce0cb47e9853317890cb60928f670012071c35b810f1b9e03fc0e18ec703763d14090819b005a3f44251806b091623641e98fc10dee1b4c9018fcc85cf0f6407f84a321d2401c47484692496248c7e981e5897a045e3108fd8821f43c4004402d801243c401640ab80aa429a016c009024a3d9c0558ec721b2070c1ac8001005a07b442291b7043500b600481251ece02ac763835921b218540e18dcf005a3f3c02180011e06079c1e281eb03de3d147e68095192a447c15c88a305ce0e7a055cdcf024a3d9c0b38f0322c200d4055936304d102ae0928f671b9e059c78181ed02c2043c6dd85bb04d100b61f18cc504d1002608b80091e0600b47e780ab1b9d045e016839c8013325473580f9098604947b3800103da457c0b0815d1dde3b1c1968033025e3d140d180091fa201ac0f28d3d03d2078c1df83531f9a16f408b43bf89c20efc10c838903a109a631e8fd883cb04947b381ed02ba007c2654009824a3d9c8af8ec71cd63bbc7a281a303da057408e908d00123f4a028cfd7177e05d48af8ec6805b0004016843b011a373a016ce6b00a200b40928f671b9e01949018269228604947b383c9079e0a7491786ef1f9a12940f282e705761ada0f2cfcd01f2024c3d381e503c23232134c001061900b60288dcf1f8e39ac01684730de635ec403402d9f8e00b46e740519cd6132c028804f1f263b1c2cf8473009212948ad847301f204947b386f30f7e30e4267819b0346159c1348f448a2f458478144cb80021f4a092c125097f061c6e742f3a1e239aa0c3c001011904960fc807502e21c147638125030e0bcc0af815d174a18aa179c18700ea07e40bb8fd702e23b1c382812501f63f441798f450996145c27c926b1f9e4ca402183d902920a2402a8e6b033e229436784731fa6119c25f8fd48a2f07d47da44cb80ea07e464742f380ea07e47778704822f3f041738116851b13e47e7803d00ea4ca421d908d1faa41ac7778fd305123d140cd88a4830f01d40fc81711d8e1c1418d9138822f02548b38095030e34dc3948560821f04bc8b040dd85fe273a055cbbf02ce312a03fc4a11fa500060878fd50002132c07080e3021e3f542b88f671246) (ReplayFast.packedGroup 6 0xfc004807b1faa11142b684a500fa1b8c37486ed0f361f1c3e084cf08ce02a40cf8fcf131e07247e840a98ada3f4c00484bb01523f420cfcfd700f63f542b68dcf088a1294004800b1d8e00fc03e86ed0f82133c23390cf26b501ee7eb8dcf000212d403d84db096a002c763803f001200042338485090239ac7e7843f0256069c0d18f671a9e3d1203dc00b00f61204281407b8ace3f5c0058ec71b9e00fc004819f00f61b8c374879b0e221f1c0b48f0302a63f3c21f898f0a463f4483b8dd51b8d067e6e78001045e159c7eb800b1d8e00fc0048fcf087e01f437487c70bda148a0aac00b1d8e05540cf41c9a19e41da0e3c42b038742347e8419f9faa03e40058ec7008a00240cf8dcf03863f4c8bd92b88387067c6e78fd501f2002c7638045014600248468fd10e16370a0cfd3651faa002c763804500123f3c61c86f30e1a055e0a0800b1d8e055608f81211919054e240810e829b002c7638f450346373c079800900023f3c79084151faa3f5c25a81258af2136a087c4b502ad02ae294906c8107002c7638121095e002428285630a5241b47e78057931e478c95940498a163212020c81322ea2552005c00b0082020c781804922be1602024c0571fa212dc84c80571fa201240208a50810701247e780411fae0004041843f021d020e0418f4500823f5c00585670012141c1358cec81070124020808312720dba041c0411fae141c0248fcf0016159c00480011ece20d46e780430dd21f1c28f40438086053202bc0491f9e01047eb800b0ace002421280571e0649a445487c280af01240208fcf07b23f5c212800922be13947b3404981063f5402b8fd100823f5c4198dcf0866020c7ea88331b9e01244bf8e6b00ae3f4400489950dd21f1c0208fd70016159c00480a98a0a147a041c0571fa201047eb807f885614140f4405780ba000402b87d31b9d015e02b807388323f5202bc0571cd6002c039846d1fa6028425d84c30002191c7e380ef0c6e4512039c00900823f5c22289950dda1f04079800b0ace1294267405780823f5c024800912fe3f540398dcf01fe111402b87bf0dce4afc0418f93223e0e92039c05d0995015e024897f1faa00041a880411fae002c2b380ff088a01fa020c6e10152000400588351b9e0104735803d01e6159c00480571faa15e47b381dd01563f4c25583db08e201cc7a28125182605540a987aa82ab0eac7e9804908a214a41c181f31f9a0eb48798fc6824b03cc00481c680e7067c452405780e6000441a8dcf00ae12846e240a981523f4c055d08d00e502a60558fd5000220d46e784a1015102ae000800b00e615dc25b823924c90106000800b009220d46e7800928920d4430a80ab1f2601040928fd50af2121442e8f671fa60b2416080fb03ba12ac04c8fc71f820b744a54125800201241a8944900e6130c27c87ae8157002c000804906a2512430a88351b9e0b3442e8fd5094a02a2039c001106a373c7e880731faa128c054c0570dc101ce370800b0af23d9c0ee8001106a373c07d89c31fa201ac2b380090852010c03e86e30dd21b9c45487411e06304c8f988531f9a44741ca8a1680af012400585670012049440991751045012600585670012066c0248e6b00aa070c0df8f671e8a075c02b8fcf00e63f54081820b0e7e1b9c40984cb1b9d01ce02b8fcf009239ac0e18f67037e3d140eb81c90016066c2b380090002219c6e7804301f6082c39f86e700fa10fc9948fd7096e1364248885c80af012473581c31ece06fc7a281d7039201540cd800b00ae106403980759066373a039cfd10ace002407d820b0e7e1d0437380731f264afc0aa84331f8e3f5c76c885c80e71fac48582bd1f8e3f044e189a280af000402b808f1b9d015e0248e6b03863d9c0df8f4503ae002c2b3800903363f54081820b0e861f0439f86e700ea01cc4dd92bf1f2601fc02b83a480ff119c244807f099d01ce0f78fd48093002c0cd856700923f3c99f8dcf01523d9c0558fd500e607be22281ee80e703cc004899500e61ba2055c0a91ece4cfc6e780491f9e02ac0f7c4f91fad02ae0cd800908323f4421989950dd21d047ed40a9a67e01247e7819b001606e47a285690012077c05485791fae33b43898725255a14a4299906d1fa502a66e78fd503be00f4004844702562654233846d0dc63f4c39192ad0a522c8c1344049809203cc07a80ab1b9d0126005800100923f5c0548f03106a066c2b380091b9e3c847ea85791ece18d40e3c73f02a71b9c87640a980923f5c005819b0ace002400087f91b9e3c847ea85791ece0774105873f0dce0a344ca404980020124781815301523d140058567001210fc4ca86e90e8222dc8af8f6682a70124781819b000206e47b387f90836373a054c7f91b9d01ce3a080728093141c024819b02a61e8437a898f187202a47e88fd502cf119c25b8157800213620a9c19b0016159c00490950e8222c431a8f4503723d9a095c99501e6455200ac79b0e22104400a8152824b0004233847306a239aa060c6dd1365002e004800b1faa03047eb8443141e002c7ea80c10ada3f5a060c00b1faa000427c84f51f9e0304233810f024a002402188130dca1e549d483fb07fe3f441eb83db1fa60284472863d0b3e3f647c98e9d0b8222e2092c0010876043e41a8dce8183002c7ea80091435))) (q (q (ReplayFast.packedGroup 6 0x1b9c0218fd50206002c7638009030e24ac6e740878086015c73580511f9e016404d8fd50ae2040c0ee804900163b1c00480010e7e082c106819b033a0bdc05e8f451f8e0ae4162812d245a13c49b9853880c7010c7ea857102060774004800100c63f1c03a8fd900ce442c39f874e80cf002c763811f00a23f3c004806680eb010c02b8e6b00a23f3c02c800105de0ba47e68fc125a60ae424983b7061d019e1158dd91fa1018e021806680a3010c02b8e6b1faa15c40248fd3001201045c5404b892208e494c404380163b1c0318fcf009601247e9800900863d14090819d0a6603340a040438086018c7e781dd00923f4c0058ec7001201442b380bf1cd601d407d81011b9e3f1c0268ed910ba0b2406740758012002c76380491fa607740318fcf00a2159c05f8e6b010e3c0c8788074817f11c44a140758ace01d40058ec700c63f3c02580491fa612ac0ee80990012373c0328a8d223a066c373922d00fa14e499484ef20d5021e02180510aee159c03a800b1d8e018c7e7804b00923f4c25581dd01320024000811f1b92021c884819b1cd6142c7e8906b004602fc3ce80bc80a301d40248fd300c63f3c1ed800b1d8e012c25581dd0132000426a84dd08ce12dc7e8806b00a244748ac87970de20fec42082f32651033e0e086d680873f5c0318fcf00923f4c0058ec701de3d1404c84ab03ba01d40218dcf019e03cc21e81e881e714149518fd1096e41ac20f83ed26ed03be090819d0a661804066c1c5129d01d625f806300163f3c03a8fd10cae41aa03ac009019a01247e984ab247616c491b811680c7018c41980751b9d032e40e84d480eb10d4065406381e603d47a2809d01f207c403a80491fa612ac0ee800b1d8e00240008065007e03ec03e86e30dd21e6c3c780630e82082c07784b9096e3f647e883dd215e498c2a7862708ad03e60058ec700123c0c4198dcf007e03ec03e86e31152032a07ac0491fa6002c76385330bee01d2079c00b1d8e066c0d3897f1cd5033e0058ec700923f4c0048f03023e43c40438e6a81531e64387408788e2357a021c065087e03ec86d804280af002c76381a702a9014607a80fb171639aa024d08d009239ac0288f6700163b1c0d3815500ae3f3c0258009021e119c8f08dcf265204aa024c1c3015212147ea80571f9e108c25180511ece040c233800b1d8e002404381dd0ae2082c267819d0f7e3d1488d80490d5502a60288f6700ae3f3c0058ec7001200040878fd5020602a4076849f097612f47e880871fb207742b8820b0336067408480bf1e8a373c00f88132476066437185290446187c2b240a980a23d9c0878fd50206002400081dd0ae2021c105819b017e008c22e805700164a3a043c00900ae3f3c39f86e7102612fa028c0510002021c73580a9096a121409240a980ae3f3c050800900023f540548dcf10261b8c39180c9019e3f4425d83eb01de353c0ea87ad1e89033e00480571f9e02a46e788130dc61e6c37380ff00ca12c40678f0300f607b47a2809503c6128c0508001223a079407740cf8192002402b8fcf0152373c40986e30e2208aa064c00b1d8e047408f851681530bcc043c05700163b1c0438f45034605548f080a9211a4ca2054c00b00ae3b1c0438f45034605548f08dcf1f9e012c004812b08ce0532043c0571f9e002c763800900f63c0c08f908d1fa2270c115850b0e361e9421391f6810708ac285871b0f4a47da02bc00b1d8e002402b8e6b211a3f440a98fd502aa03e40d381a31ece3d148e68dcf1a7a320c371807b11523c0a03dc12d22c1015e02c8001091202fc15580510782207c02b8fd5096a15dc26b40578002122402c80bf00163b1c02b8dcf007e066c8468fd1001210bc07f807d0dca43940ab405780b2132a028c00b01e639ac02b80511f9e12240e4405180f6066c02b83eb097601440548f4503c6002c763812101e639ac7eb800925661c24388872302d20614781852908ba12147ea8417010d01ee0798e6b020a014202bc0f31cd601440268fd700163b1c0008fd10a0a015c05f8467090a12247ea8fcf0d561e4c81340579fae3f4428289c300163b1c0548f45024203cc73580090336015c7e7848910863f542b685630a522c8c6a985cd144901460548f4501e639ac7eb844b0002373c03d8fd5096a12140cf8fd1086601440cd92f701050146282800912fe0bfc7e78051131d021e0438f66815307bc7ea80f31cd63f5c225800b1d8e00242b680c903ae06ec7b381dd019e040c105873f22161f140b48f0303e207cc7e78489038e02a422f41f3820615b400481dd04161cfc3e280a10896000421b80a901dd075e0798e6b089607bc7ea807b020b002ca1c8108819303cc735844b03de3f5403d8fd70ada1294004819b0212119c2448fcf086e032426787bf0f8a0bfc29140c983de3f547eb80f31cd6066c225807b021212247e7843700163b1c02584670dae15b42528181001203240638103020a3d9c7e381d70572447c7818fc11f26141c114884b09be1c9a03dcdcf01fe01ea0f7c1ef0016433a067c56f00120f5c1f283eb1f9e3f442128505019d07be0798e6b090a12d47eb800920124d7483b845d03763f3c7e883d71ece109427240f38896061c07941d7a1124a2484240f39b9e03cc03d419f801612140e4407b9fae3f4c0058ec71b9e) (ReplayFast.packedGroup 6 0x5c0abd227243505562a482a5054e277a090c13d0a925112084c9c502a604840aa86bd15ca055c57c831503d214940848b09123611aa0abc153276e055c59483a7072204840f4855f163a064c8fc8e89051e07a4340844b22d62c920abc12110ea391a090c12102ab35740f44121938a2ca40908b09149e055457c922515c9055608081528243048459481530a4a0fbc58f412182a6433457c8ae5149e2714986877102aa2c7c5278ae50cea054c3f88b250bfe1abc0908545163905560a990cd1b55054e17f8b26829b03fc2ce85e282630cd483786131d7904ae1c48ceb0c8a50a2092c60b1735045e07f8af9022e17b460f411793e22be408b8125026204aa0a0c24723b504c6308925c82572be44f88117024a0d941cc85df1835049633a87f10d7e1af46078c19040e4ec43c281250fa20ecc6d041258bfe307208bc9f115f219d43f88c150c12045c35f86bd181e306410385471021045e60a860913e2308457c86750fe2045c539813d0a96155c38387d10f220c4c85b88370fe60cac122824716e6307430983871a464f7c60d4117903e03ac27386fb0a4a060c1b6410f827201ba07fccb101fe043c9368a92821f372c6578cb10336045c0878121819249aa08bc0ff1961043e1f78ca2821314940c1410583264aa2081c31521be2dc485884b303ba2412080c68b09cd03fe2958c9a80e3163403840fd8d12394c2d540fb95da17bc5f140f98fda17d207ac6071c5903ce33a860b101903be077860d049a0bf415a867501e60cac0d381ad25d903ce3b887690d5e1e140d5875481df093430686750eba1d843af90b70f120cac19287550cb206a435740d9a2920d8206ac2fb05fa2c5a068c5791db9033e14389be819b43c404693650939032649385250ce102fe2ee91d7157d02f617f8b5e815b1da43c293b11695026e04389ed0bda2702043c08713c617744f540878d12139c4f389e50aaa27ba041c6650cda13b44e9407d867e057a03dcdb300eb05946c640739cbe142c71a406b86ea327a033cc570b51019618d8da880c72aac5ae8bc3048e301a00ac24b002901660c9861d01ae3acc147844b0fde0e0202bd13924661402028d13924662802026c7ff1c89012e02a8127037e0522024cdf90502400a021cfaf1bf1010633a80d8807f0be41c98ed2802b27744f482471395003e4ac935680170c3475540098d4a3972003cfeb0b6e410a000c009007e3f5402080071f9e061c6e7800f1ece000421f916f1fad002601f8fd5002a010484c802300163b1c0c38dcf001e3d9c0048001008624ac4ca80fd1cd63f1c0258ca6808707a40248fd30956010c0038fcf07b60024371878f08a2157c50b4043807e3f540b38014807f01247e980071f9e061c6e78009007d01060038fcf030e373c00a80491fa6002425b8fd5007f10ec409804103d21b8c2a788d6800f00541f18043213210647ea8cc521aa061c6e7800f1ece01247e980090192001c77791bb1b763d1429f8533088e2832003c01508323f547ec849f0b623c0c01f8007156d00fe0f381871b9e03fc7ec806500923f4c04c800b1d8e00247e093270c360ba4373935122b224ac3ed87a90c52157c2648454800f3c0c0f381871b9e03fc7ec806500923f4c04c80070dc61b9c39184a71f9a0ddc7b58f44800f3c0c0f381871b9e03fc0058ec7007e01940078f67001224ac9018fcd05de13248c98007053a1c547354043802a01cc0c38dcf088e07a200ac0510086003c7b3801503da01247e980090002458403d801f0262086c7a2853f0af2420c2998d3d1419010e0078f67002a01247e9800b1d8e00240cd80431b9e00fc0289161019201ec0988f45009a15e47ea8d3d03c614cc07f8e8280a3003c7b3801503da002c0b08dbb09f9013629d80d08087003c7b39215002b013400a800b1d8e3c0c08f80491fa63f441ee84a900d6003c7b3809900861c4c3d486f1133e114c29485331e8a01440cd81bb1cd6011405686c9053a0894148829b1f8101460078f6703d62d6c0cc40439fa23c0c0058ec7023e010a026cf031fa201247e9800b1d8e00246e7803f009a014402b90ae80a3373c21a8fd0809b3ecc781401580163b1c781811f00923f4c7e884a9001201447ea80151f9e11c4735804d2652020a02bc7a10f4a425437682f117f501360078f67009a422a00acf0300a23f542338fd1002a39ac0078f6700ae47346e7405780923f4c004805701aa3f5a02bc00f20223d9a00acf0300a23f5423380491fa63f44254800f1ece002c763800912fe06ec7a281df00ae3f1c4198dcf007e03f400a90111fad0056219850900fa0054371405780b23b64653405188ce01247e9800f1ece11b42348e6b1f9e016408588a703363d140ef800b1d8e047c0248fd300a21c4c3928533030901460058ec7023e3f44021c0090455003e02180571cd6003c0328b8a801f010c7ea8571020601247e984ab03ba02640058ec70012018c007911d22b243d439d910b0ea6066c0ce81a9041a3d1405f804300ae39ac0288fcf0002016405e8fd51a9635341f180751e06019c7ec86410c723f1c834873d059220c203ac0010086015c73580511f9e016405e829d013604b4916803912fa0ddc11282931f81018e0288fcf00c63c0c04380bf1bb23f6417180751f8d02fe02180571cd602fc8788d3c817f)) (q (ReplayFast.packedGroup 6 0x2364784422f81760cec9e3422b8236135430a833a8433359c75d41f3a2c60b6a0f7c0390dbe3ee20f5d40904b1068e41f8d13007d060e1d28861021105ce01c88030291037e70c8efd266e260a036c9e116dd01364fa8a3f13ba1a94020402d8bbe179c51d4029a19a0134014806d005a1afc34d868904c2135431682391ae6037a016c02d071a1afc0b9818309f6169435b41838d7e23ba0b9c6bf1c221afc742802907364d2c27e402d805a0a4c35f839b09fa008440a88010b4a496a016c1730a0605cc0168e69051205cc03680290d7e4e9c20e84d504ca238a0b9d0cd043205cc13486bf03064d94036804d079a08a4316823904bd05ce0b986bf219a1a6c1cd868904ea008427e4183a74e09da0b9d3650bb20132085c625002a07fc3c0402d809e00b2036c18304320a448668029009a1afc944858307960f1c08582610ffe4e9c2be8eb700d9042e4778e0c80db09dc0368c0b22da01ba06fc27705bd01466b6827f1ad500a635f80510052037c2c3850281bf00a486686bf043201440d180df013605cc1e391cb0052086406f809b219a1afc1488051034605cc1e5804d112e042c0f581ef19aa2f32014c89700a2042c10c86bf267e2bcc86682910346037c04d804d03d62f941e581ef179a2da428a802883df053c85f826b1df107ae5bc90bf04922daa014c8970432037c04d804d219a0f2c86c8d17230600a2028c1eb00a239a20f5c0df17fd06ae09e8a6281bf037c35f8219035644342468e1083574a2406f41a3a376160a085c70304ad037e028822f0042037c6ab805b15e5037e028822f00420a44866913904c2342c02688150216037c44b8be5048e2de485f871c81bf014411788150d7e037c8da801481bf225c06f410b809a0a4410c90cd0796426c138909900d9037e01f80210522433489c82611a16013408584ed09ee037c0d1908d20d6125a0d1cc011afa068a085c21904c20a448669139009a1afc27d810b180212341e681a384e201b2085d3a721a9014635f881c809b0a440d682a700a206b414886bf219a0ad40d5838b009a44e4144905905724c4423181a302161a3c0a792950695068e57181f31035042e15a81ef009a06ac35f838b20b20ae40d68291219a042c57e8afb15fe1aa40ff87508217042c2898b430abe2d5a085caeb0a9e03ea026d0cd1de2433c0d5838b056a01440d682910d7e4334115814f009a3a8409e905915d607ac0d18e450216140a0f5c14f1dd2153c0f580fb17721ec2115d0cd0d7e0a440d68263056906ae15a81ad05221afc86681ab0456098e571813d274e2c0c0848263234108ae86682190522014415a81ab1de206b435f814f04563a8409e804d07960f1c78882ab1c8a48849f442ab814a0a9457391df1dfd01367508ef302e6069c878804c845706b40a78acd027a0aaa0d5c2b500a206b414886bf219a04e489c80210512200411582bd029e3bfc08493a703550af686680510d7e0a440d682b522720084144880104562c0408485d7274e2c0a115c139274e2bcc084841d133208ac57d8acf1d1a2c0a115c14f04562cc472242b980a2369215ac051056a39a452a42b580a20a442af8a5c85571ffc7504051852206b402882a78a2a0422028c38d035a0a4435f90cd274e014454b8109054e053c2ee8b02854f364c33384351e510a4e35f8e10835708ac0d58d6516b10a4611d86bf274e2cf4146c5dd02110a1e08485e516750a0628c84cd0b8d09ae17d8b6a84d31afc9d34263883a435427f4261a6ca4cfc281424b8b4a095a11dc5ef03d108e613090d51a5508be35f8dde8457053c20785150cce3ca489c8ee08453123426a422596ee2d72111c60b0081088617d886484331afc351420d91ce4262105c36d09cd07ce6bb877e83df19cc6de41e58a4a15fa0f1c85b0e31077e1318c2483bb07744d889d50406276a0eeca65163229820ebc079168507562f38108838f2eac69041c38ce646fa0e0c69b06da1a8a060c1ad0bde00fa016c02d0a0500fe01f8a1280cf04c49ef403f835a019c4eb81d5018227c40e089f9007e285a0e0c1ad0bce03fc06089f103aa019c4eb82fb0bfe070435f81c30136091c513876d24ba1d7c36d86110c9229f450440c183821a2c03393b7013619d406084e7141d019e0e08067276e071a0eac61d142d071e0e381ad0382177c50881310639071e0e281ac80cf06b403385df1421019e0d681c513f2019c30c86131b720c742c99339013609140e0868910aa285c26089f106363ae46bf406783821a240d6830110aa285c30e81c70b9647bc0e480ff0c2636e418e933900ce091404d83e3007213044ae89f106364dbc1c38a5f21fa400a0e4c5e70359071e0d68593038b179c07f40c1835a27e44eb856701d626cc0608a67229d070e30281ad03821fc49db809b008227c207ec59301f9070617f8a14819303240e08b35165a157c59541c18192150c5a68691169218742a185250d7a060c2c18b0d03f2318c0808afc819349ac0c980c882071a943e888370f0a1c1c3ba8393171a0ec41818102835b03740d681090bba27340dfc68909cd06b64e389c90aaa27420d5caef0bae2bc20cfc6b1153e330201fc683007d04be33182ea80fb04bc03e419d8b3631fa0cccde509f9048e4698122830f0cf471f41858c16499a0b4c54725e9059e10a83a31b22) (q (ReplayFast.packedGroup 6 0x2a693f88888123003402d887f0abe21f202ec05b00ba223c02d800d0aa221fa02ec017001a025404c809300ba25e448882030e4e138c4af405d8a92003475a805d24b21ce42a888df0cea1abc2ff896c80bb003400b8551120d0036048800d00e6005c488805d0d7a262492c82030e6e1e2c9d888be80bb00341c3805b015201744c440a9801a0e1c048807324721e742fc854b12810246006805b111d017635b905904c617e2008c67321710036039805b070e0244058805d001a222449e89850a9617e491c400d870e1a94039805b0132025c93f87fd0ff61fcc39c87b70166000c44086bd2622220c2f38872800717fc008800d0006025404c8093012e152c23e9275253a428c0da81b3099207f41fe80a9028502ce1c3807300b60254049887b126e48e442c81fd112a04f40d7405d8d4a098c05985ff04d2017443d40b3911224f492c92551e4d017604c809724b21cd439c87f300b902c60488017121a240c00b805b10f2152c03980990126025c93f82690ff624243db86bd24ea130c0f2409189d20e1c039861524724e2429c845b012202cc33b867f08f202c436f8816816714e49c48073070e185491c80b3130a15544ab40b388b601cc1c386152472026404b916b072225f4058c0b90c2a502c20380b31b8101ce02d80170132024c04b890f111602c406385490a96261c49f84e913564d0c4ad8681052223544d2916b07220e4c47d879d182e4dbc4dc857b12fa42644378eef017207f403940c784c219d447540b78bfe1f32058c05b1116005c4878095012625cc2a280b1036607f443740b180b6222c2a2809501321cbc85e815680b702c43ac87dd00b6097a058c05b016e235400b80b1121d02de02d8095012602dc0c989ab134a031c52391810c3a3952063c255016f016c4b9805b12b6157c4d540858126025c042405b802e06ec02d409f85fa1a12042c60b1321016e02d80ea80bb17ec32686ae80b749b4155820f00b60a4c04280e101da11941f2822e80b70aac936820f071e0a4c04280950126025c02d8e491b7e07448c090a911663954728809f00ba0ea48778e4d1c661ae4285895e80bb500c9b08ec880b7083c40e82ab0336031c0068093012e016c1bb93311cde1d1441586991cb238e444d8e7480b73a940c782ab24da083c1c7881d010a016c9e38a83016e01740cf405b831e0a4c40e80850126120425a82971b163a5c450822b0cf64cc402d918106f22d1c7648537269e500c0b186890d2a11e413c889f1a8606b2149d337010a02640498097093239cc5238377226a3a1c74886b9126217944cb420fa4da083c1558293071e0acc9b081d285670aac0498099148e025c73983771d0e49b41594293a4da0aac04c8093012e0a4c7398a4706ee3a1c15c82b3812602643188e910d720aca15cc2ab148e49b40c7818d01c602640498a4706de39840ae8e41146605ac41a8d62852749b4107c2ab071e0ae40e7926d041e0a4a15cd36108c10aae12a82ab05670acc4c442ab84aa02ec15a82ab0aa224d212ac0b504a90ad64b2855f1291083e10782ab056725e42a7895e855709a44d442938132025c4848985131249fc3f9883b235e23dc0c9868b06363ab2107c9410aa2064c49a41bb812a026404b8293071e48e415982c303763d2c29282aa83770e3c91c82c30d7a0b4404a80972226083ca29846108c60ad40768035037605747a48f471dce025404b929b1e9a43c42118d9710a605bc2928f4e841f0e3c91c82b5041e0d7c49342b58d7a4a6c2c242b38d7a0b4415a898103260acc69f42b58a4a0ad404c8093071e48e415d8e790d7a160c2bf820f1ab218fc74842b5856a1af4168882d23ea4e0c277853a856b1af41688193056747d44164293802e0a4a155c6bd0376160a153c38924710a4e2928389247217e435e8093012e0a4c15391cb274e49b423c82ab120624f40c2928302a10aae2a185dd12390a9e153894d24da25a42af8996854f1af42ce88af1b1e0a9c49989350abe2502153c543123a17a44554293854e233445788c91b1e0a4a153d1cb119249b4149c543119502c604980970309005e05880170493149401440178162005c2b94157849214d200bc9a5002e222c05886c10d6a23ac2fc854b127e41648e588d502ae264a00bc9a5002e0e4404c8097074626ac47d868322d50a464d288bb11d618140498097048e0a443ac82b28523026404b87dd24fe26aa0abc093012e4a4c9418928802f02c400b837f1176179c4c940178162005c10a815684d7489c2c2425f812e26ac04c927f13490926271895a816302c4124825f135602c4124825f0aa225ca12fc25f0a9e15444af425f928a237c42f86bf276e23d4289887f20ca20743284249816225244b2855f131102c6058825f0492218a12fd3b7070a1afc04c8097049203ec4c488f717261adc4a4814f04be22049868985131a1db212fc0950126025c0c98e891dce23647194249870a1afc5c986b7276e17e444a85490a8e092444b808504bd098e2a4854710f502c64d282631116261c4d580eb261e23ec34181931356025404c8093012e1874134916b127e0e4405d80b123023952134c0990126025c47c87b324fd098e47589870a9219d4130c9ab0d4a026404b90b31349097e30883c284930264049809711e62164499891309aa13340a78f2b1c86) (ReplayFast.packedGroup 6 0x49407f9337191104c609885ff197504c633a87f126561e14478810881f303e406981090726016418091370f721e143b485e701fe4f7c1228a76822f4ec408440f983aa045a069c093017332dc1f78ca48127177c084405980b21844058405981f2016405c88dd0d6201ac30b81090bbe034c5f3405981721dfc05c8bcd01262f5435a86b100b203fc9888b6b05fa1ee45f6405981722f340498915012602e45ea8bed235e20dc3fa861d0d0619cc35a85fd0f72209417e8b6b0c2a2f745f0936900b229b205cc1d501fe024c05c89010d6a1ac4988806b0262045c08485df01a63142098c6b503aa03fc04980b90d624c445be85fd0fe205340ea80ff0c22024c05c8c490a86152c626926d14f502e635a806b03aa03fc05c86110d624c4404981e5026102e605c81d501fe19d42fe87f10f221abc3e880030fe61e3441b8117021244dc1c881850355034e0698398835701ac34586b50d624c442fe88c7172e0c6c1fc8d2301a62e520c2c6750bfa1ad43f88707216e1e443af8d310ee60c4c4d0414d8082042205cc6b503aa03fc3589311173602e412381088173053435a81d501fe1ac49888b9b05fa184464486750fe237449df8a9b216e02e46e681930165053635a81d501fe1ac49888b9b05fa18446448cbb0cea17f43f881170212091c72e831b15360534157865f0166150c82f833718561cac0d2414d85f21ad42fe88fd064a0e443b68aa306f504c60758d988247053c8d7852f159103f6235803e8127024c07cc6130161024e08480930246053407c80ff183a2e5c2ef8315144e32cc3b3876b007e01ac0f48131029e1a1c19c80fc81f303e42ce8616829b024c3bf40f98c220712049c10900d600a435a86b10bce03fc98880930a4a03aa049c1090bce03fc30886b50d624c44035803f024600a42fe87f101f2061430e8117029a024c86180410355024e03580290a1a2dac04980fb14da0bec32488090b8d061607f806b0052184407c86b50d624c4408485fd17da2e6c54d82470fe204f46154153814a2f7a0a6c24900d5048e9db806a81f301ac2928d98812733cc07d406b85fe01ac5f540038cea1bac001406b80d6024c9368a98812705340a9810901262e6407c8c1f0bbe048c5af415381f2024c5cc8c1f063624b41288ec51e5a29ba049c6750126314c3f8829d05fa03bc07f81851ba22fcc64340f98126314c65e92250121024e0fb8b990c162fac0498a99070a054c2a285490a96327c6548c8709d235a465e80ff1972093430e858b0b421fdc07c415383ee2e643058beb0fe24a743af822102a6307a110c1f717322fac4a9828f0ee604220fbc5e303ee0dfc6544093812607dc654409397d6059c60f831501260e4465e8683007e32e443488390eea11d2049c09304cd054e0208152841f27743028a3c84172cbc08442098d5244120f3c28919e101d60d680750211001e00385b50b663f820d4c1e7035107de0f485551979045e08b8bcc83cb082c37d41d9a5d245320e8c23b1679034e2c9868d01a6399c8cf85ca81a7164ca01831b0d1a0d040699149026a1ad40fb933880eb08642d38447085a01d46ba4005800a2b345678a4915ae144c56d41bba25a006a06cc0d9158906d6128824281b30c6c1d1838501b1040e3088cfe8007000c0814019800600620d9c0030da106be00186ca8353000c88440db8006036a0d0c0030d990616084824717d5058e689809081ab03545c4830115c1056e203891682af47ac076815c81730c5417e91ed184602e20a1c2470441047e5c092571759037606e81ff03fa319206ec9fd040628aa063cd09052a31aa05cc15b208902de90291c7170102ce65085ef1699021630582030109029e15082a51f3902660b881ac812b000c0ec811f13ee4424389910b0de21cfc05382f5041102261c586bf26424c8c331809507aa0c1c04c80891fca3b8c058c1c502110266014852507161afc9db87cb012a4c8c04c8e2f26464edc04a838b0d7e0f541e8827711460b1c1db409984ee00042da8099050a18b46fc4099835a18b43a64095a76e4c8c7f4827701320e9404a828d1c5d02a62aa8b5081333fa404c82c72431026699193b704ee4c8433188a31fca0cca04bc0971d96400a04bc63d1a6902561bf83328127059c1b5409181ba17bc50a4085a65633a2039cbef14e202945b7405d8cda0c4c193813914860b5436f405b8d4e2e0a00bc33d229100367628f2c80070bfc00680170132025c00187590fba244493f890c8007005c006889d0006231404980970c160bec158400d8006016c461805b001a000c04a8093109a07f409e81af0e6e1e2c9d8889080b70034049809705fa06143af8789076a07f4423805d00b6026a02ec2470135016e33a82fd0126025c0c2875f0f120ed43ae90b703420cac32c81a90109003602d888f002e21e400188770132024c04b81850eb21f7405440038006016c4478017122200344bc80950132024c4af84e30e4e07f4438400380ba003415a80730d7a024400680950132025c05880030166151405b40b3801a026404b89692146152c3ce89348007003404880730d7a3ad405987fb01621edc3fe87390fe6005c05c8907000624d41c391ca817300340488eb501661fec3e780b10fba025404c85450a6a193c2ff87768167003404c809724fe02c64b6855f12ad))))) (q (q (q (ReplayFast.packedGroup 6 0x4edc00c8013005f17bc5864019802600642f78aea803300642b38085005d01ae2ee8012803302e4043806b003230c435e852500264e9c0564019805e02cc05c80b7013e1af42928019021e4c2204fc09f1a0902de059802f016e0bf43dc8d06816f06fc05c40ad8bba30d2043c0ad005e09342ce829d0756021c12b80b706160d947d040ad8bce2d0a049c5190025018605985e70f3d00be0308013005e1794035402f80d202cc0178d0d1866048c67240618172004404986bd103e024c017859d00d602cc5ba831516ea0e4c05c86bd0a4a11ac5d1402f816600bc05c8011015a167403084d2815b28c401789d900d619844f9402f80220a740568a19266e00ba056c9d90022287c05980b90aaa28ac0568679145902b65188555145602b405c84670bce0322056c6030172000c08089f280d701ac043c101017101ae03580870127024c00980ad018f17bc5a140ad80224cdc0598013068a02b430485470d4a19d469492ee815b17bc596409380262eb405986a50cea0eac00889d9023e14643a883b31739021e97f8d0280d701ac042c29d01d60042035c0b907560792034c5e5002501960b380ea80b71324009401987261da43c28d708023006417f801101221af429293a700261774517402f821206b200cc0130bd60064069802f003201ac2f58c6b03fa016c09e8065048a02b4195406580d600642f5802f18d607f402d813d117a3afc7158ccd0c12503c0db80a3014a2ed43098387098e345416c8b210aae02cc14787dd0cba26b202dc01917fa1474017806b17ae07f4a11806b17ae3894575402f94aa00642f88ab2803301ac0f280118022016c00c8b4301f601ac632802f1a0630bc560402f81f600bc9df8a27048a2eb418e85df1a0900be0358c650ed21e146179136803302cc017805b17fe0064035846e80330c5433a86830d4a15240358203072648949f580850aaa4cbc001883d0df21b6409f813b0f0e1e243c185fd0c0e15642ad8069044e09143ba90511592437c00c86230c7618e40d4871701e209f408380a300ca0e1c18882da80cb2ebc9ef8bb080b700bc008806b179e30442a08c3115fa19d4478878500b630da017c01100d629fc52a830114ea2ac43dc80b2802300440588a54802302cc0358dd5010e2ffc33a801118d62a045c0802f072231a433a806b0bfe1874412868118b900be18d806b1a820194634828f18ce17fc30e858b143900466ea808701660c6c0358011175a00bc68180931a82341c14780d70ffa037437f8b42812700440178d0317fe02cc1c88d070c0e258433a86a50c3a024c88b864b05ca209410081fb05ee1a0425581b28127187467186811da60c045c7402f9baa021c0088bad12ce34245ff867501660c6c03283911a0e17fc30e802f1a0a00360da800c805f19fc5038b8f104900465ff86751baa021c05986a500d60c6c2a482030022024c0178391072e0e549b68d4103020a3c03289711a2a17fc30e8a1d0362031c2c78591027e04ec1818559035d019618d8d4105324db4916861311a60e1c345806506b6061c9ef8f2d267204d46bf402f8d4a00bc2ff919c8127080c2a48093076a1e1402d8bb2812701ac05b401180222ebc2f38ad88023080c2a4867501661a9418d80930c0e280c00891170fba1ce41c8936d1a820604147812101ae28c2049c5490cea343402d878511e22d12043c0b300d6024c5fe80fb17ae080c3aa878b0fca004c140808681271a94035809315021d242a480ef1a06184420280132672177468240938d4a182c33a87d10fc21e1403580dd0eaa319404989fc80d701ac07f8dd501f104262f38a2c81ff4edc03540fd8aaa02ca07cc0b301f203f403583a31a2a0c6c6a0828f0c3a0bb4687837f173d03f671591b7157503e65a5806b0bbe0ab45af40d39776343a035c06b01730bfc5a580b18bde004a049c281002501ae0148525012601ac059409380262fc46148ce3154e287c98681ff027a1dbc3908ad3166d01ae2aa80130052143407d8aaf186228ac09e930d029e1dbc39081d702f5019e3b3876920a21e1428d86ba80bf2a3c2ca8597081204aa02cc5dd0bd62d7a01fc437002701ac009824900d600fc0498c5100b2017c03580130d7a024c29280670d1607a460d8315072603f2033c06b09ce004a02cc093196e02c402c806b00ce01ac02f80130d7a01643f880ff0a4a00a462a82a724ca2a6c0778b9a816301ac080801280bf01ac0498be7007f06fc009c0f9012602e4084803f038a01ac069868b00b24edc9ef85932672240402f8ebd063e25640098124807f053407f8607029a03fc04980b1026219d43f8803f03864cac46d926d152900fe3c28131007e081c08b414d816204c40848301030a06ac3c2814c8357024c09886750fe24cac3e88a95153a14420c2c0930bfe32ca058c1310cea034c02c87f1021202c49ef85932672017c5a98ebd060230240c2803f1f7a1e143e88547193906165a98918829b3ef401f413180d6034c07d89210126329434580590fe2075407f933927be164c2028409080609146408c09063e182464c8543185604e4a0181258b4613aa069c06b01a601649dd40f997da0fbc07d40d381a631541f78c4e81a703e45f68cab02622a6c09280b101f2308418a8cab01a601643f893df0b26091498f8547288e3222092c6070c12) (ReplayFast.packedGroup 6 0x1a2401280ab023b047401486bf276e13cc2e7895123f6123492e40ab9066045c055823b05ba3e0c2998f3a823b106415c80670d12139c26a821f163608a460182cd0b622ee417f8765006604740968133024e19bc0cc858910660bec17c86b70d323dd416e8dac85f30e1c1b88bc1010a0c0c16e82f9002a3d82181c6a91a7636d46d98d811b5e14b4298832f1f0d0bfe15c80670d12139c6018bb91636047a17dc06912c50be616e93ca859b0ae4033868909ce101c26a42b98bc60be4166836b05710be60338e230b4a389a166ce1f0bc50ae616682b885ef074469785551a350bd666c928509b9019e03380b109aa1014199406f826a13f2033c0610492139c03786770d1604e403382f380d602c4581406780d602c45788b1316c2019c98442f184920792033c39300cd0b3637d80250af213e441980911a2601ac05e8419059a178c2028e2112ed0b36019819d02bd0ae641982b91bee0b7420c9020857320cc15c82cd083237c214ac29518f2153c0eb42ef8ae618442f142ed826a047a009c40d00250bae216801285d310a400942e7885e004a172c43300250b8e21d801285bf111c00942dd886a004a16dc43f00250b3e2218012859b10c4009407980f2004a164c5e100250b1e1fb8012858b10e400942c3884e004a160c44100250af626680128577109400942b98892004a15ac51500250ace20780128557143c00940118a760042154c53d00210a8e29f801084fb11640084195832a00420cbc1970021064e0c98010847b15248ff400f801e08f2109c8b503a609f4109800d04a1084e1c386130146017483a825504261ee2150c55501f50a7e2af82908263164c346813084ff511c2f1427d817a177c0d442699c9613ea12fc5431c2d09364d68c0510d1061e0a18186835f01040db40c980b20aa4274806101920c6c79685e2819301640d7854b036e01640d7854b05020a3418a8279049a0aa40488dc706d64c34912813d029e1d9c1338e9b0ed60e141448021218203241c88bd10c5e3bec027827d1b1106be058826480b3004c02c8a4a814f06bc0538e71053e39da053c0a7054509360e1854b03d101660098b5300b1090e2f48012822343c4046933f02221b1a120cdb100250146446805102e205946c1827f1b090146028828b1c1508e611c8012847736d42998d948403423c0f541af9f3a39941508fa4818f15540634191832200420bdc1d3014703ec2aa829080bb08ec15585e300ba05ec3bf861324ca004c937908d0566097c051824d035e024473481fd244a15ec121800d017a15ac3168ec082f709040d7405d8566097c02e82690402028c12682fd053a1dfc33a817b1ba10ace0d7823b0563157c157d26d00210906008855f0475017602e825f04130ecc2f1405d80260804051824d052e06bc120809103fa1d543c287690efe19d491282090bc6090c008805d09d23cb402c417b848e05ea07fc20301fd02e617f80b880e70bfc039406d85fe01b20b1c2ff02c5024617f8090855b0bfc40c42ab85fe3442154c2ff1c550a9e17f8ba084270bfc109429d85fe431214bc2ff13050a5617f8cf485270bfc616429185fe2fda146c2ff184d0a0617f8bee84f30bfc663426985fe3372133c2ff18b5099617f8a5a84c70bfc552426185fe29aa12fc2ff158d095617f8bda84a30bfc5e9424d85fe31da121c2ff1889090617f89a684770bfc67e422f85fe2d52115c2ff16cd089e17f8bbc84430bfc5c3420185fe2f1a0ffc2ff179507ee17f8c3e83ef0bfc63d41e985fe33820ebc2ff1a01075617f8c4683a70bfc60641cb85fe2dea0e2c2ff150d070e17f8aca836f0bfc59941b585fe2ea20d9c2ff16dd06c617f8ade835f0bfc69c41ab85fe29c20d4c2ff15e9061e17f8b14830b0bfc582414185fe29e2082c2ff1df9028e2f180a30c260bfc051838b20ea3442051c2ff0282349c1c28bc7218a1dfc33a817b048e178c6b48cdd1cba2b1c7318065188a088c5ef854301460414008417b85fe2d8a0aac5d10bc5050617f8155275e06042b380eb158e2f1c048877f027a04845b181410e6505563bf82ff188a2d8c17f856701d6386c5e390c50445037e17f80de829b0bfc630413f85fe3a9c606413b8906004209ac4e9002104c618d866e816b02d40e9412b85f60c045c241258c3a113c82b865b0be9048e94780108237366c33740af8cf6185493283870aa60a643f380af278e217408d822e815f1004057411f8a72004208bd26b0021043e846926f07e5041e1bf8106821344d42e441078492178a07fc0ff0552277a080c0331b4d03fe356824123fe1ccc39b90b70f160cac0aa83b481fb1f6400840f98c3a1a941d78ed305ca1e143c486530fea1b6c1a340af880e02ba006c8d306360032077d0150a663d4206ecd9d0a66380206bc265002502fe05f801281a702c458540c98d0e1cb2063c2ff167d02e65fb813d155902de417815d09da1402059c1ed039502b625b820c810f233c25b847a810b50248ee406180b2004a017c68b0d3900661428df08023004c00c802f015a02cc0088ccf01f5004600880ad018e004a008c0b30d4a021c2a3806101fa004405c86bf071a02146148ce5166e088c9888ba2815b092405c4087817200a42928086813f20fc0094087810e00441d980b300d249cc6814087999603f465f40858172)) (q (ReplayFast.packedGroup 6 0x104132414195aa06bc14640398022064401c4041819201040a040bd8daa153c05e411f89ea06e4057811e8363426c10640ef81de0b8c3ad41a99a6608c4169419ba11a021c24a4199815e1d6c1738f530a664072043c08709a906560e8855f1bd1062e16e82eb1be905be10e81e282a302c40348224801b4edc08e93b702a200344a98299057e42740f58295026905469db8060823b018418e85e2817b04d486440718bc6084c0a880710cea1a94064838700ba05bc08e87d10eee0c6c00688370fba348c05e416f8bfe01720a8c21300ba17fc14e8071038607dc0648675253a04743f9831b001a02f40a8828f1a820e4488b81fd012104760388213019205bc14e818b023a02420b7c21300e2032433a86a50e0e42dc3bb87dd0fa220dc0b7838700ba058c98580908317430c0ea4185832600420b7c0c90386050400181c482db1a9463c4165a18606120b1c65d0626195418a824d03a905366bc82dd1dbd04ee78d902902de05b46fa91231eed04960198321046a08cc6fd8764821314cc70740f99f1614cc79e40dfa02e37d4174901e80bf07ec111822e806301c401885e301be09142d4866b00bd037e06f860b01f238dc04040f9855e082407c854302c503e615786a901be0e2408481d303ee19d4a0386af03aa0c6c07c4109855e042433a829e81f30bf43c6876101f104269aa86c3055e1aa406f83890d5e1d840928139185609540d290450722339c0844125a6aa0abc35487770fba42f42f1807100620e2409d8f950302017409281628277007c2048e070a0616b42bd8e5681430284151410984a20e4c12a40f99882411206fc071016206c2061c609071203e41c8837d06f606040c9828f04bd00c60188e3701d5020607580718bc60204084805d266e037c1c480710186187402e86a701024cdc1c480df021201c406181650a86084c33a880d0f9e04ec0c0905709c6075a09dc0df01024cdc02e8389021201c406181650a861a9c10986750d5e1e340fb822b276207e489b8391101642dc9b782b7282e0532061c2130c26030c2a1844f0cea1a9c4058777216e1f742fa90610cba0a3c19282452299030e13381e901861ee4006828c80e30204109805d266e037c05e856b02c61a9c03885431cfd04367038ec504d1042604081070529030e1338301036d02be08490248103064c1c4808102760044050866907e2184c0f782531aa216b2040c1930551005e0938764801718546a480af071e4cdc00582591b0e2f2474c808080170b4435f86151a9202bc05d838f06420a640f98237207e37ec8c58757075224949e3940309ee2342004c00b001215cc2fe806d275e0a740c980c904ca09846b781aa8017002414e800b0192099413081ab04460502005c385042a064c00581ce801315cc2fe838500da002442b93af002e060406180b1033603240d482ad090d030e9d78195032e0e146b48ba70bb500261c280091ad2178a004c19b001201cc00482510012066c048836b022e4a8c148814f018638f2004c06d0012066c064810d033603240488369022d002633a8185051a072c0ea82470011059e0b3810d854e19d498490b7021a029486186a503fd059e0e580a50519058e0f481338abe09e2086ce7d03d1002e1c682150d820dac00540b980b60a02036c10d0492024409c806d0266059c0b18eef0172045a0b3c6c1021a47842c2410d8492024409c806d026608440868503016e15e40c5816700b63fa4136418b849204e408685010cd209fa086c217011e0924048813900da04cc0c584fd0af202e408b8eef04da016c086816782ce0a020c5c0b90269059e09e8262821b4a2c2f1400b87aa1adc08682cb001504ce1248e7b042a0e3487881cd1dde058a036c6c1027204cc1e3806d02ce092404882150171059e09a8501023e12f4966822c82cb18740f441338d821614124809106d60ae412481390a0204d40b380b9826602e209fc13f1f0a0b746db413f85d60b7c6d94137843201ee16f82eb00f501b61248091042a04e405c806d0a1a13f409a81338abe0472096c61d00b901b612483c700da04fc096406d8492024410a811d0d82041c03640f386fe178a036c091027a1a9409c80b9019201b407987b70abe04d4280811f07ea112c966826300b611da096c2150492084c177828100e6030c02d8e950af23a4a08ec1d3027a070a08ccf1b02ca3dda084c5331ea904060538adc801f0094080840308121a242c98025001e394a080c4f709e613aa059c6892702164c2e78b6d0d620e6c33740ab80ce0ae434484e71c3e019c15c80b3276e02ac166868909ce009408e81090832067401c8259028a2ad4080410980ce0ae434484e701d602aa059c41901560b3408c8067004a0424335859b0b3220a4080848f016605840c78136816716640c580b31511042615c80670d120422053c86b05ba029a08ec40109a9046603382b90d1219a420c81088157106415c80670d12139c0558119091a087499183c71109046608c8c5f043502ae05582b9059a019c3448133023a4edc20585cf07d10476055811d12fe0ae4033868909ce04cc0148897025a13cc27c8085021617ca099c2b900ce1a2427382fa825b13cc24682b900ce1a242739323276e225c1e6808526ae224c52b8a530aaa297208ec2b9059a019c3448025023902ae15c82cd00ce) (q (ReplayFast.packedGroup 6 0x2a12023c06b001e3492009c005157a004c6394029a1aa2962009c005005226f403d8089027a004c0268b56802701ec15e8012807b1cdc090854f01f9004e2a4813d0aea0f9c410896b0fc21f8c3ef82e103c21cc43b4871f047a4c3418c832b064e0c5c5bf817d02fe05e407b803d07420a9432e865f0ef61de43be910b0e8e068439286f101b64d2412782c700260f840c4844d008d022651c8549057a15d43f4878d276206b203dc07b14520aac51c407b856a024c67b4029805202c457b4075a6ca4cfc091402980ea00a40df800280eb001407d82a101a62ba41a1830119be2082032c2f10005014609c88fe809b01e49e693b08067384c1618886805b19fc34081d0805301ac0588af0800f157c2a88aa8800b000c01680070156000c002802900ca1a5c1b18007009a057c0b0803301da09c48f59392809b000c00280070052019434b836309e6028c124804d213606c49ab9392809b000c0028007005201949b2836309f2028c124804d001e01d4034810e801f003c001404d800613e40268243001e043a026c00326ca02cc09f82570216014404d824310a2083c026405180f2086403d8d6a800b000c002802d87161afc98880a0800b00148bc80030052001c27980650d2e0014072936521aa0d8c13b8089014603842ae85d9012201ac08040058006001c12493bb0452000c014800700ca4eec125836304ee0e140b090d526ca1a5c27c84f3014609240028ded077601d4028802d080610241028dd2800b000c00380652776092c1b18277000601941b1802902c2001c86a93650d2e13e427980a3049217640d680752136248c0028091847e0a6a044cc0b211e356a032c0070156001c9b28003000e4c8c0c590d50121015e6c582ec800f000c1248007267e0cc428086690b560542003c00300524edc05180070cca198c344869701121404010880104ea16ac4518332800f0e1400193b70146015c05c8007018e423410682ed01da03cc06280170a01001e00180b9276e4c8402b824901460f2c84d81b10192001c8c1800d26ad001e31885cd000e01c403281d1029e3c3c31f8f308173000c0518249276e2214083820d0d7e0424308879d0eae095c31880dd0b9a02e2084c00304921352083c003276e092425b84b901ba173426a80030d7e18443ce919304ae02e2082d08d0207031417640f3800600a412480a3213603b409a84f51772031484680c901d3086402040dd800609dc9ab866923dd031e06480c701b30b041618e0881930b7c16282eb1bfd031e7018f231f0205ac0d6828505163f7486b8fb6818b031406382c10212368a063d0390a663d62062c2df058a037205cc5d90665029603581948147000c1c6888500060924051861301d5028e00180a18492054204ec18b012337c402ec18b00b90206001800f267101ce00186890732394c3ea4071946e29042aa81d0808301046368a388083157c020406583a230f42aa8c4280c301e46f8405d85be407a00cc00100320e94906818a80b306e410e40418aa22882018c0030d361a2411c400989ce000e0328009000600c402c82668063000c00482210062071406982b103ed00c600481f70d4a183c12a854b253a1d7c0c340038082016c03880c900ba178c1538081006204d402080b900060184146404181021a9402e80710192010456a82810cea25d435c81a480830274040805d0bc60a9c018813500e2032402080a5012201ca04ec0810d4a01c40648261035619d409689748083020402e85e3054e00c409a8071019201040d980918006072c030c13100c1010617e80810d4a01741538031026a01c406280c9001201046a393b31a89020602e82a700e203240e981ff038619d414e804080e300c4157405f813a028202ec5e3076600c42f181351cda149c01885e30c22101409a81e700ba040c24d84d1128e065c2d7405d8bc600c409a928b0096045a018c297006219d4040403180e2016402f86a903ae07a42a181a50722017401881c300830104048405d89c61ad402e8337030226ba038c05900be01c4354812d12ea157c02d827881030204148405f80be06d2038c543026501b684682ec80cb0024038404183fa4bb2006c66d1bf62ee41c04009801a03cc0044025822e065c0a44009801a002400680f3004a010402fc55f03fd0106020806501450106030805f00820bbc006404181920104354800d00da0a9c1408263051a05940b38bde81470034360821506d609ac0744041804a0104040c55f03a50106006806d0c1e150c02086a91ade0592020c05f00c10096012800d00c2010402fc68d01b101060da860b05220a4c18a82910d521b0403685570192150c0aa8278804b041c006c16d010200347578041001a009414a827c804b18546a484ad023a045c0cb82530bc50036082829d00ba01041098385001a19d404080c90eee1f743e888370d5e1dc40b18025052a045c0cb811d048a0ca42f1813919e2094a020c05f054e010202fc05f0cc609fa02fc2970bc60104040838500c21e8c092880108fd0106040800d008219d40bd4041819205040c8804103a608ac0ea8153038501060c880a301921a94357876100be01040a180c68283050435281e8832306d4113855503fd0036030868d001a03620a0c141050105b614a82ec824b049409a908e80bf05b402f404184c2) (ReplayFast.packedGroup 6 0x28c3328500804702a400f8023007e02a4063804301c609dc20f807309f2027c1208141074a04e2039c023008609dc071841f0152031c68980728087008c05480c70086344c13b8043015e290c20e8073800a06b2021c03f018e0a2427c80fb083a027c120814109ba12e40218138804700fc05480c7019e01cc00f808b01fa344c14484f9102a008c460815d0dee04e412080a11b5903f601f807301ba02bc07e82570402185433484f3033604243a5809e81fb228c0d6408b803e031c07180231a2606b40578a4321320012011c01f007e031c14484f9102a426404f824102821bdc09c401f818e43c499f808d26ca022c8f0807501c2038c00f8023001e1d944768175095a125a067ceeb019e03ee0108270819f02a40638d13015e2d4c8c180dd01461ac435980fb028206a400ac257002a033c7d040fb81ba028c35880a9018e344c05780fb0336068a07dc0dd007e13cc9ab40af89aa286c007407f80fe004a054c047007d028683582e3001d000613b8000805f00bc56e82fd015d01fe30f81c68087010c0b8403f814200fc03f80fa814303f407f816880ff05740544049857a003a01fc0ff007d010e0008049008616e47fe403f814200fc26a82cf001d00fe0bc90f101424d9408a807f007d04568468ea280ff43c403f82bb001e3fec08a850509ba05b425a9234807f05e49b280a1202600fc8f0800e82f303f40b4c23901423adc03381788227082c26a800e814303f405040a982261c048788168814302840ae8141083e003c1759020814302840e880a91c5202840e8817b25d202a4800802f06620b4c07d417ba00202a41418000815302a400540a18142037c0bd862d205a16cc2da902100022c1c210417b82ba400431f8a6882f305e46f882db202505e615d82e51bdd05de076876482eb0af454840d98a9e157c009401981b2380c16e9034800b001400c4173800a43420b7c00505e904ae002816e805f00140954003805e000a0b8c005061105b60028ad081a3001406840cf800a033a0b5c00503b905a6002892e82cf2c6c0014165800a3b720b1c00522950576002918a82ab00148a241539722000a0a7c0051d9905360028ef6828f00145224143800a3ac20a0c005241904a60028128827b00144b1413b8f92000a09cc00510b504ce0028366825b00144fd4125800a26f2091c00522f9048600289b4823f00149b0411d800a25ea08cc0051005043e1cd8002821b001487b410ba806000a084d2df0005041e8f78002820300148a140ffa14a000a07ed087000503ee351800281ef1a6c00140f38d7a000a078c6970005039634a800281bf1a2c00140dd8d12000a06dc00518e103560028b1081a7001463740c7800a087205ec00513fd02e6002830a8167001458740af800a2c4a051c69d00050286350800281371a640014095800a0d92044c00505f501c667c855119dd018e2a88b3880bb018c02e8ecf00e23b6c16088491af101c6031805d1d9e00148c591ea80c73b7c0a682c326ca3b6a02ec05d1db60b040de8d7880bb376431f8ee480b300140694045800a0162014c00503b1003e001800f210e003c0228029203d0116007902905ca0aec6fa9365202d003e00180630a4a0284001800f0112407c29280631daa01740c5809b21e2014c04791cd21023a040788f771ffe01140d38117095e01c477782b3012a3c6a007c003000a1494031868901461a7404d800f00da407c0c590f1239a3b3417d8f768147000c29280630143048c04dc05d0081018e031808980064234292805d1bb9018e27c933f013d0176031805d04da04ec044908d09f2037a044c00300ba018c136813b0a4a00140448f7700ba018c136813b023e087202ec005000602247bb81ed00c637d48af815d1daa00d40ba90290a4a4d8484c805c8113018c6fa817702e223848148ed509f2027c8468eef015e045a031cfe9267e022c0468ed5003e03840ae8118807300e4012405781da038c02b405f91ca0bb2012c13500be375c012806e80bf000c0028525043a26f403a805f00da090202fc003000a01d429289bd043a01b4055813e807b000c00285250026002c1218c07147e2f0c63a8cf9007a2b0a01cc0030072018c09a87b101d500e60318123026a017c0448cf1081236e401c40898006001403780890d260e3c09a81230402067c1e080a08113000c09a87b10135018e03180118006051c09a8089011613e4032838f028a017c00580a30d621a4c34c8e15000a1ac409a820100f60044451817325d24ddc8c140a380ca026e40f81508113000c00281c1026a017c0a28089071e051c04d8cad0143064c151409b80060014358800b006e01ec344868b06da09dc3ff8e3104660b5c1d2918b228618cc21081db1aa6290203dc6b1026a080403d40899b72043203dc23f00230b64025801080c7001400181e501d50146058800b80ca002c02880eb14b90146002800b15c22d0457b8b1700ca2d5c0d6803d8a9204f407f803d0cb21dbc193400b800a2d942ff867d16822c5c57b867500ca2d5c0058b3500a22974031854f022d018e2a7819280a305a43f282030a9e02f40288116801700140018b4115ee19d40328b57162e002c15582bd12de2972026c00504ae018c06a830b1f51011e2928002806302ac0184013802640cc68f40138026011c075898b151e)))) (q (q (ReplayFast.packedGroup 6 0x4c00f8029048245b4025802f89aa1e741ef816b06e61d5c05340298902135200fc0070a0200a40b3401385da2394157800f000604fc11c84f9001a05c4159801300ba38241648098802708e417688e5001e04fc1578125022e3bbc00184f9003604b44db81710c3e00341598013034e286c2448e8e80330bb447282af001e015c09f801580d605c2007c007001e061400a80470032029200ac00709f6007c27e400780161994336810f001203dc27a80070032031c1a4811d019606340918002800f002c33280f709ea002400a8007015a00a40138004800f005400381350cca002c276810f0cda000c84685c302ee040a00ac007026a1994004800b01ee13d41c4881d019604a4074805b0029001e0a5800b0cca03dc87884f50d8e2ee4334810f066216ac09a80090cda00ac1068033006a247c002802f26da001c01e40358016199407b90f109ea1b1c0158bb9021e08340198669066216ac05f402b81c60232014c89909a9009e06f800923c202ac011c0890481006e09b80130431002e002800b00521c0c00d80b1050d006e028801b004500962ec812a804703cc00586b11a9200a468580cd0a0613f40ad8669004600ac66d401b8abe04d4079800b0d6235240148d0b1bae0c7c27d80cd0e0600ac08b82ed024e059c4a882388023022409f400b804e002c01286b301e600ac01485550abe4c6409a806f022e0bb427d8dd71dde049c1f28cfb063e254403d805f017205cc00d400b80160042013c0110016009c0e4400b8bce002a013c01101e6153402c86a5002219cc10385e71656024c3a84011804a03cc00880591446330c67c8bf519de4b6459d85470d4a19d41038810804b03cc35880291bfa3af426a8027198a08e40ce80d726e23882008c0f3002228fc2aa8a3480230ad40798029006a347c026854f00de0044012403581e600d407982a10d4a03cc33a8555169e03d46688301063600ec5028039027900ee6688aa10073030c68e402781e61ac40148dfd1d7a135411c80271ac24ce474f8e20802b005461d400180fa000201bd12b000100be1a08000805b03c4000402b81ca0002014c09b0001008e0558238803f02ac00c91230471006e6f9827b0c85006600c806501d6031a00cc00100ca031c1c7811f01ba025408c8019008a4dbc31883411052172a00cc00100ca031c04a831b023a064c058800b01b2018a00ac5511991004e17582df1ae9003e03280c6800b0254000400381920062000c00102a6054400285930006007c00d4003802a004c0028023001e030400080030d62031c01f8d1309f202240cd8240801f135400780b10415008e00080030d62020200fc0ed002a004c601820d0139005600f80010026001401480150046300c00186b30285008e00080df001e008c076815903e2045c015803b0ba642340ab80ee8057000406f834f0b860272011c023003616fc04e401b8002037c00d40238002037c0154015800a004c00f8029002a00fc0688022802b00fc00a874d1a2613e446082c1058a18fc00781411bc5005600080df06b6000c12d86b1211a021c057849900ee1b140b1801480533874000801f01be00a401d81bb06ad00a60028013005100ae01d801a8053171404e40238202025a00fc0050002007c26a80cb0d6204cc011826f005219a40158087020d00ae70e801e805300049bb81468047001400f80cb0d6600a4000401f8002004c0028003013a1acc00f802300534f5c0fa814280470d341aa401f8002000c09986b30026027400280df007e19a4336801f07da09bc2e184f51bb6047c05a80ea803f36ec00040138222007a006c059029a048475440058002001400680030d66004c54b801e8027027420f841d02ba00dc1398182801b4354002936501390016033803f0002300c00280df0a1a02dc09780030d621acc18d810b06ba020c974802900560032002c03f005e001400982bd001e3adc06884d5180648dc70f80b71416008c01681250c3e05c2016c3bd0002037c5478a8b266e20148378083101e498418f40239eea142c776401380260014017862d00fe008c05e80b301b601e41598df9037a408a011c02d004605cc180861302262d4476182b32045008e00080df1da60e4412e4005805e01640e88005144233dc30f862d167201e41808df91092400a002c059007228a41038005057a18447618405001e4784011403983a2016401c8207007e0af430f800f01a248dc7bd403983a202bc15e861f0c223b0c202800f246e408c80d82e90aa201d46fc402f85ee00bc16481ac805f00bc67c80d9007100d62aa80d2805f0bdc01782c9167500be15980d90aaa0bb403a8b4f11ca0182000c00102c200fc0178047180500be000815f006a0584076909924664a8c017894703320a8a017c4c50001008e04f8165048100160118012800302a400080b102262d4c0548005016201a45a7402389aa0122002c0b101520af40078005035a47840b282071b5a00fc8f081ad0152059468982c11ee5001605880010152044c5a9806901a90006054800509aa003c0398000800b02a4011800500d62d42011c0a9000a0af4007816f04ee0504011806b06660bcc99b802f1e150016011804304ee022c05d93370c2a228c0028e85242d022e05c83a480e7016c08982bd03be334a021c0a921e2008c99f814f26ca) (ReplayFast.packedGroup 4 0x2c00080dd01ee0054924804f09f2006400180ed002e015a00cc015001a0a24846909905da03b400b4015a67e002c00080dd01ee003400a820d09f2006435a93390012003c01140158002002c06e80f709f2006435a8387001a0024071883528920cec00a40198016000406e8009000e006419192d520b2135400d80e3106a005200dc00b000e000406e801906464b5482c800d01ee002426a84f9041a4cfc00140198016000406e80f7001a008427c8009001e45b40a4804f00aa00641068003048213543ab879d02d60a6c0534019801a002c00080dd01ee052402784f922da40bc144800f01da005483584b904b6009c08640158016000406e80f709f20414001400d801e0e2400a81cd028a003200ac18f001b0034009c31b00090036005800101ba03dc1c480090232003c003811b09f237844a8400180ca00048f0800d002a004c20f8001001e00647c282c326ca3e0200cc00f058a0bac9b28f7e802700ac000400d822200060058013003200b400083491d6e423486a841f06460314076876501d6207c0ca80d90baa01c2000c0190026003c0148003027e13e402080d90036003401b80011dde3ed2014c00b01960064007801f09f20054120401f800e02ac2804019800e002c01884fa80270bb44728117032e0abc007800b0032)) (q (ReplayFast.packedGroup 3 0x464c36f808f06aa0092009c015000203740038501002647ac1f180e70036394c20486df06a9006e00080dd000e0054280801323d6038c047800d249e01b484680170012003c8fd87650036022407c401b802a003400080dd0012003c0ba82df1aa9006600380150a02000406e80850262169409d40138026000400381310009004e00380150a02005c006800101ba002400791fb003a004400080dd000e014c0098950802f007c00ac00d0016000406e80f70012003c00384f9002a4924025804f2812006400182410036008400b802f05d90086006800b0002037407b80152492013c27c801900060024601401b801a) (q (ReplayFast.packedGroup 2 0x374004800f180604fc001838726220222001c013001e000406e80090022300c09f800301c20034003855d003205ac04880a68027052c008c007002a14049b2801b0026000406e8b53002e0034004800f0021006e00380150026140400080dd16a6002c3ce8bb705aa00347578017001247ac66280e701c6) (ReplayFast.packedGroup 0 0x4400080ed0006426400393770009000e008815500260044006800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31525 : (runProg 6 (evenMask 217) (s31525,get4 s31525 0) p31525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h56 h64 h76 h84 h87 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R Z7693 u28 28),(R u1 Z3 1)⟩,⟨Z772,(R Z4832 u76 76),Z772,Z772⟩,⟨(R u106 Z1743 106),(R Z5397 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 Z2777 62),Z6857,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z165,Z4095,Z165,Z165⟩,⟨Z976,Z4984,Z976,Z976⟩,⟨Z1951,(R Z5656 u100 100),Z1951,Z1951⟩,⟨(R u57 Z3030 57),(R Z6996 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4424 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1200 56),(R Z5096 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5816 u107 107) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3386,Z7216,Z3386,Z3386⟩⟩,⟨⟨Z599,Z4656,Z599,Z599⟩,⟨(R (R u93 Z1498 93) u125 125),Z5239,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6749,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3613,Z7463,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7750 u28 28),(R u65 Z22 65)⟩,⟨(R Z809 u76 76),(R (R Z4869 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1817 u107 107),(R (R Z5453 u100 100) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2832 56),Z6890,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4142 u84 84) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5006,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z5686 u100 100) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7049,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4488 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5132 u84 84) u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2266 u42 42),(R Z5843 u117 117),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3437,Z7265,Z3437,Z3437⟩⟩,⟨⟨Z656,(R Z4707 u127 127),Z656,Z656⟩,⟨(R Z1579 u29 29),Z5266,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2585,Z6773,Z2585,Z2585⟩,⟨Z3647,(R Z7512 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u107 107),Z7823,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R Z4897 u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1834 52),(R Z5493 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 Z2888 56),Z6911,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z296,(R (R Z4188 u84 84) u127 127),Z296,Z296⟩,⟨Z1110,(R Z5043 u117 117),Z1110,Z1110⟩,⟨(R Z2024 u111 111),(R Z5718 u107 107),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u126 Z3306 126),Z7083,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4551 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1372,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1372,Z1372⟩,⟨(R u62 Z2351 62),Z6029,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3472,(R Z7310 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z686,(R (R (R Z4752 u76 76) u84 84) u90 90),Z686,Z686⟩,⟨Z1641,(R Z5299 u117 117),Z1641,Z1641⟩,⟨Z2656,(R Z6796 u28 28),Z2656,Z2656⟩,⟨Z3696,(R Z7568 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R Z4022 u76 76),Z87,Z87⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨(R Z1921 u117 117),(R Z5623 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2948 57),Z6940,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4291 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5752 u127 127),Z2083,Z2083⟩,⟨Z3341,Z7154,Z3341,Z3341⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4621,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1393,(R (R Z5186 u84 84) u127 127),Z1393,Z1393⟩,⟨(R u47 Z2418 47),Z6724,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3534,Z7404,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R Z4782 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1680,(R (R Z5355 u90 90) u100 100),Z1680,Z1680⟩,⟨(R u52 Z2676 52),Z6822,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3759,Z7613,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3831,Z7708,(R u1 Z7 1)⟩,⟨Z779,(R (R Z4838 u76 76) u100 100),Z779,Z779⟩,⟨(R u106 Z1758 106),(R Z5410 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6864,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4107 u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u52 Z983 52),(R Z4990 u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1957,(R (R Z5662 u100 100) u127 127),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7009,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5115 u84 84) u100 100),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨Z3412,Z7233,Z3412,Z3412⟩⟩,⟨⟨(R Z625 u29 29),(R Z4671 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5246 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2507,(R Z6754 u28 28),Z2507,Z2507⟩,⟨Z3617,Z7473,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7759 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5473 u107 107),Z1822,Z1822⟩,⟨Z2851,Z6894,Z2851,Z2851⟩⟩,⟨⟨Z269,(R (R Z4156 u84 84) u107 107),Z269,Z269⟩,⟨Z1092,(R Z5022 u107 107),Z1092,Z1092⟩,⟨(R u7 Z1990 7),(R Z5691 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4499 u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,(R (R Z5849 u117 117) u127 127),Z2295,Z2295⟩,⟨Z3446,Z7274,Z3446,Z3446⟩⟩,⟨⟨Z665,(R (R Z4719 u117 117) u127 127),Z665,Z665⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5283 u107 107),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6780,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3663,Z7518,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3980 u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z877,(R Z4904 u84 84),Z877,Z877⟩,⟨(R u52 Z1838 52),(R Z5587 u100 100),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6920,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z4211,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1116,(R (R Z5053 u117 117) u127 127),Z1116,Z1116⟩,⟨(R u56 Z2042 56),(R (R Z5724 u107 107) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4595 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5168 u84 84) u117 117),Z1376,Z1376⟩,⟨(R u62 Z2364 62),Z6083,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,Z7336,Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R Z4761 u76 76) u84 84),Z695,Z695⟩,⟨Z1646,(R (R Z5309 u117 117) u127 127),Z1646,Z1646⟩,⟨(R Z2660 u116 116),Z6805,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3732,Z7581,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4031 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,(R Z4933 u117 117),Z941,Z941⟩,⟨Z1925,(R Z5628 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z6960,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4299 u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5792 u107 107) u117 117),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3355,Z7184,Z3355,Z3355⟩⟩,⟨⟨Z550,Z4627,Z550,Z550⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5193 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u47 Z2456 47),Z6733,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3564,Z7416,Z3564,Z3564⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z4793 u76 76) u90 90),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u65 Z1695 65),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2682 52),Z6835,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3764,Z7623,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R Z7735 u28 28),(R u1 Z14 1)⟩,⟨Z794,(R (R Z4844 u76 76) u100 100),Z794,Z794⟩,⟨Z1787,Z5435,Z1787,Z1787⟩,⟨(R u126 Z2815 126),Z6870,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z194,(R Z4123 u84 84),Z194,Z194⟩,⟨Z1030,(R Z4995 u100 100),Z1030,Z1030⟩,⟨Z1966,(R (R Z5675 u100 100) u107 107),Z1966,Z1966⟩,⟨(R (R Z3094 u28 28) u64 64),Z7026,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4467 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5121 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2248,(R Z5827 u127 127),Z2248,Z2248⟩,⟨Z3422,Z7244,Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z4679 u117 117),Z632,Z632⟩,⟨Z1553,(R Z5251 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2525 57),Z6759,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3621,Z7490,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7778,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z4879 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1826 52),Z5481,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6900,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R Z4168 u84 84),Z288,Z288⟩,⟨(R Z1100 u30 30),(R Z5032 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5697 u100 100) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3201 126),Z7068,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4511 u100 100) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5143 u84 84),Z1358,Z1358⟩,⟨(R u47 Z2306 47),(R Z5858 u117 117),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3452,Z7286,Z3452,Z3452⟩⟩,⟨⟨(R Z675 u30 30),(R Z4734 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5287,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6785,Z2613,Z2613⟩,⟨Z3670,(R Z7526 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4002 u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z4910 u84 84),Z897,Z897⟩,⟨Z1893,(R Z5593 u100 100),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6925,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4235,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,(R Z5060 u84 84),Z1123,Z1123⟩,⟨Z2058,Z5732,Z2058,Z2058⟩,⟨Z3323,Z7127,Z3323,Z3323⟩⟩,⟨⟨Z514,(R Z4602 u107 107),Z514,Z514⟩,⟨Z1384,(R Z5173 u84 84),Z1384,Z1384⟩,⟨(R u47 Z2404 47),Z6714,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3517,(R Z7354 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4767 u76 76) u84 84) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1655,(R Z5321 u90 90),Z1655,Z1655⟩,⟨(R Z2664 u116 116),Z6810,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3746,(R Z7590 u28 28),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4047 u76 76) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4950 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6975,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4322 u100 100),Z334,Z334⟩,⟨Z1182,(R (R Z5083 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5797 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩,⟨⟨Z557,Z4641,Z557,Z557⟩,⟨(R u93 Z1476 93),(R (R Z5207 u90 90) u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u47 Z2463 47),(R Z6738 u28 28),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3570,Z7443,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4801 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2686 52),(R Z6841 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3782,(R Z7648 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7744 u28 28),(R u1 Z18 1)⟩,⟨(R Z805 u76 76),(R Z4851 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5447 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2825,Z6886,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5000 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1974 u110 110),(R Z5680 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3116,Z7039,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4479 u100 100) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R (R Z5127 u84 84) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2260,(R Z5837 u127 127),Z2260,Z2260⟩,⟨Z3428,(R Z7251 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z647,(R Z4695 u117 117),Z647,Z647⟩,⟨Z1571,(R Z5256 u100 100),Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6768,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,Z7500,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7803,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4888 u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1830 52),Z5486,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 Z2881 56),Z6905,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z292,(R (R Z4176 u84 84) u117 117),Z292,Z292⟩,⟨Z1105,(R Z5038 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R (R Z5703 u100 100) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u47 Z3231 47),Z7075,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z440,Z4535,Z440,Z440⟩,⟨(R Z1365 u28 28),(R (R Z5158 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R Z5871 u117 117) u127 127),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3458,Z7299,Z3458,Z3458⟩⟩,⟨⟨Z679,(R Z4745 u76 76),Z679,Z679⟩,⟨Z1635,Z5292,Z1635,Z1635⟩,⟨Z2632,Z6789,Z2632,Z2632⟩,⟨Z3679,Z7547,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4007 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4915 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u57 Z2944 57),Z6934,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4251 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1127,(R Z5065 u84 84),Z1127,Z1127⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5737 u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3333,Z7138,Z3333,Z3333⟩⟩,⟨⟨Z531,(R Z4614 u107 107),Z531,Z531⟩,⟨Z1389,(R Z5178 u84 84),Z1389,Z1389⟩,⟨(R u47 Z2409 47),Z6718,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3527,Z7372,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z710 7),(R Z4776 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5345 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2670 52),Z6814,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3754,(R Z7596 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,⟨(R Z969 u87 87),Z4964,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1947,(R (R Z5649 u117 117) u127 127),Z1947,Z1947⟩,⟨(R u57 Z3019 57),Z6986,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4352,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R (R Z5090 u84 84) u100 100),Z1193,Z1193⟩,⟨(R u106 Z2177 106),(R (R Z5806 u107 107) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩,⟨⟨(R Z569 u28 28),(R Z4647 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1490 93),Z5216,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2498,Z6743,Z2498,Z2498⟩,⟨Z3608,(R Z7449 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z758,(R (R Z4826 u76 76) u100 100),Z758,Z758⟩,⟨Z1724,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1724,Z1724⟩,⟨Z2743,(R Z6847 u28 28),Z2743,Z2743⟩,⟨Z3806,(R Z7688 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R Z7696 u28 28),(R u1 Z4 1)⟩,⟨Z774,(R Z4833 u76 76),Z774,Z774⟩,⟨(R u106 Z1746 106),(R (R Z5402 u90 90) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2780 62),Z6858,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z166,Z4099,Z166,Z166⟩,⟨(R u52 Z977 52),Z4985,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1953,(R Z5658 u100 100),Z1953,Z1953⟩,⟨(R u57 Z3031 57),(R Z6997 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4427,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1202 56),(R Z5097 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5817,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z620 u29 29),(R Z4658 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5240,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6750,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3614,Z7468,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7753 u28 28),(R u65 Z23 65)⟩,⟨(R Z810 u76 76),(R (R Z4870 u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1819,Z5456,Z1819,Z1819⟩,⟨(R u56 Z2834 56),(R Z6891 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z247,(R (R Z4144 u84 84) u100 100),Z247,Z247⟩,⟨Z1082,(R Z5008 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5687 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7053,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4490 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5133 u84 84) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2268 u42 42),Z5845,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3441,Z7267,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4708 u127 127),Z657,Z657⟩,⟨(R u93 Z1580 93),(R Z5277 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2596,Z6774,Z2596,Z2596⟩,⟨Z3649,Z7513,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3974 u76 76),Z7826,(R u1 Z39 1)⟩,⟨Z859,(R (R Z4899 u76 76) u117 117),Z859,Z859⟩,⟨(R u52 Z1835 52),(R Z5502 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6912,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨Z297,(R Z4191 u90 90),Z297,Z297⟩,⟨Z1112,(R Z5046 u127 127),Z1112,Z1112⟩,⟨Z2030,(R Z5719 u107 107),Z2030,Z2030⟩,⟨(R (R Z3315 u120 120) u127 127),Z7084,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4590 u107 107),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1373,(R Z5165 u84 84),Z1373,Z1373⟩,⟨(R u62 Z2356 62),Z6031,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3475,Z7316,Z3475,Z3475⟩⟩,⟨⟨Z689,(R (R Z4755 u76 76) u84 84),Z689,Z689⟩,⟨Z1642,(R Z5302 u127 127),Z1642,Z1642⟩,⟨Z2657,Z6799,Z2657,Z2657⟩,⟨Z3725,Z7571,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,(R Z4023 u76 76),Z88,Z88⟩,⟨Z926,(R Z4925 u100 100),Z926,Z926⟩,⟨(R Z1922 u117 117),(R (R Z5624 u107 107) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),Z6948,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4292 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5789 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u107 107),Z4622,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1427,(R (R Z5188 u84 84) u117 117),Z1427,Z1427⟩,⟨(R u47 Z2423 47),Z6725,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3545,Z7407,Z3545,Z3545⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1689 65),(R (R Z5356 u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6829 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3760,Z7614,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3832,Z7713,(R u1 Z11 1)⟩,⟨Z780,(R (R (R Z4840 u76 76) u100 100) u107 107),Z780,Z780⟩,⟨(R Z1761 u100 100),(R (R Z5413 u90 90) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6865,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4115,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u52 Z986 52),(R Z4991 u100 100),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1960,(R (R Z5672 u100 100) u107 107),Z1960,Z1960⟩,⟨(R u121 Z3048 121),Z7017,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4452,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5118 u84 84) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u47 Z2207 47),(R Z5822 u127 127),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3413,(R Z7238 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z626,(R Z4672 u127 127),Z626,Z626⟩,⟨(R u126 Z1541 126),(R Z5247 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),Z6756,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,Z7474,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7762 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z4876 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R Z5474 u107 107),Z1823,Z1823⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6895,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R Z4159 u84 84),Z270,Z270⟩,⟨Z1095,(R (R Z5025 u107 107) u117 117),Z1095,Z1095⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R Z5692 u100 100) u127 127),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u62 Z3181 62),Z7060,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4506 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5139 u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2296 47),(R Z5852 u127 127),(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3447,Z7278,Z3447,Z3447⟩⟩,⟨⟨Z667,(R Z4731 u127 127),Z667,Z667⟩,⟨Z1606,(R (R Z5284 u107 107) u127 127),Z1606,Z1606⟩,⟨(R (R Z2610 u116 116) u122 122),Z6782,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3665,Z7521,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3982 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z879,(R (R Z4905 u84 84) u90 90),Z879,Z879⟩,⟨Z1871,(R (R Z5589 u100 100) u107 107),Z1871,Z1871⟩,⟨(R u57 Z2933 57),(R Z6922 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4223,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z5056 u127 127),Z1118,Z1118⟩,⟨(R u56 Z2044 56),Z5725,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3320,Z7107,Z3320,Z3320⟩⟩,⟨⟨Z493,(R Z4598 u107 107),Z493,Z493⟩,⟨Z1377,(R Z5170 u84 84),Z1377,Z1377⟩,⟨(R u62 Z2368 62),(R Z6409 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3501,Z7337,Z3501,Z3501⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4762 u76 76) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1649,(R Z5312 u127 127),Z1649,Z1649⟩,⟨(R Z2661 u116 116),Z6806,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3733,Z7584,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4032 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z4935,Z942,Z942⟩,⟨Z1926,Z5630,Z1926,Z1926⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4307 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5794 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3357,Z7188,Z3357,Z3357⟩⟩,⟨⟨Z551,Z4631,Z551,Z551⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5196 u90 90) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u47 Z2458 47),Z6734,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3566,Z7427,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4794 u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R Z5361 u90 90) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6838,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3776,Z7626,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R Z7741 u28 28),(R u1 Z15 1)⟩,⟨Z799,(R (R (R Z4845 u76 76) u100 100) u117 117),Z799,Z799⟩,⟨Z1788,Z5436,Z1788,Z1788⟩,⟨(R u126 Z2816 126),Z6874,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R Z4996 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1969,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1969,Z1969⟩,⟨Z3103,Z7030,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z366 71),(R Z4471 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5122 u84 84),Z1235,Z1235⟩,⟨Z2249,(R Z5831 u127 127),Z2249,Z2249⟩,⟨Z3424,Z7247,Z3424,Z3424⟩⟩,⟨⟨(R u93 Z635 93),Z4687,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1560,(R Z5252 u100 100),Z1560,Z1560⟩,⟨(R u121 Z2535 121),Z6760,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R Z7491 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7787,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4882 u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z5482,Z1827,Z1827⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6901,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4170 u84 84),Z289,Z289⟩,⟨(R Z1101 u30 30),Z5034,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z5698 u100 100) u117 117),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3203 126),Z7070,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4519 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1360,(R Z5146 u84 84),Z1360,Z1360⟩,⟨(R u47 Z2310 47),(R (R Z5859 u117 117) u127 127),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3454,Z7293,Z3454,Z3454⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4739 u76 76) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5288 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u52 Z2619 52),Z6786,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3671,(R Z7527 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4003 u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R (R Z4912 u84 84) u107 107),Z909,Z909⟩,⟨Z1894,(R Z5596 u100 100),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4236,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1124,(R (R Z5061 u84 84) u100 100),Z1124,Z1124⟩,⟨Z2071,Z5733,Z2071,Z2071⟩,⟨Z3324,(R Z7130 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z515,(R Z4603 u107 107),Z515,Z515⟩,⟨Z1386,(R (R Z5174 u84 84) u117 117),Z1386,Z1386⟩,⟨(R u47 Z2406 47),Z6715,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3519,(R Z7355 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4768 u76 76) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1656,(R Z5325 u90 90),Z1656,Z1656⟩,⟨Z2665,Z6811,Z2665,Z2665⟩,⟨Z3750,(R Z7591 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4051 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4954 u100 100),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1937,(R Z5637 u127 127),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6976,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4327,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1183,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1183,Z1183⟩,⟨(R u106 Z2164 106),(R (R Z5798 u107 107) u117 117),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3375,Z7198,Z3375,Z3375⟩⟩,⟨⟨Z559,Z4643,Z559,Z559⟩,⟨(R u93 Z1481 93),(R Z5210 u100 100),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2472,Z6740,Z2472,Z2472⟩,⟨Z3572,(R Z7445 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R Z4805 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6842 u28 28),Z2735,Z2735⟩,⟨Z3801,Z7668,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7747 u28 28),(R u65 Z19 65)⟩,⟨(R Z806 u76 76),(R Z4852 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1814 u100 100),(R Z5449 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2826 56),Z6887,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5001 u100 100) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1975 u110 110),(R Z5681 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7043 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4480 u100 100) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2261,Z5838,Z2261,Z2261⟩,⟨Z3430,(R Z7252 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z652,(R Z4696 u117 117),Z652,Z652⟩,⟨Z1572,(R (R Z5257 u100 100) u127 127),Z1572,Z1572⟩,⟨(R u121 Z2548 121),(R Z6769 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7501,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7808,Z35⟩,⟨(R u65 Z851 65),(R Z4889 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z5487 u127 127),Z1831,Z1831⟩,⟨(R u56 Z2882 56),Z6906,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z293,(R Z4183 u84 84),Z293,Z293⟩,⟨Z1106,Z5040,Z1106,Z1106⟩,⟨(R u71 Z2016 71),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3233 u64 64),Z7077,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z446,Z4536,Z446,Z446⟩,⟨Z1368,(R (R Z5159 u84 84) u107 107),Z1368,Z1368⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5969,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3469,Z7300,Z3469,Z3469⟩⟩,⟨⟨Z680,(R Z4746 u76 76),Z680,Z680⟩,⟨Z1637,(R Z5294 u117 117),Z1637,Z1637⟩,⟨Z2651,Z6793,Z2651,Z2651⟩,⟨Z3689,Z7548,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4014 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R Z4919 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,Z5606,Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z6936 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4266 u90 90) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1128,(R Z5066 u84 84),Z1128,Z1128⟩,⟨(R Z2080 u120 120),(R Z5743 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩,⟨⟨(R Z540 u76 76),(R Z4615 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,(R Z5181 u84 84),Z1390,Z1390⟩,⟨(R u47 Z2411 47),Z6719,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3528,Z7378,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z713 7),(R Z4777 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5350 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6817,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3756,Z7605,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z162,Z4079,Z162,Z162⟩,⟨Z971,(R Z4979 u100 100),Z971,Z971⟩,⟨Z1948,(R Z5652 u127 127),Z1948,Z1948⟩,⟨(R u57 Z3021 57),Z6988,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4363,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1195 56),(R Z5091 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z5810 u107 107) u127 127),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3382,(R Z7205 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z570 u28 28),(R Z4648 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5220,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2499,Z6744,Z2499,Z2499⟩,⟨Z3609,(R Z7452 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z761,(R (R Z4829 u76 76) u107 107),Z761,Z761⟩,⟨(R Z1734 u42 42),(R Z5390 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2744,Z6849,Z2744,Z2744⟩,⟨Z3808,(R Z7689 u28 28),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7698,(R u1 Z5 1)⟩,⟨Z776,(R (R Z4834 u76 76) u117 117),Z776,Z776⟩,⟨(R u106 Z1755 106),(R Z5406 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 Z2781 62),Z6859,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4103,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u52 Z980 52),Z4986,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1954,(R (R Z5659 u100 100) u117 117),Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z7002,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4434 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R Z5100 u84 84),Z1203,Z1203⟩,⟨(R u47 Z2194 47),Z5818,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z4659 u117 117),Z621,Z621⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5242,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6751,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3615,Z7469,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7754 u28 28),(R u65 Z24 65)⟩,⟨Z811,(R (R Z4871 u76 76) u107 107),Z811,Z811⟩,⟨Z1820,Z5457,Z1820,Z1820⟩,⟨Z2836,Z6892,Z2836,Z2836⟩⟩,⟨⟨Z267,(R Z4147 u84 84),Z267,Z267⟩,⟨Z1088,Z5010,Z1088,Z1088⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5688 u100 100),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7054,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4494 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2280 106),(R Z5846 u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3443,Z7268,Z3443,Z3443⟩⟩,⟨⟨Z661,(R Z4715 u117 117),Z661,Z661⟩,⟨(R u93 Z1582 93),(R Z5278 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2605,Z6775,Z2605,Z2605⟩,⟨Z3651,Z7515,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3978 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R (R Z4900 u76 76) u117 117) u127 127),Z864,Z864⟩,⟨Z1836,(R Z5504 u117 117),Z1836,Z1836⟩,⟨(R u56 (R u52 Z2891 52) 56),Z6913,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨Z298,Z4203,Z298,Z298⟩,⟨Z1114,(R Z5047 u117 117),Z1114,Z1114⟩,⟨(R u56 Z2036 56),(R (R Z5721 u107 107) u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3317,(R Z7085 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z473 106),(R Z4591 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1374,(R Z5166 u84 84),Z1374,Z1374⟩,⟨(R u62 Z2358 62),Z6057,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3489,(R Z7322 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z690,(R (R (R Z4756 u76 76) u84 84) u100 100),Z690,Z690⟩,⟨Z1643,Z5305,Z1643,Z1643⟩,⟨Z2658,Z6801,Z2658,Z2658⟩,⟨Z3727,Z7577,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,Z4930,Z938,Z938⟩,⟨(R Z1923 u117 117),Z5625,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2956 121),Z6952,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4295 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z5790 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,Z7166,Z3352,Z3352⟩⟩,⟨⟨Z547,Z4623,Z547,Z547⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u47 Z2425 47),Z6731,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3547,Z7412,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z5357 u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6832,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3762,Z7617,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z7714,(R u1 Z12 1)⟩,⟨Z783,(R (R Z4841 u76 76) u100 100),Z783,Z783⟩,⟨Z1767,(R (R Z5417 u90 90) u127 127),Z1767,Z1767⟩,⟨(R u62 Z2790 62),Z6868,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4116,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u52 Z989 52),(R (R Z4993 u100 100) u107 107),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1962,(R (R Z5673 u100 100) u107 107),Z1962,Z1962⟩,⟨(R u121 Z3059 121),Z7018,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4455 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5119 u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2242,(R Z5824 u117 117),Z2242,Z2242⟩,⟨Z3415,Z7241,Z3415,Z3415⟩⟩,⟨⟨(R u93 Z628 93),Z4675,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 Z1542 126),(R (R Z5249 u100 100) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7479,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7765 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R Z4877 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u52 Z1824 52),(R Z5479 u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6896,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z272,(R Z4160 u84 84),Z272,Z272⟩,⟨(R Z1097 u30 30),(R Z5027 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3191 62),Z7061,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4508 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5140 u84 84),Z1341,Z1341⟩,⟨(R u47 Z2297 47),Z5855,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3449,Z7279,Z3449,Z3449⟩⟩,⟨⟨Z670,(R Z4732 u127 127),Z670,Z670⟩,⟨Z1614,Z5285,Z1614,Z1614⟩,⟨(R Z2611 u122 122),(R Z6783 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3666,(R Z7523 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3983 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,(R Z4908 u84 84),Z882,Z882⟩,⟨Z1873,(R Z5590 u100 100),Z1873,Z1873⟩,⟨(R u57 Z2935 57),Z6923,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4231,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R (R Z5057 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u56 Z2047 56),Z5730,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3321,Z7121,Z3321,Z3321⟩⟩,⟨⟨Z500,(R Z4599 u107 107),Z500,Z500⟩,⟨Z1378,(R (R Z5171 u84 84) u127 127),Z1378,Z1378⟩,⟨(R Z2370 u42 42),(R Z6411 u28 28),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3503,Z7338,Z3503,Z3503⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4763 u76 76) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1650,(R (R Z5315 u90 90) u100 100),Z1650,Z1650⟩,⟨(R Z2662 u116 116),Z6807,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,(R Z7588 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z4940 u90 90) u100 100),Z943,Z943⟩,⟨Z1928,(R Z5631 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4308 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5795 u107 107) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3359,(R Z7192 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z553,(R Z4635 u117 117),Z553,Z553⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5201 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u47 Z2459 47),Z6735,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3568,Z7437,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4797 u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6839 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨Z3778,Z7636,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7742 u28 28),(R u1 Z16 1)⟩,⟨Z800,(R (R Z4847 u76 76) u100 100),Z800,Z800⟩,⟨Z1790,(R Z5443 u100 100),Z1790,Z1790⟩,⟨(R u126 Z2818 126),Z6884,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z4997 u100 100),Z1046,Z1046⟩,⟨(R Z1971 u110 110),(R (R Z5678 u100 100) u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3104,Z7033,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4477 u100 100) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5125 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2251,(R Z5833 u117 117),Z2251,Z2251⟩,⟨Z3425,(R Z7249 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u93 Z641 93),Z4688,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1562,(R Z5253 u100 100),Z1562,Z1562⟩,⟨(R u121 Z2541 121),Z6764,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7494,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7798,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4883 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1828 52),Z5483,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6902,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4171 u84 84),Z290,Z290⟩,⟨(R Z1102 u30 30),Z5036,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),(R Z5700 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R Z7072 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4523,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R (R Z5147 u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R Z5864 u117 117),Z2320,Z2320⟩,⟨Z3455,Z7295,Z3455,Z3455⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4742 u76 76) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2620 52),Z6787,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3675,(R Z7530 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4004 u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4913 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1895,(R (R Z5597 u100 100) u127 127),Z1895,Z1895⟩,⟨(R u57 Z2941 57),Z6931,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4247,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1125,(R Z5062 u84 84),Z1125,Z1125⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5734 u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3326,(R Z7132 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z518,(R Z4604 u107 107),Z518,Z518⟩,⟨Z1387,(R Z5176 u84 84),Z1387,Z1387⟩,⟨(R u47 Z2407 47),Z6716,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3521,(R Z7357 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z4771 u76 76),Z705,Z705⟩,⟨Z1658,(R (R Z5340 u90 90) u100 100),Z1658,Z1658⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6812,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3752,(R Z7592 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,(R Z4052 u84 84),Z141,Z141⟩,⟨(R Z967 u84 84),Z4958,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1939,(R Z5642 u127 127),Z1939,Z1939⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6978,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4339,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R (R Z5086 u84 84) u90 90),Z1184,Z1184⟩,⟨(R u106 Z2166 106),(R Z5800 u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3376,Z7202,Z3376,Z3376⟩⟩,⟨⟨Z561,Z4644,Z561,Z561⟩,⟨(R u93 Z1485 93),Z5214,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2480 u64 64),Z6741,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,(R Z7446 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R Z4807 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5384 u90 90) u107 107),Z1712,Z1712⟩,⟨Z2740,(R Z6843 u28 28),Z2740,Z2740⟩,⟨Z3803,Z7669,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7748 u28 28),(R u65 Z20 65)⟩,⟨(R Z807 u76 76),(R (R Z4855 u76 76) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5450 u100 100) u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u56 Z2827 56),Z6888,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5004,Z1076,Z1076⟩,⟨(R Z1976 u110 110),(R Z5682 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7046,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z387,(R Z4483 u100 100),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5130 u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,(R Z5839 u117 117),Z2262,Z2262⟩,⟨Z3433,(R Z7253 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z653,Z4703,Z653,Z653⟩,⟨(R Z1574 u29 29),Z5260,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2560,Z6771,Z2560,Z2560⟩,⟨Z3644,Z7505,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,Z7819,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R (R Z4890 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1832 52),Z5489,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z6907 u28 28),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z294,(R Z4184 u84 84),Z294,Z294⟩,⟨Z1108,(R Z5041 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z5707 u100 100) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z7078,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z452,(R Z4539 u117 117),Z452,Z452⟩,⟨Z1369,(R (R Z5160 u84 84) u107 107),Z1369,Z1369⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5977,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3470,Z7302,Z3470,Z3470⟩⟩,⟨⟨Z681,(R (R Z4750 u76 76) u127 127),Z681,Z681⟩,⟨Z1638,Z5296,Z1638,Z1638⟩,⟨Z2652,Z6794,Z2652,Z2652⟩,⟨Z3690,Z7551,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4018 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4920 u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,(R Z5617 u107 107),Z1919,Z1919⟩,⟨(R u57 Z2946 57),Z6938,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4268 u90 90) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5068 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5748 u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3337,Z7152,Z3337,Z3337⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4618 u107 107) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,(R (R Z5182 u84 84) u127 127),Z1391,Z1391⟩,⟨(R u47 Z2412 47),Z6720,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3530,Z7398,Z3530,Z3530⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4778 u76 76),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u1 Z1672 1),(R (R Z5352 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6818,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3757,Z7607,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z163,(R Z4087 u107 107),Z163,Z163⟩,⟨Z973,(R Z4982 u107 107),Z973,Z973⟩,⟨Z1949,(R (R Z5654 u100 100) u107 107),Z1949,Z1949⟩,⟨(R u57 Z3022 57),Z6991,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4364,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),(R Z5094 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5812 u107 107) u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3384,Z7210,Z3384,Z3384⟩⟩,⟨⟨(R Z571 u28 28),Z4654,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5235 u100 100),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2500,Z6747,Z2500,Z2500⟩,⟨Z3610,Z7454,Z3610,Z3610⟩⟩,⟨⟨Z770,(R Z4830 u76 76),Z770,Z770⟩,⟨(R Z1736 u42 42),(R Z5395 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2772,Z6855,Z2772,Z2772⟩,⟨Z3809,(R Z7690 u28 28),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7705,(R u1 Z6 1)⟩,⟨Z777,(R (R Z4837 u76 76) u127 127),Z777,Z777⟩,⟨(R u106 Z1756 106),(R (R Z5407 u90 90) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6863,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4104,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z982,Z4989,Z982,Z982⟩,⟨Z1956,(R Z5661 u100 100),Z1956,Z1956⟩,⟨(R u57 Z3034 57),Z7003,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z360,Z4439,Z360,Z360⟩,⟨Z1222,(R (R Z5101 u84 84) u127 127),Z1222,Z1222⟩,⟨(R u47 Z2196 47),(R Z5819 u117 117),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3395,Z7227,Z3395,Z3395⟩⟩,⟨⟨(R Z623 u29 29),Z4667,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5245,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2506 u110 110),Z6753,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3616,Z7470,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R Z7755 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1821 52),Z5462,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2838,Z6893,Z2838,Z2838⟩⟩,⟨⟨Z268,(R (R Z4154 u84 84) u107 107),Z268,Z268⟩,⟨Z1089,(R Z5021 u107 107),Z1089,Z1089⟩,⟨(R u7 Z1987 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7056,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4495 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5136 u84 84) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5848 u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3445,Z7273,Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z4716 u117 117),Z663,Z663⟩,⟨(R u93 Z1591 93),(R (R Z5281 u107 107) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6779,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3661,Z7516,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3979 u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,(R (R Z4903 u76 76) u127 127),Z875,Z875⟩,⟨(R u52 Z1837 52),(R Z5508 u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6918,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4208 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1115,(R Z5052 u117 117),Z1115,Z1115⟩,⟨Z2041,(R Z5723 u107 107),Z2041,Z2041⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z484 106),(R Z4594 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1375,(R Z5167 u84 84),Z1375,Z1375⟩,⟨(R u62 Z2362 62),Z6081,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3491,Z7335,Z3491,Z3491⟩⟩,⟨⟨Z692,(R (R (R Z4759 u76 76) u84 84) u107 107),Z692,Z692⟩,⟨Z1644,(R Z5308 u117 117),Z1644,Z1644⟩,⟨Z2659,Z6802,Z2659,Z2659⟩,⟨Z3729,(R Z7578 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,Z4931,Z940,Z940⟩,⟨Z1924,Z5626,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6955,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4296 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R Z5791 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3353,Z7176,Z3353,Z3353⟩⟩,⟨⟨Z548,Z4624,Z548,Z548⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5192 u84 84) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z6732,Z2454,Z2454⟩,⟨Z3563,(R Z7413 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z4792 u76 76) u90 90),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u65 Z1694 65),(R (R Z5358 u90 90) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6834,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3763,Z7622,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R Z7734 u28 28),(R u1 Z13 1)⟩,⟨Z788,(R (R Z4842 u76 76) u100 100),Z788,Z788⟩,⟨Z1773,(R Z5431 u100 100),Z1773,Z1773⟩,⟨(R u62 Z2792 62),Z6869,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4119 u127 127),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1023,(R Z4994 u100 100),Z1023,Z1023⟩,⟨Z1963,(R (R Z5674 u100 100) u107 107),Z1963,Z1963⟩,⟨Z3071,Z7021,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),Z4463,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5120 u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2247,Z5826,Z2247,Z2247⟩,⟨Z3420,Z7243,Z3420,Z3420⟩⟩,⟨⟨(R u93 Z631 93),Z4676,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1546 126),(R Z5250 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),Z6758,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,Z7482,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7777,(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R Z4878 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,(R (R Z5480 u107 107) u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6897,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z287,(R Z4162 u84 84),Z287,Z287⟩,⟨(R Z1098 u30 30),Z5029,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5696 u100 100),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7067,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4510 u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,(R Z5141 u84 84),Z1353,Z1353⟩,⟨(R u47 Z2299 47),(R Z5856 u127 127),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3451,Z7283,Z3451,Z3451⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4733 u76 76) u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5286,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6784,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3668,(R Z7525 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,(R (R Z4909 u84 84) u100 100),Z887,Z887⟩,⟨Z1879,(R Z5591 u100 100),Z1879,Z1879⟩,⟨(R u57 Z2936 57),Z6924,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4232,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5058 u84 84),Z1121,Z1121⟩,⟨Z2052,(R Z5731 u127 127),Z2052,Z2052⟩,⟨Z3322,Z7123,Z3322,Z3322⟩⟩,⟨⟨Z503,(R Z4600 u107 107),Z503,Z503⟩,⟨Z1381,(R Z5172 u84 84),Z1381,Z1381⟩,⟨(R u47 Z2402 47),Z6713,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3505,Z7339,Z3505,Z3505⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4766 u76 76) u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1652,(R Z5319 u90 90),Z1652,Z1652⟩,⟨(R Z2663 u116 116),(R Z6808 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,(R Z7589 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4043 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R Z4946 u90 90),Z958,Z958⟩,⟨Z1929,Z5632,Z1929,Z1929⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6972 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4311 u90 90) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1149 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5796 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z7195,Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z4636 u117 117),Z555,Z555⟩,⟨(R u93 Z1475 93),(R Z5206 u90 90),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u47 Z2461 47),Z6737,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3569,Z7439,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z5371 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z6840 u28 28),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,⟨Z3780,Z7639,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7743 u28 28),(R u1 Z17 1)⟩,⟨Z804,(R (R (R Z4848 u76 76) u100 100) u127 127),Z804,Z804⟩,⟨Z1791,(R (R Z5445 u100 100) u107 107),Z1791,Z1791⟩,⟨(R (R Z2821 u117 117) u120 120),Z6885,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z4998 u100 100) u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1972 u110 110),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3107,Z7038,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4478 u100 100) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R (R Z5126 u84 84) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,(R (R Z5834 u117 117) u127 127),Z2252,Z2252⟩,⟨Z3427,(R Z7250 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z644 93),(R Z4691 u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1563,(R (R Z5254 u100 100) u117 117),Z1563,Z1563⟩,⟨(R u121 Z2542 121),Z6767,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7497,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7799,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4884 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z5484 u117 117),Z1829,Z1829⟩,⟨(R u56 (R u52 Z2879 52) 56),Z6903,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨Z291,(R Z4172 u84 84),Z291,Z291⟩,⟨Z1103,Z5037,Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R (R Z5701 u100 100) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7074,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z436,Z4527,Z436,Z436⟩,⟨(R Z1364 u28 28),(R (R Z5157 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R Z5868 u127 127),Z2339,Z2339⟩,⟨Z3456,(R Z7297 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z678 u30 30),(R Z4744 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1634,(R Z5291 u127 127),Z1634,Z1634⟩,⟨(R u52 Z2623 52),Z6788,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3677,Z7541,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4006 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4914 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,Z5600,Z1897,Z1897⟩,⟨(R u57 Z2942 57),Z6932,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1126,(R (R Z5064 u84 84) u107 107),Z1126,Z1126⟩,⟨(R Z2078 u100 100),Z5736,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3328,(R Z7133 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z519,(R (R Z4607 u107 107) u117 117),Z519,Z519⟩,⟨Z1388,(R (R Z5177 u84 84) u127 127),Z1388,Z1388⟩,⟨(R u47 Z2408 47),Z6717,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3524,(R Z7358 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4772 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5344 u90 90),Z1659,Z1659⟩,⟨(R u52 Z2669 52),Z6813,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3753,(R Z7593 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,⟨(R (R Z968 u84 84) u87 87),Z4959,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1945,(R Z5648 u117 117),Z1945,Z1945⟩,⟨Z3018,Z6985,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4343,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u106 Z2171 106),(R (R Z5801 u107 107) u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨Z564,(R Z4646 u127 127),Z564,Z564⟩,⟨(R u93 Z1487 93),Z5215,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2497,Z6742,Z2497,Z2497⟩,⟨Z3579,(R Z7448 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4809 u76 76) u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1715,(R (R Z5388 u90 90) u107 107),Z1715,Z1715⟩,⟨Z2741,(R Z6844 u28 28),Z2741,Z2741⟩,⟨Z3805,Z7672,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z7749 u28 28),(R u65 Z21 65)⟩,⟨Z808,(R (R Z4868 u76 76) u107 107),Z808,Z808⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5452 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u56 Z2830 56),Z6889,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4140 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5005,Z1077,Z1077⟩,⟨Z1977,(R Z5685 u100 100),Z1977,Z1977⟩,⟨(R Z3120 u122 122),Z7048,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4486 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5131 u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u42 42),(R Z5842 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3434,(R Z7256 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨Z1578,(R Z5264 u117 117),Z1578,Z1578⟩,⟨(R u52 Z2576 52),Z6772,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3645,Z7508,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3895 u76 76),Z7822,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R (R Z4893 u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z5492,Z1833,Z1833⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6910,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z295,(R (R Z4187 u84 84) u127 127),Z295,Z295⟩,⟨Z1109,Z5042,Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R Z5717 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3303 126),Z7081,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z457,Z4547,Z457,Z457⟩,⟨Z1370,(R (R Z5163 u84 84) u107 107),Z1370,Z1370⟩,⟨(R (R Z2347 u111 111) u125 125),Z6001,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3471,Z7309,Z3471,Z3471⟩⟩,⟨⟨Z683,(R (R Z4751 u76 76) u84 84),Z683,Z683⟩,⟨Z1640,(R Z5297 u127 127),Z1640,Z1640⟩,⟨Z2655,Z6795,Z2655,Z2655⟩,⟨Z3691,Z7557,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4019 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z4921 u90 90),Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z5618 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6939,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4283 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5071 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5749 u117 117) u127 127),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3339,Z7153,Z3339,Z3339⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4619 u107 107) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1392,(R Z5185 u84 84),Z1392,Z1392⟩,⟨(R u47 Z2413 47),(R Z6721 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3531,(R Z7401 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4780 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6819 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3758,Z7612,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z164,Z4091,Z164,Z164⟩,⟨(R u52 Z974 52),Z4983,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1950,(R Z5655 u100 100),Z1950,Z1950⟩,⟨(R u57 Z3029 57),(R Z6994 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4422 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1198 56),(R Z5095 u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3385,Z7211,Z3385,Z3385⟩⟩,⟨⟨(R Z572 u28 28),Z4655,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5238 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6748,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3611,Z7461,Z3611,Z3611⟩⟩,⟨⟨Z771,(R Z4831 u76 76),Z771,Z771⟩,⟨(R Z1738 u42 42),(R (R Z5396 u90 90) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6856,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3823,(R Z7692 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31525 ok31525)
