import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31465 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301640203) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 864793387331960884) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996941) (lf 1130485978969063432) (lf 5167996941) (lf 5167996941)) (node (lf 16712130743) (lf 5903651740395191353366) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293049477) (lf 918820091662532636) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886352044) (lf 8265042165009354391606) (lf 12886352044) (lf 12886352044)) (node (lf 15101272265) (lf 137999044821018) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 7969849211738563002400) (lf 3326221) (lf 3326221))) (node (node (lf 12416376969) (lf 105558888153128) (lf 12416376969) (lf 12416376969)) (node (lf 35738356244511) (lf 900825484630753344) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474179749) (lf 138004682702958) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162431) (lf 7453340386469849055280) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 8264961094718503436332) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 112157300310092) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 7305703361494888349704) (lf 61030076604459) (lf 61030076604459)) (lf 3285391))) (node (node (node (lf 1335443) (lf 85769020833820) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1008916274136809524) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 1130484879725854732) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315055288) (lf 8560036930209727168534) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288473613) (lf 8412724189696705167388) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 1008906378532306998) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321693) (lf 1130507971080994852) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 7453277329477995986980) (lf 3293463) (lf 3293463))) (node (node (lf 972878685320429704) (lf 1008918473160097832) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389105) (lf 1008911876090445888) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643271) (lf 1130534361910591562) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342661) (lf 972885284000301124) (lf 3342661) (lf 3342661))) (node (node (lf 3422871587) (lf 105564659515436) (lf 3422871587) (lf 3422871587)) (node (lf 4899528773) (lf 125351037190230) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 8560172030501967134728) (lf 7315497005) (lf 7315497005)) (lf 3506553))) (node (node (node (lf 10000343173) (lf 85767678754844) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059277) (lf 136347495612468) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470404365078690807826) (lf 1130494775867523092) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105533) (lf 8781505945485701529622) (lf 2105533) (lf 2105533))) (node (node (lf 10403111059) (lf 864785690750451752) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 864793390150582330) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321697) (lf 138001058709546) (lf 6510321697) (lf 6510321697)) (node (lf 3260709) (lf 792724800190939174) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 737320) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 8265060189303468556360) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 6051207670890045292552) (lf 7047274597) (lf 7047274597)) (node (lf 3277139) (lf 7969885257028256448574) (lf 3277139) (lf 3277139))) (node (node (lf 55528357437477) (lf 94564040491052) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 15033172058) (lf 110514274869385) (lf 110514274869385)) (node (lf 860209) (lf 6493920523659648335884) (lf 860209) (lf 860209)) (lf 327691))) (node (node (node (lf 9740205138888510980100) (lf 8264979100320919928860) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1958065) (lf 868404) (lf 1958065) (lf 1958065)) (node (lf 103367511432038939215151174) (lf 1130514567211335702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 855768597904474138) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 123151745187880) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 12482953274) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 972868785286086694) (lf 3440941) (lf 3440941))) (node (node (lf 88521223348365) (lf 819749693805723692) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953832472922519257092) (lf 9150593976835685220424) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047028777) (lf 828752500516749320) (lf 7047028777) (lf 7047028777)) (node (lf 3342687) (lf 909835982688829510) (lf 3342687) (lf 3342687))) (node (node (lf 1368103) (lf 8486529189186280128556) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 136354475212896) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 828759097855049740) (lf 2056403) (lf 2056403)) (lf 105560230330375)))) (node (node (node (node (lf 155655) (lf 16643981323) (lf 155655) (lf 155655)) (node (lf 10920940892388331929636) (lf 900825483422728244) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939107644646129676) (lf 1130494775062216712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13872496543863466164312) (lf 828750302432985110) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 94568470126724) (lf 8486421093999130017820) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557187603) (lf 918834385313693750) (lf 3557187603) (lf 3557187603)) (node (lf 51133398212635) (lf 1130500274231050272) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 8560262115688654241824) (lf 3260687) (lf 3260687))) (node (node (lf 12416458901) (lf 105560230330408) (lf 12416458901) (lf 12416458901)) (node (lf 1432179320012849182) (lf 900825485704495168) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1062975421309026468) (lf 1130522266477199422) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 9150404810258172526636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 8486511192379956658252) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261412394) (lf 882806691161735176) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457393))) (node (node (node (lf 1089541) (lf 7379472334386467536924) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 112155958018100) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1130493675819008012) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 7231916392896497319958) (lf 1007723) (lf 1007723))) (node (node (lf 139273) (lf 123155772080156) (lf 139273) (lf 139273)) (node (lf 65425170161687) (lf 8412724203990356328502) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690034719) (lf 1130496976098770982) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277083) (lf 8781442902787499622436) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 1117004865827602472) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744801) (lf 8412724209487914467392) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805324288199) (lf 138004682096734) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260743) (lf 972886383511928902) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 8265042159511796252716) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 123152416637014) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999)) (lf 3375485))) (node (node (node (lf 11074117765) (lf 1116978477548339228) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 136347495645236) (lf 103915728511117) (lf 103915728511117)) (node (lf 14161584277) (lf 1130514567077117972) (lf 14161584277) (lf 14161584277)) (node (lf 17249018049) (lf 8781623039076013375510) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 1026915279751708712) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8265042167208377647162) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101264032) (lf 1130514568553513002) (lf 15101264032) (lf 15101264032)) (node (lf 3260711) (lf 891813892429758502) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 1117015860944044072) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 9150503904843137646664) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 7010438362724686807048) (lf 7047274569) (lf 7047274569)) (node (lf 3277145) (lf 7969903271426765963326) (lf 3277145) (lf 3277145))) (node (node (lf 29140078338053) (lf 94565114232876) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668906181) (lf 126450951569498) (lf 128107668906181) (lf 128107668906181)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (lf 1026915279751708683))) (node (node (node (lf 13490004101) (lf 864776896133988380) (lf 13490004101) (lf 13490004101)) (node (lf 1564839) (lf 8264979114614571089974) (lf 1564839) (lf 1564839)) (node (lf 66526426882121) (lf 1130534358420930582) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 7231862355198526914592) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044238822162438) (lf 900819985864507432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150620029082) (lf 8412724206189379584058) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 138000521216048) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 8560081977201117233194) (lf 3375413) (lf 3375413))) (node (node (lf 846764701413228684) (lf 918828887084269612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495683) (lf 125357748158536) (lf 13490495683) (lf 13490495683)) (node (lf 136904835915977) (lf 6494001586253917896712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 8781623065464292442182) (lf 3391845) (lf 3391845))) (node (node (lf 88859811120682653817520134) (lf 126455380754476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 1117018059967381604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 972878683977744396) (lf 1728691) (lf 1728691)) (lf 123151745466379)))) (node (node (node (node (lf 548875) (lf 837755296490520604) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1008911876090232884) (lf 1400875) (lf 1400875)) (node (lf 129756131049612) (lf 138001058430984) (lf 129756131049612) (lf 129756131049612)) (node (lf 141303956299961) (lf 8560009908611962896406) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 139275) (lf 1026906483659030556) (lf 139275) (lf 139275)) (node (lf 12282388627) (lf 918834386655871030) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 137999447474208) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 828753601907441700) (lf 3195157) (lf 3195157))) (node (node (lf 12416458889) (lf 109956934729768) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 138001863393348) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473729) (lf 972874282844225584) (lf 3473729) (lf 3473729))) (node (node (lf 15100813469) (lf 837764095804915756) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848774) (lf 1026932872340865100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742821) (lf 101164197330952) (lf 7315742821) (lf 7315742821)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 8264916049926136627228) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 1035940071326974004) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 794701) (lf 1130507969470382092) (lf 794701) (lf 794701)) (node (lf 1007725) (lf 8560081966206000955414) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 8486529194683838267446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393756454942) (lf 1130507971215212582) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 1044936279626416164) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897477251082) (lf 125351037157416) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7121298999747529801888) (lf 9150611986836148224064) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 7305541231908302716936) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 1044946176573243466) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 15301640278) (lf 7047028805) (lf 7047028805)) (node (lf 61030076833871) (lf 8560262102494514708488) (lf 61030076833871) (lf 61030076833871)) (lf 3473789))) (node (node (node (lf 13221798021) (lf 819740900128636956) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 1117015860944044084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118761350267028) (lf 1130491477466808342) (lf 118761350267028) (lf 118761350267028)) (node (lf 3187075) (lf 8781370839695903424538) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 11543085096) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184567) (lf 918836584605384762) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 1044936279760633894) (lf 3522857) (lf 3522857))) (node (node (lf 51129505521677) (lf 1117018059967332392) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 109958277021768) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 8781325793804024987656) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 1044939574134685758) (lf 3391835) (lf 3391835))) (node (node (lf 88255274378863047984037892) (lf 94565114265644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044953874296258756) (lf 16643981402) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811059) (lf 8559955859918876213260) (lf 811059) (lf 811059)) (lf 125351036878859))) (node (node (node (lf 352267) (lf 864776897476165660) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 102266795671606) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248956297288) (lf 1130496975293464602) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913))) (node (node (lf 12215050386) (lf 1035927976698888232) (lf 12215050386) (lf 12215050386)) (node (lf 12953559227) (lf 9150611983537613340730) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076773038304280644) (lf 1130534360165761072) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 855785096081817648) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 1026915279751774252) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 112156226535500) (lf 15369543875) (lf 15369543875)) (node (lf 128108541542600) (lf 747672311242735624) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359079) (lf 1044953867785846872) (lf 3359079) (lf 3359079))) (node (node (lf 15503646887) (lf 864791188308672564) (lf 15503646887) (lf 15503646887)) (node (lf 13691871426) (lf 136354877866086) (lf 13691871426) (lf 13691871426)) (node (lf 958517) (lf 6493929535256949604372) (lf 958517) (lf 958517)) (lf 7114276875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767947091996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 12885426228) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 647239) (lf 1130522262853320712) (lf 647239) (lf 647239)) (node (lf 141303956054201) (lf 7010501420816051503126) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 647199) (lf 1026906483659063324) (lf 647199) (lf 647199)) (node (lf 1387172460461703188) (lf 1008906378532274230) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321755) (lf 792723702222815268) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 8560036937906308562980) (lf 3162391) (lf 3162391))) (node (node (lf 828750302433935496) (lf 1117002666804314152) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1441187619047604256) (lf 1008911876090413120) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 1130534361642156102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 972881985465417790) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 126457528238156) (lf 126457260597442) (lf 126457260597442)) (node (lf 893005) (lf 7969849198544423469064) (lf 893005) (lf 893005)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 837755296490618908) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 6040502324) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 7231979443291280621590) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 12214681654) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338137) (lf 137999850127398) (lf 6510338137) (lf 6510338137)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321))) (node (node (lf 10470252690) (lf 123151745499176) (lf 10470252690) (lf 10470252690)) (node (lf 9445602264933327044768) (lf 12885770304) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076843046387410583718) (lf 6272559592575707807752) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 127555697705054) (lf 3178833) (lf 3178833))) (node (node (lf 29139809902627) (lf 8412634126500250615852) (lf 29139809902627) (lf 29139809902627)) (node (lf 5973286921) (lf 1026943867054456922) (lf 5973286921) (lf 5973286921)) (node (lf 7449944113) (lf 5682263784414951669772) (lf 7449944113) (lf 7449944113)) (lf 85765396856839))) (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 1117018059967332404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 1130500273559961622) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 7010555466210603302938) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 109955995041832) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 9150503897146556252218) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 882802292242808880) (lf 6778806307) (lf 6778806307)) (node (lf 3260715) (lf 8560145025396877279270) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875768844) (lf 15435874344) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8338874188302428700867) (lf 13422510152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 8559982879317617229832) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178845) (lf 972885277960503364) (lf 3178845) (lf 3178845))) (node (node (lf 125355869642914) (lf 8486511174787770613804) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874296258696) (lf 125359358771296) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023651) (lf 693631314737446924) (lf 2023651) (lf 2023651)) (lf 918834384642424839))) (node (node (node (lf 42334217805837) (lf 8265042150715703230492) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477609) (lf 8412580088802280210486) (lf 4362477609) (lf 4362477609)) (node (lf 16711885001) (lf 1130511268944838682) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 8560081971703559094304) (lf 3178765) (lf 3178765))) (node (node (lf 14563860629) (lf 102261695397928) (lf 14563860629) (lf 14563860629)) (node (lf 12953559197) (lf 12483117114) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076773038304034852) (lf 118759604838488) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359035) (lf 972878686393663536) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 6863008545114027376684) (lf 4228112411) (lf 4228112411)) (node (lf 13490495621) (lf 13690912844) (lf 13490495621) (lf 13490495621)) (node (lf 59930565173323) (lf 765686709752250376) (lf 59930565173323) (lf 59930565173323)) (lf 3391851)) (node (node (lf 57727112241189) (lf 100061598367796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663170) (lf 138002266234954) (lf 1663170) (lf 1663170)) (node (lf 7986798679) (lf 7969786154746709934100) (lf 7986798679) (lf 7986798679)) (lf 125351439925259))))) (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 102260621656116) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241755205) (lf 1130488177992351752) (lf 6241755205) (lf 6241755205)) (node (lf 16577781943) (lf 7010456384819777716246) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 918820091930968092) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 8486403093894271664182) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1130534358689366042) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 855771896439357472) (lf 3162383) (lf 3162383))) (node (node (lf 14563860617) (lf 105559156588584) (lf 14563860617) (lf 14563860617)) (node (lf 35738356211743) (lf 8265042170506912530496) (lf 35738356211743) (lf 35738356211743)) (node (lf 1062977070778040516) (lf 1130511271360757822) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244351) (lf 7969849220534656024624) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 1117004865827717196) (lf 15369543813) (lf 15369543813)) (node (lf 58830516477995) (lf 7969786148149640167432) (lf 58830516477995) (lf 58830516477995)) (lf 3375473))) (node (node (node (lf 1597587) (lf 1116978477548240924) (lf 1597587) (lf 1597587)) (node (lf 102266125508770) (lf 1035937872303685684) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731147) (lf 1130485979237498892) (lf 7449731147) (lf 7449731147)) (node (lf 1121531562716496056) (lf 6494019608349008805910) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 139277) (lf 8486511165991677591580) (lf 139277) (lf 139277)) (node (lf 30239992635415) (lf 1026920777310224438) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 1130514568150859812) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 7969786163542802956324) (lf 3326231) (lf 3326231))) (node (node (lf 972878685320413320) (lf 1026932871938015272) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389089) (lf 1026926274868363328) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726957799) (lf 118755108307032) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162439) (lf 107764488323140) (lf 3162439) (lf 3162439))) (node (node (lf 6644097059) (lf 7527172396562072010796) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 7114276950) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 7453376393276635529224) (lf 15906676941) (lf 15906676941)) (lf 3539321))) (node (node (node (lf 11074084997) (lf 85767947190300) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511141) (lf 704564) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 1130496974890811412) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 8560181045397803286550) (lf 1941693) (lf 1941693))) (node (node (lf 12013723795) (lf 900814488306286632) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288929) (lf 1130507971483648042) (lf 6510288929) (lf 6510288929)) (node (lf 3162407) (lf 8560081975002093977638) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 1026943867054456872) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570601027) (lf 8412634141893413404744) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 6124994647185017716744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 891817186132803646) (lf 3359063) (lf 3359063))) (node (node (lf 29139809902597) (lf 1008900880974135340) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 125351439925338) (lf 128107668906183) (lf 128107668906183)) (node (lf 1657385143260479536) (lf 828743704692031500) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 94561490010123))) (node (node (node (lf 79791760605864921497911300) (lf 102265050841116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400999) (lf 16643981364) (lf 1400999) (lf 1400999)) (node (lf 1777753) (lf 1130522263792844822) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 8560145018799807512602) (lf 3416479) (lf 3416479))) (node (node (lf 47832447049751) (lf 125351036878888) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104749883086422042) (lf 1008908577555562554) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 972874284790382640) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 1044926379995152422) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638221) (lf 837764092583641132) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681079912863791333380) (lf 123158724870216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 7305649318299359805448) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490145) (lf 8781560015069509140550) (lf 3490145) (lf 3490145))) (node (node (lf 56628540153895) (lf 1026915280154820652) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1035953265735155812) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 8560081960708442816524) (lf 2056371) (lf 2056371)) (lf 12885426187)))) (node (node (node (node (lf 548871) (lf 774704900767809564) (lf 548871) (lf 548871)) (node (lf 10920940888539839889416) (lf 918839882200645684) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 112713566560397) (lf 1130496974085505032) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 7010483406417541988374) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112160656171140) (lf 918820093004709916) (lf 112160656171140) (lf 112160656171140)) (node (lf 3959873587) (lf 918834385582129206) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 1130507970812559392) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 1044923081460269088) (lf 3293455) (lf 3293455))) (node (node (lf 12416360585) (lf 1116998268757737512) (lf 12416360585) (lf 12416360585)) (node (lf 106115691405495) (lf 109964048269376) (lf 106115691405495) (lf 106115691405495)) (node (lf 1062977070777794724) (lf 138001460740158) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375425) (lf 7969885249331675054128) (lf 3375425) (lf 3375425))) (node (node (lf 10625756950164884652048) (lf 100067101294636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 1008918473831350348) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288167125515646877738) (lf 891813890416492552) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3482023))) (node (node (node (lf 872488965) (lf 7527046286976412385308) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 112156226453556) (lf 24741897609229) (lf 24741897609229)) (node (lf 647241) (lf 1130494775330652172) (lf 647241) (lf 647241)) (node (lf 1007707) (lf 7305703369191469744150) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 8486529180390187106332) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 8486511180285328752694) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690001999) (lf 1130500274633703462) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 891813892295540772) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707987) (lf 13690830888) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557171377) (lf 1008911876761583680) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608413863) (lf 1130534363923857512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 1044943977549987910) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 8412616112101741101100) (lf 15235063971) (lf 15235063971)) (node (lf 4899528713) (lf 15033172054) (lf 4899528713) (lf 4899528713)) (node (lf 7449960551) (lf 7969903241739952013320) (lf 7449960551) (lf 7449960551)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 10469408796) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 737332) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564237461) (lf 137998642167828) (lf 14564237461) (lf 14564237461)) (node (lf 17248821441) (lf 1071939182069006358) (lf 17248821441) (lf 17248821441))) (node (node (lf 7748434236364146507923) (lf 1035922479140667432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8486403096093294919738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589619360) (lf 1130522265135022122) (lf 140752589619360) (lf 140752589619360)) (node (lf 3309863) (lf 909828290939273254) (lf 3309863) (lf 3309863))) (node (node (lf 51129237069845) (lf 15033172008) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161584323) (lf 112163608428616) (lf 14161584323) (lf 14161584323)) (node (lf 7047274537) (lf 7305586267904576503816) (lf 7047274537) (lf 7047274537)) (node (lf 3293529) (lf 8560199081786545356862) (lf 3293529) (lf 3293529))) (node (node (lf 55528894341157) (lf 1116987273641639980) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 15435874394) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007715) (lf 7453151215494289850380) (lf 1007715) (lf 1007715)) (lf 94565113888779))) (node (node (node (lf 13422895236) (lf 864776896402423836) (lf 13422895236) (lf 13422895236)) (node (lf 1958055) (lf 8412553067204515938358) (lf 1958055) (lf 1958055)) (node (lf 66526963769417) (lf 1130491477735243802) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 7453223284083444187168) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044239291965446) (lf 918834384642424872) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227824150619963546) (lf 1008908578226700346) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1044931878828441648) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 1044936280029069354) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 94563771777068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907571876035) (lf 126457259802696) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835899593) (lf 828753600028393480) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 1044943972181196870) (lf 3424613) (lf 3424613))) (node (node (lf 10847144912192706764806) (lf 1116987273641803820) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 99740291179273090748661770) (lf 15301689444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126035161941164210) (lf 1044936278015803404) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 126450683002891)))) (node (node (node (node (lf 286739) (lf 864776894657396764) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1026926274868150324) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1130507969201946632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775456441) (lf 8781370837496880168982) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139271) (lf 85769021210652) (lf 139271) (lf 139271)) (node (lf 12550824099) (lf 9150503894947532996662) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 1130534359092019232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 7231871364596804927524) (lf 3227925) (lf 3227925))) (node (node (lf 14563942537) (lf 1008916274136809512) (lf 14563942537) (lf 14563942537)) (node (lf 35738356162593) (lf 8412634137495366893632) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 1130534361507938372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 8560262124484747264048) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454621) (lf 102266124582956) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 9150611993433217990732) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742797) (lf 1044936277747367944) (lf 7315742797) (lf 7315742797)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 8412490002516081475612) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292748) (lf 112157300195380) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510190609) (lf 1130514566540247052) (lf 6510190609) (lf 6510190609)) (node (lf 1007709) (lf 855785094336987158) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 1035913683316555804) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 1026920777712959542) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913153249393488019486) (lf 1130511269750145062) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522845) (lf 855774095462613028) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 126450683002920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595545776) (lf 125357211287616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394310) (lf 7969624018563054534664) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 118759604600920) (lf 3244363) (lf 3244363))) (node (node (lf 15235113123) (lf 918828887755554860) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 15435874390) (lf 4899512329) (lf 4899512329)) (node (lf 1958118) (lf 8781623031379431981064) (lf 1958118) (lf 1958118)) (lf 3506557))) (node (node (node (lf 73735) (lf 8264961085922410414108) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 15033172020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14094467220) (lf 1130493676490096662) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 7010501423015074758682) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931262867980292) (lf 100059182432296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 8265060181606887161914) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 101166881923120) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411))) (node (node (lf 51129237020685) (lf 15301640232) (lf 51129237020685) (lf 51129237020685)) (node (lf 15235342531) (lf 13422477384) (lf 15235342531) (lf 15235342531)) (node (lf 7047258185) (lf 7010456377123196321800) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 8781695118660283990078) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565667) (lf 1116987273641672748) (lf 125905692565667) (lf 125905692565667)) (node (lf 972888033719779464) (lf 8486529217773582450784) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987)) (lf 136347495333895))) (node (node (node (lf 614411) (lf 105563585773596) (lf 614411) (lf 614411)) (node (lf 3288703017) (lf 7379562420672666271798) (lf 3288703017) (lf 3288703017)) (node (lf 15101272265) (lf 1130500273828397082) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 10805764245) (lf 100062672109608) (lf 10805764245) (lf 10805764245)) (node (lf 12685107373) (lf 125356808634426) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280612) (lf 138001461477438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 882806693846089776) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 94565113954348) (lf 4228128799) (lf 4228128799)) (node (lf 13758963909) (lf 1008918473160179788) (lf 13758963909) (lf 13758963909)) (node (lf 136355080093896) (lf 8560036922513145774088) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408231) (lf 1071984262045827166) (lf 3408231) (lf 3408231))) (node (node (lf 126456052375714) (lf 900819985864507444) (lf 126456052375714) (lf 126456052375714)) (node (lf 13691871426) (lf 16643981418) (lf 13691871426) (lf 13691871426)) (node (lf 8121147495) (lf 7010438369321756573716) (lf 8121147495) (lf 8121147495)) (lf 737287)))) (node (node (node (node (lf 1204357) (lf 1008892084880736284) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 918844280247222324) (lf 11611234467) (lf 11611234467)) (node (lf 778319) (lf 137997836861448) (lf 778319) (lf 778319)) (node (lf 136904835801273) (lf 6494001593950499291158) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9961593097067841011718) (lf 85769021243420) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11363716796102272647188) (lf 1026920777310191670) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869901) (lf 792723702625468452) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 828759099465662500) (lf 3211543) (lf 3211543))) (node (node (lf 972865490509791368) (lf 13422362664) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926222913568) (lf 1026926274868330560) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798918) (lf 1130522267282505802) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 1071961177267748926) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 15436677319) (lf 1117004865827848268) (lf 15436677319) (lf 15436677319)) (node (lf 892973) (lf 855758702299824136) (lf 892973) (lf 892973)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 864776894657495068) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511147) (lf 123151745466420) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 1130485979774369812) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 7305766419586253045782) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 94561490010152) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 136351656640566) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690018337) (lf 1130531060959739942) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 828759099599880230) (lf 3277089) (lf 3277089))) (node (node (lf 12483526811) (lf 125351037190184) (lf 12483526811) (lf 12483526811)) (node (lf 9445602263833815416992) (lf 136352327729216) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266164902) (lf 7305577260705321746440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 1071984267011932264) (lf 3211601) (lf 3211601))) (node (node (lf 55528894275619) (lf 918828889097732140) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028745) (lf 1035951066443415642) (lf 7047028745) (lf 7047028745)) (node (lf 909361) (lf 5903624713299868942348) (lf 909361) (lf 909361)) (lf 10469212171))) (node (node (node (lf 1122313) (lf 7379535384781250838556) (lf 1122313) (lf 1122313)) (node (lf 1450155) (lf 15301640244) (lf 1450155) (lf 1450155)) (node (lf 52232775720983) (lf 138001058545686) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 7305703371390492999706) (lf 3285391) (lf 3285391))) (node (node (lf 1286293) (lf 112155286732840) (lf 1286293) (lf 1286293)) (node (lf 34638576115739) (lf 112162668904506) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 1130511270421233712) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 8781505954281794551846) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397525) (lf 136347495776296) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 8412724213885960978504) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 6051252706886319079432) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162463) (lf 8560262135479863541828) (lf 3162463) (lf 3162463))) (node (node (lf 1026915284114751620) (lf 1008900881645305900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296242312) (lf 126458870415456) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023635) (lf 6493992581253686394892) (lf 2023635) (lf 2023635)) (lf 918834384642424843))) (node (node (node (lf 80999653353768227677749252) (lf 8486403079600620503068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477585) (lf 105565330604086) (lf 4362477585) (lf 4362477585)) (node (lf 1777865) (lf 1130512368456482842) (lf 1777865) (lf 1777865)) (node (lf 3195149) (lf 8781442900588476366880) (lf 3195149) (lf 3195149))) (node (node (lf 10805764233) (lf 1116994970222805032) (lf 10805764233) (lf 10805764233)) (node (lf 12684992669) (lf 136351925076026) (lf 12684992669) (lf 12684992669)) (node (lf 130307497681093) (lf 138003206307928) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391803) (lf 101166881685552) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 7527091331768779194412) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 1008918473160212556) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930564976683) (lf 828759097586614280) (lf 59930564976683) (lf 59930564976683)) (lf 3441003)) (node (node (lf 26940786663433) (lf 1008906378532012084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 16845283422) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 8560081965106489327636) (lf 7986798647) (lf 7986798647)) (lf 1117018059967332359))))) (node (node (node (node (node (lf 286725) (lf 868363) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 1008908577555300404) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 1130491476527284232) (lf 5167947789) (lf 5167947789)) (node (lf 136356019617974) (lf 693636812295585814) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 112711552835717) (lf 8265060165114212745244) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 900819988146356278) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 1130494776672829472) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 7969903254934091546656) (lf 3211535) (lf 3211535))) (node (node (lf 14564139159) (lf 1008911876090232872) (lf 14564139159) (lf 14564139159)) (node (lf 1432179870104240158) (lf 8412616123096857378880) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1062977070778040484) (lf 1130512370872401982) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277119) (lf 855780692532379696) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732817) (lf 8486322023603420708908) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412634141899923931268) (lf 13690945612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261609034) (lf 792708307516522504) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408241))) (node (node (node (lf 1597603) (lf 774704901304713244) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1117002666804314164) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130488178260787212) (lf 6375989319) (lf 6375989319)) (node (lf 1153058409375531192) (lf 828759098526138390) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 2214731785) (lf 1008892085552283676) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 100062672404534) (lf 34638307581975) (lf 34638307581975)) (node (lf 12839366271999406604316) (lf 1044925281758674980) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3162395) (lf 792723700679311396) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 1035940071326973992) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 105560230543424) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777095) (lf 138003205570648) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 1044942878038360132) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 900814489246040108) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 737366) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 7969885227341442498568) (lf 15906676909) (lf 15906676909)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 1008892084880834588) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 123151745499188) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1130500273425743892) (lf 1728659) (lf 1728659)) (node (lf 140754267504828) (lf 8781541974282720559126) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 14161207443) (lf 94563771711528) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7527172404258653405242) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600517664) (lf 1130511270018580522) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 1035951066443415592) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 8486421118188385828936) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 6272568599774962565128) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178841) (lf 8560181067388035842110) (lf 3178841) (lf 3178841))) (node (node (lf 55528894308389) (lf 1026915279752052780) (lf 55528894308389) (lf 55528894308389)) (node (lf 119310502125705) (lf 1117018059967332442) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007735) (lf 7010429357724455305228) (lf 1007735) (lf 1007735)) (lf 819749693805658123))) (node (node (node (lf 9740205152082650513412) (lf 7379562406379015110684) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564843) (lf 7527109351664846848054) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 137998776385558) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 8781541976481743814682) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 136347495333928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 102261695660090) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 1130522265537675312) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 1071947978162028582) (lf 3522861) (lf 3522861))) (node (node (lf 720662262378037388) (lf 864785690750517292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 1026930673317609544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 7969732104954111623176) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 972886377472131142) (lf 3514795) (lf 3514795))) (node (node (lf 10846928731713944436742) (lf 9150611975841031946284) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 58829979639883) (lf 9150621013826612281444) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 882806691430170636) (lf 1859795) (lf 1859795)) (lf 13690830855)))) (node (node (node (node (lf 155659) (lf 85765396955164) (lf 155659) (lf 155659)) (node (lf 10920940892388331929608) (lf 105558888153140) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 129756131049668) (lf 792708309462679560) (lf 129756131049668) (lf 129756131049668)) (node (lf 1693419988264583256) (lf 7969714098252183502870) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112161729912964) (lf 112160655638556) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550856883) (lf 8265060179407863906358) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 1130514567882424352) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8781695102167609573408) (lf 3326223) (lf 3326223))) (node (node (lf 14563844233) (lf 12885426216) (lf 14563844233) (lf 14563844233)) (node (lf 12819325111) (lf 918839882871832640) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 1130531062570352702) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 891809489551409200) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516225552) (lf 7527109346167288709164) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 9150593979034708475980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 909828288926007304) (lf 1941613) (lf 1941613)) (lf 3539313))) (node (node (node (lf 1409359877) (lf 774704903586414620) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1008918473160097844) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510190665) (lf 1130496974353940492) (lf 6510190665) (lf 6510190665)) (node (lf 1007675) (lf 7969786155846221561878) (lf 1007675) (lf 1007675))) (node (node (lf 270353) (lf 1026906484061798428) (lf 270353) (lf 270353)) (node (lf 11437512784544503578662) (lf 1008906379203444790) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756520526) (lf 101166210834470) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375389) (lf 972878685588357156) (lf 3375389) (lf 3375389))) (node (node (lf 85231410240267290920763402) (lf 6040502312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288670369) (lf 123158187999296) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 1071965575314260038) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 8486403088396713525292) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1035953265466703958) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960527) (lf 8560199052099731406856) (lf 7449960527) (lf 7449960527)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 7084369465202851627036) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1026943867054456884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497235140) (lf 1130534358286712852) (lf 14497235140) (lf 14497235140)) (node (lf 141303889002688) (lf 6493974574551758274586) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220629) (lf 94565113888808) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 109963645616186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181712544) (lf 138000118562858) (lf 17181712544) (lf 17181712544)) (node (lf 3408169) (lf 972878685722574886) (lf 3408169) (lf 3408169))) (node (node (lf 18143888187405) (lf 1035953265466703912) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1008916274136924232) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 7453160220494521352200) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342681) (lf 972881979425620030) (lf 3342681) (lf 3342681))) (node (node (lf 55528894275589) (lf 11543429164) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595131529) (lf 136347495776346) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007667) (lf 7969660049559096819724) (lf 1007667) (lf 1007667)) (lf 11543085067))) (node (node (node (lf 106507) (lf 8265006121918684200988) (lf 106507) (lf 106507)) (node (lf 1958079) (lf 8486340043499488362550) (lf 1958079) (lf 1958079)) (node (lf 1549291054346977352) (lf 1130493676758532122) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3178761) (lf 828753601639006240) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 1008906378532012072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224218816401005428890) (lf 123157785346106) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930162520101) (lf 1130531061630828592) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424565) (lf 7969849217236121141290) (lf 3424565) (lf 3424565))) (node (node (lf 846764701413179532) (lf 94564040212524) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13758931139) (lf 13422641224) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129425608) (lf 7305658325498614562824) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457381) (lf 1071965570348073030) (lf 3457381) (lf 3457381))) (node (node (lf 10847144912192639614982) (lf 11543593004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 136354743648356) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991349) (lf 7969849200743446724620) (lf 991349) (lf 991349)) (lf 704519)))) (node (node (node (node (lf 548883) (lf 918820090991149084) (lf 548883) (lf 548883)) (node (lf 10994520700901422022666) (lf 1035933474257109044) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 129756131000460) (lf 1130512367248523272) (lf 129756131000460) (lf 129756131000460)) (node (lf 141303956185305) (lf 6125057705276382412822) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 253969) (lf 10469687324) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 112162400469046) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 1130494776941264932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 7305658340891777351716) (lf 3277077) (lf 3277077))) (node (node (lf 14564139169) (lf 1026930672914726952) (lf 14564139169) (lf 14564139169)) (node (lf 175926223028272) (lf 918839884214009920) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 1130514570432561222) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 8781623053369664536624) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 864785692227010604) (lf 15101075617) (lf 15101075617)) (node (lf 13423403202) (lf 125358016593996) (lf 13423403202) (lf 13423403202)) (node (lf 7315742765) (lf 1071957875511640072) (lf 7315742765) (lf 7315742765)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 774704904928591900) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1117004865827602484) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 794697) (lf 972854493581082636) (lf 794697) (lf 794697)) (node (lf 893021) (lf 1044936278686892054) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913148743045081579550) (lf 1130512369261789222) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 7969885242734605287460) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 7114244136) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545760) (lf 1035933474525855808) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394278) (lf 630578720930889736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 1044953873154637912) (lf 3457357) (lf 3457357))) (node (node (lf 8338730055520019054755) (lf 918828888023990316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 868438) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976881) (lf 1044909887320735752) (lf 7449976881) (lf 7449976881)) (lf 3539325))) (node (node (node (lf 188423) (lf 8412535038512355262492) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 1035953265466703924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14497120404) (lf 1130494776001740822) (lf 14497120404) (lf 14497120404)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 1243008891726479364) (lf 102258474123304) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711688377) (lf 8412634134196832010298) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 138001058758704) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 7305766428382346068006) (lf 3195179) (lf 3195179))) (node (node (lf 10477894764999764770828) (lf 126450951569448) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 1008916274136957000) (lf 14161633475) (lf 14161633475)) (node (lf 7047258153) (lf 7305604282303086018568) (lf 7047258153) (lf 7047258153)) (node (lf 3473755) (lf 7969885260326791331908) (lf 3473755) (lf 3473755))) (node (node (lf 125905692565637) (lf 11543461932) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044945627757707400) (lf 1026943867457142880) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 111830139851395718072385586) (lf 6272568601973985820684) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136347495333899))) (node (node (node (lf 1155085) (lf 7527172387765978988572) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 7527136373262611120182) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 138001058578458) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 7969786161343779700768) (lf 3293449) (lf 3293449))) (node (node (lf 10134659209) (lf 12214255656) (lf 10134659209) (lf 10134659209)) (node (lf 12685107357) (lf 1035930175990972474) (lf 12685107357) (lf 12685107357)) (node (lf 107598678058756990325784612) (lf 138002266783818) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408183) (lf 891813893100847152) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 1116987273641361452) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 1026932871938097228) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080077512) (lf 828755799051681800) (lf 136355080077512) (lf 136355080077512)) (lf 3457383)) (node (node (lf 26940786663461) (lf 918834384642424884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1671371) (lf 137999850315814) (lf 1671371) (lf 1671371)) (node (lf 8121147479) (lf 6493992585651732906004) (lf 8121147479) (lf 8121147479)) (lf 737291)))) (node (node (node (node (lf 1335429) (lf 1026906483658653724) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 109956934729780) (lf 12550774955) (lf 12550774955)) (node (lf 909391) (lf 1130531058946473992) (lf 909391) (lf 909391)) (node (lf 1153058410315186392) (lf 828753600967917590) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1140957193) (lf 1116978477548650524) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 1035927976699150390) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869853) (lf 1130500274499485732) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 7231916400593078714404) (lf 3227927) (lf 3227927))) (node (node (lf 972878685320429716) (lf 112155958018088) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691421873) (lf 105560230510656) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118798886) (lf 138002266046538) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 891820490707484740) (lf 3260741) (lf 3260741))) (node (node (lf 2885984291) (lf 864785693569187884) (lf 2885984291) (lf 2885984291)) (node (lf 15436669122) (lf 13691076684) (lf 15436669122) (lf 15436669122)) (node (lf 7315693645) (lf 7305793433487435923464) (lf 7315693645) (lf 7315693645)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 900805692213329948) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 125351037157428) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 1130488178797658132) (lf 6107586627) (lf 6107586627)) (node (lf 2056381) (lf 7969849206241004863510) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 819749693805658152) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 7379562422871689527354) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338081) (lf 1130534359494672422) (lf 6510338081) (lf 6510338081)) (node (lf 3293473) (lf 7305703377987562766374) (lf 3293473) (lf 3293473))) (node (node (lf 102265051635858) (lf 7114276904) (lf 102265051635858) (lf 102265051635858)) (node (lf 1597507) (lf 918844280918343752) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 666607517949919240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 7305793463174249873470) (lf 3244369) (lf 3244369))) (node (node (lf 29140078370853) (lf 9150503889449974857772) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 123152416637018) (lf 119310502125765) (lf 119310502125765)) (node (lf 893033) (lf 6124985642184786214924) (lf 893033) (lf 893033)) (lf 125351036780551))) (node (node (node (lf 40134926016521) (lf 7527109337371195686940) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450151) (lf 15435874356) (lf 1450151) (lf 1450151)) (node (lf 48934106488855) (lf 1130507970141470742) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7969786158045244817434) (lf 3318163) (lf 3318163))) (node (node (lf 1220741) (lf 5771788328) (lf 1220741) (lf 1220741)) (node (lf 34638576050203) (lf 102260621885498) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024067) (lf 891809491497566256) (lf 6913024067) (lf 6913024067)) (node (lf 3375405) (lf 7969885243834116915238) (lf 3375405) (lf 3375405))) (node (node (lf 88521223397517) (lf 868392) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505150531) (lf 8486511190180933402696) (lf 55530505150531) (lf 55530505150531)) (node (lf 8121032777) (lf 6125057697579801018376) (lf 8121032777) (lf 8121032777)) (node (lf 3277151) (lf 1044942872669569092) (lf 3277151) (lf 3277151))) (node (node (lf 125355399856260) (lf 9150593961442522431532) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1117015860944126048) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 7453223273088327909388) (lf 2023603) (lf 2023603)) (lf 100062672109579))) (node (node (node (lf 81000833945388945089052676) (lf 900805694495195164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132547092496) (lf 7527172402059630149686) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2040025) (lf 1130514567479771162) (lf 2040025) (lf 2040025)) (node (lf 3244301) (lf 101165807943712) (lf 3244301) (lf 3244301))) (node (node (lf 12416458903) (lf 12482723880) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 12349038686) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 1044936280431722544) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 819749695953223724) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 1026932871938129996) (lf 15369609413) (lf 15369609413)) (node (lf 61030076801099) (lf 7010555456314998652936) (lf 61030076801099) (lf 61030076801099)) (lf 3457387)) (node (node (lf 57727649128487) (lf 1026920777309929524) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996997) (lf 1130480481410842632) (lf 5167996997) (lf 5167996997)) (node (lf 7986667575) (lf 1044936278552674324) (lf 7986667575) (lf 7986667575)) (lf 1117018059967332363))))) (node (node (node (node (node (lf 548869) (lf 16643981319) (lf 548869) (lf 548869)) (node (lf 57727649128457) (lf 12482723892) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241755149) (lf 1130493675550572552) (lf 6241755149) (lf 6241755149)) (node (lf 2039929) (lf 6493974572352735019030) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 8412634117704157593628) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 109963377180726) (lf 3959857203) (lf 3959857203)) (node (lf 52233044189211) (lf 1130496975696117792) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 909815091967901728) (lf 3244303) (lf 3244303))) (node (node (lf 10805747849) (lf 1026926274868150312) (lf 10805747849) (lf 10805747849)) (node (lf 1432179870104207390) (lf 8486403099391829803072) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1044961022799544484) (lf 1130514569895690302) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309887) (lf 8560145030894435418160) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293661) (lf 819749697295401004) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609002) (lf 8560081958509419560968) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441009))) (node (node (node (lf 106663500726404) (lf 6715389547731715719196) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131685) (lf 13422362676) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130491476795719692) (lf 7449731143) (lf 7449731143)) (node (lf 2056315) (lf 7010555464011580047382) (lf 2056315) (lf 2056315))) (node (node (lf 3288473609) (lf 9150593952646429409308) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 12214550582) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332690034775) (lf 1130534359360454692) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 8560081973902582349860) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 112157300195368) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744817) (lf 12885639232) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 1130534362850115672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 1071964475802632260) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 900814489514475564) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 1026943867054456918) (lf 5973286983) (lf 5973286983)) (node (lf 15906480301) (lf 891787499318853640) (lf 15906480301) (lf 15906480301)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 1026906483658752028) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 125351037190196) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564352197) (lf 1130507970007253012) (lf 14564352197) (lf 14564352197)) (node (lf 17249018081) (lf 8560262110191096102934) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 1008900880973791272) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 900822186095870010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181712600) (lf 1130512369530224682) (lf 17181712600) (lf 17181712600)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943))) (node (node (lf 51129505521691) (lf 123152416636968) (lf 51129505521691) (lf 51129505521691)) (node (lf 13356277955) (lf 918844282260521032) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 6493929528659879837704) (lf 8121032807) (lf 8121032807)) (node (lf 3227993) (lf 8781541996272953114686) (lf 3227993) (lf 3227993))) (node (node (lf 55528088969221) (lf 1035922479141011500) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595147913) (lf 15301640282) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947)) (lf 1026915279751708679))) (node (node (node (lf 9740205152083120300038) (lf 7527136358968959959068) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1958059) (lf 837769592289312822) (lf 1958059) (lf 1958059)) (node (lf 66526963769431) (lf 1130531059885998102) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 6493992592248802672672) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 426024) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150620029098) (lf 12482986042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007363) (lf 96764875751472) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 828759099868315690) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413228692) (lf 900814488306352172) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953940561512800755716) (lf 9150611991234194735176) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108608659657) (lf 8560027915313891016712) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375461) (lf 8560262136579375169606) (lf 3375461) (lf 3375461))) (node (node (lf 10847144904496058220550) (lf 125355869110316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829979607107) (lf 126459138850916) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 909828289194442764) (lf 1859763) (lf 1859763)) (lf 13690830859)))) (node (node (node (node (lf 286731) (lf 819740897712603164) (lf 286731) (lf 286731)) (node (lf 10920940892388331913224) (lf 105559156588596) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 112713499443340) (lf 1130500272620437512) (lf 112713499443340) (lf 112713499443340)) (node (lf 1693419988130267224) (lf 720658410059857942) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 918828892453707908) (lf 85767947468828) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1130522264463933472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 6494001601647080685604) (lf 3178773) (lf 3178773))) (node (node (lf 14564139157) (lf 918844280247222312) (lf 14564139157) (lf 14564139157)) (node (lf 105565935583414) (lf 918839883140268096) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029942616135) (lf 1130534361105285182) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 8781541988576371720240) (lf 3440961) (lf 3440961))) (node (node (lf 12953329821) (lf 837764094731173932) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893035) (lf 972878683709308936) (lf 893035) (lf 893035)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 774704903854850076) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 1026932871938015284) (lf 59926672416805) (lf 59926672416805)) (node (lf 630857) (lf 1130500272888872972) (lf 630857) (lf 630857)) (node (lf 2056379) (lf 792716004097916950) (lf 2056379) (lf 2056379))) (node (node (lf 401425) (lf 9150611967044938924060) (lf 401425) (lf 401425)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 138001058676774) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 101166076379172) (lf 3391773) (lf 3391773))) (node (node (lf 85232590831888008332066826) (lf 123151745466408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695665) (lf 1026926275271098432) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941383) (lf 5534653800828964536328) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 972888582535184458) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 900814490588217388) (lf 15235080355) (lf 15235080355)) (node (lf 5973286981) (lf 125351439925334) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 972852292611670024) (lf 7449927759) (lf 7449927759)) (lf 3441021))) (node (node (node (lf 13221666949) (lf 7527091322972686172188) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 123152416636980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14497235092) (lf 1130488178931875862) (lf 14497235092) (lf 14497235092)) (node (lf 3162371) (lf 7010483408616565243930) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465171) (lf 1116987273641295912) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 918836584336949306) (lf 12953526455) (lf 12953526455)) (node (lf 140752589619360) (lf 1130531061228175402) (lf 140752589619360) (lf 140752589619360)) (node (lf 3457321) (lf 101166210596902) (lf 3457321) (lf 3457321))) (node (node (lf 51129505521685) (lf 125351439925288) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624729795) (lf 1026930672914841672) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 7969669054559328321544) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 8781623061066245931070) (lf 3359067) (lf 3359067))) (node (node (lf 88253503491431971867082756) (lf 1008900880974168108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107668906121) (lf 868442) (lf 128107668906121) (lf 128107668906121)) (node (lf 811091) (lf 666609716973174796) (lf 811091) (lf 811091)) (lf 125351036878855))) (node (node (node (lf 221195) (lf 8412580074508629049372) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 837769593363054646) (lf 1450033) (lf 1450033)) (node (lf 1549304248486510664) (lf 1130494776270176282) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3211529) (lf 828759099197227040) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 1026920777309929512) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1026922976736215098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 55531981545509) (lf 1071953476190060592) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 8560172049193664806954) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 1008900880973856812) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 136352864600136) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 7969741112153366380552) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 972888576495386698) (lf 3539301) (lf 3539301))) (node (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 15435907174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 909804096851623948) (lf 958565) (lf 958565)) (lf 704523)))) (node (node (node (node (lf 548899) (lf 85767678656540) (lf 548899) (lf 548899)) (node (lf 10994736873683535806474) (lf 1116998268757737524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 647243) (lf 1130514566271811592) (lf 647243) (lf 647243)) (node (lf 141303956185273) (lf 6493992586751244533782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647185) (lf 1008892084881145884) (lf 647185) (lf 647185)) (node (lf 1387172460461703204) (lf 100061598629942) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584816600607743361050) (lf 1130496975964553252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326229) (lf 7969741127546529169444) (lf 3326229) (lf 3326229))) (node (node (lf 14564139145) (lf 1035937872303685672) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028256) (lf 112163071557696) (lf 175926223028256) (lf 175926223028256)) (node (lf 65428391780391) (lf 138001997611078) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178821) (lf 1044931877553291312) (lf 3178821) (lf 3178821))) (node (node (lf 123158188531868) (lf 864785692495446060) (lf 123158188531868) (lf 123158188531868)) (node (lf 126457260597442) (lf 1035940071595622476) (lf 126457260597442) (lf 126457260597442)) (node (lf 893029) (lf 7305766411889671651336) (lf 893029) (lf 893029)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 819740897712701468) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 13690830900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644405983100600336) (lf 137998105296908) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1711434936395595868) (lf 1071957876451164182) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5570207763) (lf 10469851164) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 972867685774458916) (lf 3211553) (lf 3211553))) (node (node (lf 102265051635858) (lf 704552) (lf 102265051635858) (lf 102265051635858)) (node (lf 9445602264933595480224) (lf 126456722931776) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8781695141208057757862) (lf 5534689829625983565832) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 1071975470918910040) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 16643981398) (lf 7047159881) (lf 7047159881)) (node (lf 909417) (lf 5534689831825006821388) (lf 909417) (lf 909417)) (lf 3383707))) (node (node (node (lf 319495) (lf 819740901202378780) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 125351439925300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106587159) (lf 1130496975025029142) (lf 48934106587159) (lf 48934106587159)) (node (lf 3252619) (lf 8781415875692177211418) (lf 3252619) (lf 3252619))) (node (node (lf 1220755) (lf 105557411659816) (lf 1220755) (lf 1220755)) (node (lf 136352328261814) (lf 918836585679126586) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806339) (lf 1130507971886301232) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 7969849215037097885734) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875817996) (lf 1117019159478976552) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235375299) (lf 109958277054536) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 7969687068957837836296) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 8560199085085080240196) (lf 3490139) (lf 3490139))) (node (node (lf 94569074278532) (lf 8412724198492798189612) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560262138234951729288) (lf 9150612004428334268512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2056439) (lf 828747003226963980) (lf 2056439) (lf 2056439)) (lf 425995))) (node (node (node (lf 24740957888517) (lf 900805693421453340) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737416572945) (lf 8265006136212335362102) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843417) (lf 1130507970409906202) (lf 1843417) (lf 1843417)) (node (lf 3326217) (lf 792721501656055840) (lf 3326217) (lf 3326217))) (node (node (lf 12416376981) (lf 102260621656104) (lf 12416376981) (lf 12416376981)) (node (lf 12953559213) (lf 126456320278586) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076771388835266596) (lf 118759604789336) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 909828291610361904) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 11543150636) (lf 2080595991) (lf 2080595991)) (node (lf 15369576645) (lf 112157300277324) (lf 15369576645) (lf 15369576645)) (node (lf 61030211084331) (lf 7969759126551875895304) (lf 61030211084331) (lf 61030211084331)) (lf 3359083)) (node (node (lf 22542605918217) (lf 100061329932340) (lf 22542605918217) (lf 22542605918217)) (node (lf 13691871426) (lf 138001460928574) (lf 13691871426) (lf 13691871426)) (node (lf 8121147447) (lf 828753600833699860) (lf 8121147447) (lf 8121147447)) (lf 15033171979)))) (node (node (node (node (lf 1597573) (lf 1035913683047612444) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 109957203165236) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1130534357481406472) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315186360) (lf 7305658333195195957270) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214731789) (lf 10469720092) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 12214517814) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 101166076616740) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7305703376888051138596) (lf 3277079) (lf 3277079))) (node (node (lf 972878684649324680) (lf 112156226453544) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691421857) (lf 12885606464) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777123) (lf 1130531063375659082) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293509) (lf 909834889216999492) (lf 3293509) (lf 3293509))) (node (node (lf 2886000675) (lf 9150449846254446313516) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 7969876220142187741192) (lf 7315693613) (lf 7315693613)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 918820090991247388) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 7114244148) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1130491477332590612) (lf 6107586579) (lf 6107586579)) (node (lf 2105581) (lf 855766398881218582) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 837764092583575592) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 864793389076840506) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321753) (lf 1130500274902138922) (lf 6510321753) (lf 6510321753)) (node (lf 3195173) (lf 7969786164642314584102) (lf 3195173) (lf 3195173))) (node (node (lf 12483518610) (lf 136347495645224) (lf 12483518610) (lf 12483518610)) (node (lf 4765294659) (lf 918844281186779208) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 5682272789415183171592) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 7969876249829001691198) (lf 3342673) (lf 3342673))) (node (node (lf 24741763391493) (lf 112161729380396) (lf 24741763391493) (lf 24741763391493)) (node (lf 128106595147973) (lf 1117015860944044122) (lf 128106595147973) (lf 128106595147973)) (node (lf 892977) (lf 6272559594774731063308) (lf 892977) (lf 892977)) (lf 7113867275))) (node (node (node (lf 9740061023700435124228) (lf 837755298638151708) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564849) (lf 136347495776308) (lf 1564849) (lf 1564849)) (node (lf 52232641372183) (lf 1130512368188047382) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 7969849208440028119066) (lf 3326211) (lf 3326211))) (node (node (lf 10537312389) (lf 6040223784) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909034) (lf 1008908577555529786) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181459523) (lf 1130512369932877872) (lf 7181459523) (lf 7181459523)) (node (lf 3391789) (lf 891803991993270310) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 16643981352) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1008916274808094792) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032745) (lf 6493992579054663139336) (lf 8121032745) (lf 8121032745)) (node (lf 3318163) (lf 8781695121958818873412) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642884) (lf 123156845821996) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081294923) (lf 15033253984) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056419) (lf 828753600296828940) (lf 2056419) (lf 2056419)) (lf 12482723851))) (node (node (node (lf 81000834017446539126980612) (lf 109961632350236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 900819986804178998) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930377) (lf 1130522264061280282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 1044936279357980704) (lf 3293453) (lf 3293453))) (node (node (lf 14563942551) (lf 918839882200645672) (lf 14563942551) (lf 14563942551)) (node (lf 35738356244535) (lf 900825484362317888) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307766132933) (lf 16845832286) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 1071957878195994672) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 819749696221659180) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 1035940071327088716) (lf 13758931077) (lf 13758931077)) (node (lf 61030076801067) (lf 7231916385199915925512) (lf 61030076801067) (lf 61030076801067)) (lf 3506539)) (node (node (lf 57727112241161) (lf 12214255668) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755211) (lf 1130484879457419272) (lf 6241755211) (lf 6241755211)) (node (lf 16712130791) (lf 7969849205141493235732) (lf 16712130791) (lf 16712130791)) (lf 15301640199))))))
set_option maxRecDepth 524288 in
private def p31465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79a82bd03d19114156211842720a733847df8cdea0a33efc68b504f98f63efc63e504d8172196a825c05f00060392824d0450135196e32d809aa08f1e5434e50458d3a410e3ca86868cb7196c344504182ee05ec6325039800e0e3a815c58118c1408e037807118e140760b09000a0331e9434c41c7815a32220e1c1c512ed06fe0df81c7038625c2807c055005e0294805c05f2013026c805866c9ff716ec15c4ff58c5e084c47e4fed856e0c3a37bc03f00d60f341e7844c85730ae412f8cf08deb02b4649465b8cb61a7c07242b985723fec31e863b04de0994128432380ae18bc04d827d0d0e0c4432b830f0d8e0a7c0f242b984d23fd415c8141205a320c81c8ffb047e334468086f519260c8c8088c69022a05dc80c8fed1a4d1bd681c8ffb048a33c437b8c1f047e334465e80571fea01c4112862f201e1bd418783112011401e81186c28def0ae40a0902d0dee320a7fac2b9028240b464190391ff609146788269197a07ec60f86f79a0204440858c930286313215cd0391ff609146789007183e407415c81fb0dee32f215cd0390572324c81e8c83203a0a7c8038c1f00a63fec11f8cd12056194434c86c3201a32f41608c691fea05dc072502ba03a40e47fd824519e2401c60f80a700a60ae464985e30bae19b402f902b005a3134084903f84d20b2281ec15d2059407615c8c930c5e4074187502b80a603cc02f802d1899401e15c8c9302223402215c56703b90ae681c8ffb048a33c480780ab04d232f402b842b183e401c14f8d010572045c6348d271fea039434c86510d6a062c25d8d28a00f09a465e805720723fec1228cf10156403c11f8cd100e218bc18783110312401c35a442ba0723fec11f8cd104d232f41228cf100e218bc37a830f062210aa37ad0391ff6091467881fb047e33440cf829f20561bd281dc7a50d8540e67fd825f0c7a18ec13282548e471e943915037883201640bd809b0d061a1c32886570e721c9c21b84a7071940d63d386849ff73fec68050338ca240c635a818aa05f062404d900b0d6940b6317813aa04f1944336805e9ff73fec1328cd100e218f4317826904be32f467882270452329c61c804901120504813830f06220c8c649842b183e075c08580211fde059a215c1fb0156403c02b81890d6a1ae432886570d0619c404d842b00cd409e1328cd11ff6097c6788227194e08a461c8049011209a465e819f053e0ae48138c68a057015c0f286c30ca219b4053900f2056000c02f50278092075c0108fef190605dc05c90272056042c60f502b80ae07ec07281e520531a7c3c086c8a04f320c05c817700ae18f462681670222307c01681fb014e4096072805f0d32408e3d2866ca0431adc80fc7a70d213fee4688ffb04d2097c65e8cf103ea0764653501d8646340280dc7b70f1d406680c8ff5816202e47fa501980aa18bc187829f04d203b465e86a1033e079480bc65d0d9540560888c1e8ef31eb43bc50138d96026c32e868a83bf18bc37341d983b200740ef50118c5e0ae4191830ea01f18bc0b7817119061b9c634500d833e079237ac6f518d11b9e060813e84fb09f404d86e720171e943415009815e09f437390078ca21a0c04d9005882e10647fe5003815a026a800c04701113ffe21284211ffb34647df8d209ff709a412f8cbd19e223440fd8c1f1a023fec03581171fe51e262e186678cce1e227fdc63b0bbe010c02285089ff30d1c1cc4ff7803e00940eb4ff59fde320a3d4c7a90c6d3fce2f08ff186ee11327f7c62f027d3fb622d8d288def0adc68046f585723402335c2d30c4119a633486f68cc70b8437c86fb0cd6198c37487970dea0a5c30581f905593f467e886f8835f06b40d785ea9fd711e47f4c5690c393f367e686f89fcf1e64375c7ad0dd53f961b9844c8ccb1e6c3328fe38e1e0c527f0c26f062911862fc838908c13f7e300864905a218827eec1ab004d1c2e335870a9fb70c5c1578fd98e161bce3db86f29faf126413c8fa49fab061c18b4fd38306036c0b34fd18f6e1ba27d7c2990f2718dc7d786ec8c1b17b4306474f8f261752356c74f0f6e1ab27e7c7b70e9d3f363db87969f97064c26747438f6e1d0a358c6b11f931e743764fc78b460df42064fc588ea191c30e4fc3887e193e1b080190e2e1e9432741a98352069c7dd4fc185d209947dd43f1869e0fc27dfc34f07f10ea66d483a91b493ef6323862485db18bc17982ec9f7718bc17647018f4a1c027dcc2f70c8936a61db83a71b513ede39485298f021a7a290c5210a5217aa7dac5971f6717bc27c8fb18c6e1dac7d7c79d0f5d06ae0d481ab0bd53eb62ff86228eb71e943ad4fab8c5e2be27d4c3cd00d53e9e60b848d18353e9631b83150f561eb43864fa385f619127d0c2f90c893e7e24d862b07c6164c7cec4911f3718dc3a78f998f6e1ea22c4c62b0b260f8c2c44f978bda182c2798f958f321da63d687689f2718ac24d85a11f2308c47c7c6370dc61e2c3d84f8d8bc23e2e2d386449f1318ac24d83e3092d3e1e24c84929f0b191c1698f83890618827c0c0c902713dfe2f685f70c193df62218445004d3dee316828b05fe0b7a7bcc4990c56129c21d849096332c64233846916052c6657f846b163129fe7bc8a7f08d62a627bcc46708d22a027bbc2750b3608c2304c5ed0c113dd621784351719) (ReplayFast.packedGroup 6 0x18bc7f650a18cc60c6a84bc62f0472088a7e8c053013a01ec0308c9d8ce219f2614c4990876129c2494c25894e2f6258ec07104291bee138831a8d9f298415486cf207a18bc57c86fb03be04ec58e89ed0c7a178c2eb86270c763f4417e82cd04c6097412a4b1d9fde006c010903d03be178c2eb82252162075c6148c9d04be097416646fb855225740db86cf207a1bec53081bd13d91bee31e86f98c761bb612c86d984b6095a367c13b0552016c36c82d3059e077c4ae862f15f22ce45308bf30be20a1c36786ed05320a5c0668201040a046c18d84630e26183c38a87a28ddb1b3c313895d02760aa402d86d90c5e2be41678b3914c20b4c5f982870be2077c31e863b0de21ba437687150f6e1e743d186f90e1e0b8c18d821104de081c138860f13da118c12a90a902351b3e313895d02760aa402d86d90c5e2be41678b3914c20b4c5f98b1d03be178c2eb86fb059a078414385f10bbe18ec1898c25052e1bbc3c586cf041214fc2b1855916da2fac1bb8502984b189c4ae813b0552016c36c862f15f229841698bf303be178c2eb86fb059a0a1c31e863b036e08140de89ed184a1edc37c82e3042241ce12e8250984b17c437487970532183c066846302352c761438fd105c2080485c46fb8c4e0bf415b8fd1040207dc12f8caa8db3077c85081188d331eb437d43218f021b62154c2a9187a0c840848c7486430aa461e8321184a300a190c95d02760aa461e832118d631cc0fd8c7518de0b3c08780f7056e313c63b869906262c72612c10b18e9132e31c84ca864330941908c250276178c2eb90c5184a0aa486a8c3c984b097c6124c7f868e0e52612c2a9187a04ec2f185d704ba0b1407b90bc8cff1b6c3af867e8d3331fc22d8c80855304ec14f895d019a31d41678c2501fa044408a8c4f180631fc02a802d055231dc85e817d212e1a643d2866d20e609746395073814e0ee403042a9856e097c1544c25a0e631cc31e80cd02ce22dc6128c9518da42fc12e813b18ea0b3c4ae8c6f217a07dc0808c02a17f319c839c0cd0bc2113c635813b18ea0b3c4ae8117180607ec63782b718ee0c4c59c4c95848a41ca633c25f18e52fd60ca84ce8cc71e6c38742a998de07ec639413ba1ae04ec5e785e1089e11dc5ef8bb5094e320209dc95d0cc6435c8618ab903be04ec31c863d217642fc17e8183066e3fbc00d825d18aa078c5f790cf18a629840fb81c503f230045f58c670ace01aa09dc6390c7a42ec85f82fd03060cdc19a82a5055209740c1863d0c5e04ec0b68bcf0bbe189c31d8bf505aa29848678bf3192a06f40e289ed17d6021c2828b9d0a7e126c2cc90e38c16438631b87990f5a1eaa86fc37d0a11437637790db8f161b3a863c42f16d9430e33190bb217e0bf431e86391572430c19b8c6b03be3144152825d1909430e33190bb217e18bc86390d7218631d286cc01b007e05b409e50d78c5e42b433190bb217e0bf431e863921ae0ccc0848336a1af198c17e90bb217e43546278ab90cc60a9412e8c6ea1ab18f431c80f721a703cc19a50d188ee113a331cfab0cc62ae2867c62f027e04ec31e8021003602f486781d6899712ec22d84cb1751433e122816ca19b3fec65547518f5a1d42865c5650a09198e145895d0c4e432c5f985ed0bee198c53050cb851629842f8895d0c4e0b8437c87b70dd2432c679826904be29846578cd503ea0a5a865c5df0c7617845308297053206dc0e280cd17d6141430d844ea19309e418a50c7831e04ea862c2cf058d1e6e3ce879a8d171a2c04d4c5d98ee077c62e50c38bc2045422750c18be20a1c14c50bb862242ec7d550bf8c5e42ec56050bd98de31dc2f185d70c5e313c16682a5217629ba190c32118e942ee55c82ff167142e618a870b8e161be285bd059216b14342d950b3850e0a5a858c62f044642be0108feea15b02f409f45438a863e5a854c62f215142ae317802b005a30c462390a9817a057c09e50a798e2160463e4fa79f4e300a852c42508424222851c2011929428605e8fee987f09b47fd4c25987e42846108143184942860a68145187930fe61f8c6b0292309a84cc11721313f462f88fd0a13f18bc16a82d3061d4276646817118c13f461438fd0a137045c2f090998216113a84bc0e5017202cc61e5091842e026c81a86d48da71e943694c29a12230a46164ff599923efc6634323833e0c8c7fa895ca12b1e543635093814e02845fe5091845a08a464b508f8d7219c63ca8670a11b305c7df8c14a0f7015c0fd907aa10f02ac8438c84a11705040c45089996e3efc65a40ed80aa026c82280eca10f029c0888c08a10b117c65c5083815e026a7e8c2971fa20b82840c7b70df141fe05580a7180941f62f882971fce182a614c227185141ee016805ea0f332dc28c8d14a0ef1e9c33d501b98de31f428c8fbf18f53e662ea86371f321e3a3b3c4f30baa406c3b350758b562f3a839c049011141c63d386d4a087410c363506f83260cea836c05720b141ae0b78145013601f4834c6830f4a19e2833c03f011141963178af6a07303d40b346618846109c68a465d8e5a026c330868c8ca31b0c36586510cba19b439590388caf195c831c6870135418604d86830d0e194432b866d0e4e40e681c8062a0bf026c1c7868720bb1e54393505b80ae016465a50119922404467f5059833e)) (q (ReplayFast.packedGroup 6 0x1c9c20c81a30bae0e1c2ef853d17f6447c34287a70e620eac037862f1a52348465e82db08b20fa428982dd1a4e0ff46958ac70792344a5fdc38b17950fbe20c82610d0e1e5439386850f4e1cc434187a50cda068c5fd83ef07f20cf483a911e87df0eac20c8387034601bc382911f20f216ac1f74bfb8c7213340d1862f1a52324c16d84bd20a11c1602991128caf0e1c1c68391067a0d141fc90791a4116d629e857d8a322f2a28bc0530a2d15de04d904501cd145e0308007071914562dd8cde891f07ec4ac4489876610da243c0530a1a404c0fd81ff21d50b6e34187a50cda33441318cbd21ca329a153c2a520490a861338cc68347344424381a31f7e345c24480a90542342c153904102de4042153cd2905b6109c0378053033e097c28c82a720250a86054806f02f234a415085bb19d10a867df82a11a52345c213805301361a0c3d2866d0d0e1e54393825d1a52345c213805319721464889838e891334442438d2903463efc68b842700de33341318cb90a3202a41328d0b02f2098c65c82a11f7e345c12d9061054f07ec67442a19f7e0eac68b41a39a22121c6948d1d0346029c674825f1a16096c15041a39a22121c6948d1d0346342c1328ccd0b020a9c16dc26919710a9e243825f19d207ec4ae41a39a22121c69481a304c60a868868ccc834734442438d29084601bc0bc805301361a143d386d51972068c666858105ba067c10c41a3890e32e46888d29084601bc0bc805301361a243c087050912123c5fd862704b633a40fd85b503460c247d582a7054215f47cc41a38b6a01bc0bc82db0346145c28a8f98890f40dc68884870aee195c68790cd04d243fe2dd8cd6a19b09742bb465782f601bc16e80a904ba3ffc029809b0cae1a0c34387a50f2a1ce4393862f15f23efc7ff80530b5616ec66f83ab223e0e4419e84a721fe0fda32bcfff00a6026c34487810e0a18bc678830504f223f22bbc0a91a22121c81b91251a1e0fe41a4833d1f7e3ffc0bd806f00a6026c34387950e4e15dc12f91290cae146486645779a22343c0299103196215dc68151259f7e3ffc0bd806f00a60b7489291278152026a892c5d70bbe14f40bd862f224e1a243c087050bae177c29e9125197944a66828cb50646337a892c62f15ee0c240f188fc9a1f0ae46875037890e0fd41fc83fb067a44941319036a24b121c1fc80250c5e44b412d8223015234442eb84871f7e177c29e83f906920fd47ff817b00de014c04d86830f4a19b4897863b0c5e10540439129224944be0298cbd1a3233c468981fb00620e94031512d890e0fe419e83f507f640de81b9100a25716ec65f5129824e449e57c85ab15ed449645b85ab1169448e07e82c48347026c34387950d8e404c0f581a3054e16d47cc51199a42177c2eb862f2249121e688848d1ffe05ec03780530152026c34487810e0a448c66484871a0e09a412f8cb719c20c8e0fd8322890f1234690848704ba4462243c48d090e3482892c53d20f22bda891cd2104b644662dd8ce0891718e431784cd09163232243c17b090d344688c91231f7e0fe468b83491a2200c41d2806f00a602a420c826104d609b46748cb91a1607ec0bc9116a247446468e806f00a602a420b826104d609b41338ce91972342c66681fb033e05e488e4cb3882e014c1a28cb2a23f014c659c3ab071d195e02984250cae32ca617c0a7013a30ba659c0530e4e1b1c1c783a51966336c0cf81fb03cd44661358261091a05ec0379119223e3efc1fa83f907f60cf485a9122a22f445c04d512382f601bc02980a9083640dc65a8cdf033e44860fd9012a23f014c6708cb70152106c0cf81fb223b42d4809511984ce123488c511b8006018288ccff5091a44641338cc8a2330fd41fc83fb067a40de03780a9075640da88bc6870ce2018a88acd2908be31a2889c00700c12fe634487810eba2fe464351118c5e443e16e8ae68d1b1a3404d510d85ba18bc87a510b98ca123463051099a5212347fe510798d2108c6305105873e0e52881cd051a163efc2468d06a2033fd42468ccc896b18bc57382dd18ae333422f84b497f32fe466650ff87f610da87ec05301cd43ee36790a7a14e320a87cc58107dd43de338873ca1eb160457c43e785ba005400b813307ce0862830c05320c143ce16e8ac2a1e309cc13a890c8cc3198468c841f1a4143be341809aa1db408c638819f2025413e2108425209d43ae676852519bd414616e8ae2a097414468e4bf9897a12c22bbc5192095122e25e8aec890f189c31782dd15ce0c2457c848d0916121c2bf8577196e2fe415382a11f31404e80981e68f231eb43c885d4a1d318bc55382ff15cd439e25e818ca1cb014c0fb802f00bd425e8048066994f334484b8ca68fd318e40388073190e3fd422f84cd097a1fa2620c02b005a30ac8548c40a0970e941c7502580a619d43af86cb03ca004c00290248ceb014c33a86a120953ffe2148ffea087410c0f550d78f021c12802ccd7054a31622d8c1710c5e04fc058819f00e2039434f87810d121b2404d81ed0b62098480250bba1762b0281ac019013640d432946db8ebe1b6a86ad0d51905425e0d39096a1ab0b74668471b8f2a1c6a862c1a704a91cb6384872c8d571c1c3af86aaa0d341a404d50c3809208fc85fc1a703ad42f6342809aa17332fc16e8cd69fdb) (ReplayFast.packedGroup 6 0x4cc63e8c6f0266099c638819f00e631cc053865d1902413c66246c984d61b240ef8ff507de30bc1338c3b19c2409665b8c6103f60a9a7fac1330cb930be05280a720ae30ba61dc345083e01cc317813f0162077c029809b0d061a1434387a50f4e1e5433686530d3a1b1c6818c3b188b315484280e6987718bc09f80bd0162077c029819f003200b46228c3b03f60a948064d038c5e04fc05e8cbf188641ec65446c9826631f413583ef026631cc0998c6f03f6099c638819f083e01cc05380530cba44721f7c1330d9e18bc13083ef18ee343c09f80230d921604393c3f91a0d1b2668183ef84ba04cc31783ef0d923efc1fc8c7b004604fa364c3ef04c21c9c12d862f027e02c40ef81330d9e014c32e857d18723fd465b8c61033e0a94072869f0f021b242d581ec987318bc09f80b103be04cc367805300e6108c2c08ca918ae0a94072869f0f021a2404d80a5013a321c81e8c2c8afb04cc32e862f027e02c40ef805319a234a47d580711ffe1a7c3c086890afa026a393c25b1ff916c615285b087df175c13085df070e14f409980530cba0fbc1ee83f900460cf41a48fef18f2320c80d83a5084e0e3c40187270f2a1a1c89347318c5e04fc05881df026619746349115197a0a94076857d814a027461c43ef84c20e1c33081330cba1b3c02985e30bae18bc054857d03be04fc16680b104b62f24398807101361a1c3ca87270d3a0fbc7d5845f205515f605483870cc204cc6418c6f18fa14642be4ffd826643ea5e4c5d70bbe0e1c29e8bfb17913eae0298c69196632f2689c17d18d23184676c58118ad32ce15280e49873324c81e8c388e630e1c2eb85df0a7a34a465c8c650a321cc25fdccd10a3232a25e4cca918ae1cc61528ab68e0b1c8c336465d82fa060463281df190115f602980730cba32ca099c0a9026514566588d0f0bbe175c29e8d050a322f22258c7150e260c6a1f3c481098d0b6e670842119d10a868748b2683474154678413397f604cc15082b90b7615f416d8133054209a415c851500de014c65581a3013605ec67441a38d0a1e9c39881a304ca32fa0d1cfbf19c2068c037858121f20fb449e834103fe10bc66d8ced077e2d5a150c2a10b7604cc258826300de014c0d1857d054241040bc809b0d0a1e9c39886d50d4e1a0c3d2866d024a0f9a258cca702660a8482082a10b7604cc037805301361a0c3d2866d0afa0a842588ffd197a07ec3828063073e0ecc63f8d128e0b01bc029809b0d0a1e9c39886a7034600a40038003000a00ac1f4812f0e0a30e41fd8141044a023a382c06f00a6026c34387950d8e068c0fd827d03ca0a7c87443e79ffa334486a83e7206e10bc1f444b18b763462150c2db0afa335c66f8fbf19c233a40bc806f00a6026c34487810eba1a143d387310d061e9433681a3096210d4218870507d104ce136826b194e15f416d806f026632c41338fab198504ce03780530afa409404d86850f4e1cc436a86a70d061e9433682db034616cc15082dd206e04cc00a8013085e121c1f49088854315f481285b304ce0a8482185250776333a812c2db00de335c0bc826704d632fc6558fab833e331624385b28afb0b6c0d185df0bae0e1c6628fab04d20ae429e85bb0afa32aa7d5cca7198a409413181a305b63eaa812c2db198a068c0378053204a026c0bc9045a1fe343a812c3ab0d061e9433690250b76014c8228cbca04b0e1c2eb85df0a7a32ac2be8cf0998b09b41358ca7075601bc029902501361a0c34287a50f4e19b435386d5198a40dc16e8cb1208b07ec0334cc580de014c16d809b0d0a1e9c35386830f4a19b410881a321723312812d0250756099c821c06f195207ec85a8d16a04b0b6c1338cbe9f5740941d5806f00a6026c34186850f4a1e9c33686a70daa3eac81b82dd208316ec6875037834601bc02981330006004c03182730429409631790b915cd4046674845f18b13eae8958cd09a4f026c32b868485b7097416d4d0d8c5e2b9a665c45f01cd329e0bc817b1a1512d625e84b497f710645fd42db84be0b6a650d043013516d66878cb10bbe175c1c385b48caf1e9c39843ef80a60eac32b42db834601bc02982db17f60fbc6858cb11a0a05ec7df8d0704c2343c04d86830d0a1e943d3866d0d4e1cc4686833d220a32825fdc41b082e412a1f7c2db03460984693806f02f2014c04d81a30c5e0fbc5fd910f0d121e043ae86850f4e1cc40bc81a300de329a5fdc39f067a0e521f7c6850f4e1a9c34187a50cda05e40d1806f00a60fbc5fd82dd198b446c0994bfb8d121e043ae86850f4e1cc40bc81a300de2fec2588b590972096c7fa8ccb07d20ef41fe8cc49a4f177c2eb8d190a7a41d45e54d1780a6026c34187a50cda018c00290129a230ffc7cc4d0da1f2340e12d8cc299433efc68381a300de014c31d833d000e00541a08063025e340c0ff81f70282343465083bf0a02014464a84110709329e5fd84b1085a0fa412d8ff497f7096c66644b5899a2f021f7c6830f4a19b438242db8346177c2eb838704c214f416d8cb10afa343a16dc261075610640d1806f00a6178c2eb817901361a1c34487950f021c9c3ae865707de0b6c1fc802304b612d489180f085b71a1c3ca87270d0a1e9c39885d7070e177c29e8419034601bc5fd911f05b641e428c90f904b632a216dc6870f2a))) (q (q (ReplayFast.packedGroup 6 0x26c34287a70d4e1b5410a82250452089c5fe8c0700921b3c80e8bff011202d40a0812c8d9f0b743674a6d822233ca3f5c58121751c9e24084ce828b18bc61b8c91028a100442e46cf8c721334014862f1f4e306c60284bd15c51b0e0fc90128267096c09946958b562ae233ac3c700d514562008b84891741a403f41338266329c32e8c76826700a409982610552122c28a86751826341c687858119e604441c391030d8519d62f185d7059a18bc16e8675196e31841528a708ceb0b742f185d7059a18bc33a869515ca1cc42c082a519791a5633a848d22160a9465c467585ba18bc5338a6f0b6b12342c08d288a2b122c13082a90b6a341c68785810a2a123468545b58bae09842ef853d09160aa42f18133059a18bc16e85b5196e31846909079054a29b22dac48b04c21a54154448b84c20aa42f185d702660b346618ca918ae0a94245838722022a9a245c5df0bae331c29e8bfb156d04ce0998261055219d407d813304c20aa42da83870916341c8818d0f0b021b0e6858c8b0c72133425e8bbc89170e1c15482dd0d864434245904a8d870e1c88491108b6b19d407d85d70bbe14f433a863d0c5e1b0c6838cb11a0a343c2da85190b022bd4093903911651b0e16e91190d2b0b7431790f507de34a2154d0a7055119d6014862f1826305c60f82dd0b023e9c5724487815a32321f7c2dd091a343216dc0ad191509f601480ad180904ce0148c0b01f633241308cd1084632a402b8c712046321c8018cd1084633342468bf8805300a4134862f0cea15f4014813304fa0994638427d85b604cc6398c6f03f619d47df8c7b07ba09f404c80950052014c1f782b92036121c82c46758052099416d802902661b3c1f78c3f0d910c8e3c0869484fb00a40548269064618bc2be832305b63efc014813300a631bc63d8c7303f609f415c84270a3209948764323805209a41914661831e0cea191c0290646198412f8c2e8cc3029c014813318cd0c8e191802902661b3c1f785ad05710fbe1368028864700a4132832300e201cc664432382661b3c16d802907de099413686c90572014c04d86830f4a19b46818581064632da1f7c02904ca09b47fe42db84be00a6099862f005231dc09f80230e4e04cc01486cf05b632c41318cc30b0209ac68742db80e604cc0148c5d18ee18bc09f80bd188e40b40a083ef185e42ac66b907b0cde1e9c33d82db02e2322c81e8c31080201f216dc3ef0052335c0998c770c5e04fc05e8c47185e41ec33687a50d0601cc029809b0842342a014c3ef00520b6c135862f0afa04cc64185bb18e50b6e099865d07de00a47df83dd02660b6c8298c7b196a029c0ef81fb0ce90b6e1f780290c5e0b6c2bec13f091f008c1fc42db84fa0f740998053190631cc637901b084e029c0fd83f9069231e41d28d170ca2003c0f3427d9f7e04cc029826707f2008c1a48fef18f231cc63d8c6f18e200c41d280a703f6018c33687a50d8642da014c1330d9e0b6c01482631ffa077c68982db0052098c7fe862f027e02f401183ef185e123c029827d1a2a3124664802d00e215f404d8fff1a3915f602986830f4a19b42be427d85b600a41318ffd0c5e04fc05e802307de30bc09986cf0d92123c029807304fa026c21084231a5109f609986cf04c6014c34187a50cda09f42c08cc7188600b42bed10500c109f634187a50cda014c6268d19005a017c0308207073e34ac2958398805304cc32e83ef05b6123c0148c2f03be09f4812905284fb0b6c1f7848f0052077c2f185d7059a15f420b90b1044a01cc317813f016240b40a08c2f03be014c04d86830d0e1e943ca86790cda1a747d5866104fa310403d8c2b00be08fc851427d80e6014c04d86870f2a1b1c34187a50cf2089409986cf03f609f42d590e9202607ac1f1800503360a9403f8c53047e308a330c05318b232cc655457d987215f2014c13319063ff46398c7d18f631bc03984230cba07ec05381330d9e014c04d86830f4a19b40148c4f054a16ac650402983f6029c0998029017641ec61e40298266014c872805f18da00a401881a7004e0d1c63c448f85b60fbc09986cf091e098c7fe81df185e344c33046cb86260622330cffd0c5e04fc05881df070e198409986cf00a61b2c039809b0d0e1e5434e87310fd6160488a80e68fd7014c6658ccc8e6333b463446cb80a633246308d1d00e2117c2bb46c999c232fc2c08cf0891f3fd416d83ef091e077c617862f027e02c41c3866100a61fac04d86870f2a1a7462282db07de123c0ef87eb0c5e04fc05885e30bae0b3461783870cc21b2436590b1044a1cc23f5c5d7070e177c29e80731a42318468e907908be1faa398c1fb070e175c2ef853d00a61cc413e851920ca0bfc65046cb99c2401462c901100e603b2364c48f03be30bc1c3866100a630ec5e4857d19c201c40cf90792241123e1c385d70bbe14f40998c8318de1464099848f18e5121e1d5865085b709ac7fa83ef0d923314617862f027e099c011805305b632ac6548cb5188232e4038839d214a149404d8cbb0d06081c81342db87de1b2466281df185e18bc09f826700460b6c0fd902b0cea0e7424382a718c119d61538c5e890f067c03880530a1a121c82c84210d9631943af82a50ce90b6e1f78ce119be01cc16d839ca0570a9c62b42db997e0b6c0cf8486998b) (ReplayFast.packedGroup 6 0xa46078c0121262ff45ff805502fa00cc0c4807b0cf61e9c3428214831300a411282292162302a04dc0290136304c08b8d090262049462e8c8b0266335c683817100aa40b40a082a8813704cc09880290136305c6708c8d021602ac18981171a36077c6308c4901660154646909d205a05040c486b90f2a1a74073845b1a39026e09982a10262026c08b81310266115c0be80550c5e04fc0588417090e12d4073869f0f021a240e344b5991e116c6484487826240b40a0845702fa0154039848701560c4c81744878266098c672826b0d92132c674445780e604cc31c863d066e04c40ef8c5118b20c4c22b848704d6441a22bc2630fc209ac398409b83be00a4607907f180230140be83130052077c600805500e640b40a081890d761e04344809b0842306a150c0290542426c60942a9815601cc10a84c320661a0a150c0290bc20a8484c8c16854304c409981df0bc6175c16686390c7a0cdc150812502760f9422b811703be0aa4039848702fa071c0ef82a90c5e40b409f8141016212d20e3c073038d12d60be86830d0e1e943ca86b50d3a03941528cab190a421c365448783be314462c817301560c4c04d86830f4a1ad40c68c630976319222bc2a1024a04ec1f2807303be0aa4014862f1812303c83f8c01180a0a940be831301361a0c34387a50f2a1ad434e82a317fe02f4845813c854702cc072413384ba096c098813303be178c2eb82cd005212d4317813f016240b481e81250276077c151818f05b60984154863b0822121c6648d2118c230cc038817d01ca10740519048865b1b3c15042db8b6a316a155c02918210a8e1968111054200a431d8c09182e300415283e308222a52099c1310266341c12d8029182616c4035839f00e6322c0928c5d02e232c40ef82a90bc6175c166813b198615ec2c182db082e026c34186870f4a1e5439c869d19e6105c0b8802918262fdc313810b022e311c68480b309860394073843705460aac22b8d1086b31b54150433599821604680413384b604c40ef85e30bae0b340998261024a04ec31e863906b20cd432e86748b6301042d8467583be18f431d828104ae42a401f811d00d61214361465d8c5e42b456045b18c7a18bc86c448785421cc41f187eb15290d6609981170216077c15481250276178c2ef85d70c7218ec2f090cf036a2afc01f806b15860b5c30e8675079a0d6420680270cba02c437a8cb7191a332424385b118c11bd6150873114da0f8c37a8a950b020a946544ac38216077c16a86c2957f18f455f46c3855200fc5618af5196e427466484871a42328c68f819f00e2107428886c295eb0aa40398731082e05f457a8581189a1bd40598a6c95eb05f46548c8719a2325c66782a5015a14440fc8ca0958701ac2ef85d70c7619d41e6853d0a1215ba560c63d0502091455fc16d205929b615480730e62105c04d86870f2a1a7407287eb854a32a42c08cbc8dab0f8c62d85b515291b3e1f18a948b6b0a9465743ef838a3e5a154c05500ae3152099c125027600a460b8261183e160412d8c0a826304cc098826304d60aa2099c13319e604cc36a83ee896b29b46094133896a0fbc09885e30bae1fac099811101f60b1c13585b51a0104ce1f787eb02661b3a4c7c3c50a651fae099813104d600a460785bb183d16d63f58cf4896b04c41f7802904c6302c0888cc087df0fbc098813304d641121f7c6390c7a04cc19b813104c618bc1f78ce1191a332418990f287df04c409986390c7a0cdc13184b515ea0fbc16e8ce919220c4c2da44b584d604c2099c25d026304cc0988c75005204446014133826604c463b8c6f18e631ac0558c7d00e605cc02b8c81209e026c34187a50d6a0c4c6408c6b0156439a098c131096a33cc36ac0290222304a25ac131096a341a266c04300d512d66458d0b091a18e425a4131826204cc26686d50b76263c66a47eb8c5e0b743f546d58daa34024c7c0290222303a36ac029202916d63178abf0b6a2b02266c1330262133467085bb1a41145635a8188899b04cc28a8133026218e431e8337099a1b542dd8c928dab0c4c2dd898f1a51145631c863d066e00a46078ce90bc6175c28a413184ce04cc0148131182e1b540888cf48dab332416e8ce10c7a18e419b8c8d062618bc56146cf8c7a18e408883328d4f1a2404d4515891a2f24150814582020b32098c1330d9e04c40a28111195d05160988ca905ba04cc655863d0c7218bc19b8c8506262afc2468cb8826304cc36781450261085620b9082828b015c0bc81450a2a0b740cf8bf9082e01bc67480af01361a143d386a70daa08541129067203a050462580b5025914565fc8ccc828b18f431d82550822051416e8515186e2fe62468111179318f42f185d70c720b1419982a08a2b18bc200898d15a208a42468ce8828b30b4666848d0a2904c609986cf0c7a18e419b814500ae05e40378af505ba067c0e386850f4e1a9c36a8215044a419c5e48141026204b405c910a838f105c04d80af038d2f2631e903920cd2bd631c84cd197e321c6668313131f123425e8b20828b18e431e8133066e18ec20881690c7a18ec12a86390c5e133457a82dd028a123442f8ad115c62afc4c78079030e309a57ac639099a32fc6168c87199a100418984bd16211b3e0bc806f005230246058c0f00ae02bc20b82dd033e)) (q (ReplayFast.packedGroup 6 0x32a63838676994f390c72285111c3d306e015840100f919fe24683e887db08a403d867f1639002e21185810146100403e86790da61c541f583ed0016005c60d81290431328e3a686ca994300ec06a4c9d9aa216046a6457780aa15da64bc0510a020772649c051004d32462738c8f8c0617aa646c5090b4616940474c8b818203c2643c171209203aa642c2fd04220b9a640cfc90e1d31e6185828d05cd31de043816c98eb31b4472855514b131b62af855111c531ae26984f28ecf134c3b34c698c921912633c37308a931962268c638bca140a630c34f072d317e2f886c698bb0a14378829698b712642624c2b8b2230aa62ac63500da01c46204c5386ee1152628c6c70e82162a627c35b08993136367873a98971e643064c4981be114a623c4e509c6009a622c663062d310e06d844e988309d41194c3d85e6191261dc7410d8d30e631b85c50c1930de3d4828721020b8a618c2f10c8930be8708608985b0a1c1714c2b80e601c460e4c298f361dea613d0e10c19308e0c38156983f1a943a9879b0c19307626a858a983701cc211872e9833006c0eb4c17868e0ef41ca4c158096022a609c2dd0611304602681dc981f30440bb8c0e98233044701817f1cc130460be817903023812607c17b02f238fa382c38f0e0a018a605c03300aa027c60582a3203219e2605c14d00f5302601883a5071e301e382806081a700e40694c05807e022a601c0c1026d30062d3841297ff120426446b780f61adc0c54bfd808a3ea25fdc043079e01aa297c41b08323d82296c52d0a5e17aa1a9c35306a217aa5fcd00703cd2fde0cd90e5200e0792069c1bd01a52f261df839695eb106c397432b86561912561c02b076610140308ac1993a01f255fc4990cbd04b616e8179025929b61468fba931f0cfc1c640bb817603c235bd0770d6d1fae098812e85bf0a1c16f47e1880a01f23dbc2970dd61c3418a47b58986062a3d9c0e7205207b2125c24d049619123d8c02507091ebe36783fb06c51eb639790308eeb1dd40c547ab864619623d3c34707391e96286839c8f3b17543744795867e0e3a129c7130c6d093e1298643049d1e3e2cb86c88f171ce421b47819f6213da3bac7750d710b2e03d82cb0cf91df633880668eef19f43bac69301a90d3631b8713062d0d2e1a6834b0bd50b2e338805e8553052405a82a885870b0c2ee82ca891701b4245477180ae404a3b6c09f20d510f621e8fc28ca30164328476b82e2403a244c0a909111d960368fd0875314fc1d447638c5e3f02151c17105451d860b890fc8ebf106488f475d877236a2031c05300c5017e029805e80cb014c032406180a60182033c05300cd162e314858a8b0f18a42c345858c52161224ac62b09291246315849089eb17bc27a44f78bde13da096c06f0259079602b81e480ff01b403f421780e2085a097c06f025d0e3e02c838e80f701b403d43eb80e60faa1c6c05907190e4602c839083d3015c0f441ed80ae07b20f3c05703cd07ae02b81ea81cf015407340e980aa03a2075c05501d5039602a80e487d301cc1f443ed80e60fb203ec06d00f90a6e2f8829a853317c414c429d8be20a7214bc5f1052d086603882188c1717b430542df8c5a0b7a24bc62b092d124e31584928eb318ac7c342e38c5a0b8a170c62d05c1183e2f6860e89f317bc27c44f18bde13c2279c5ef09e51d3e3ce874e8eaf1e743b546c98f5a1b2236fc7ad0dbd1abe3d686ae8cab1e5432a47478f2a1d1a349c7950d251cbe3d290ee8e2b1e9439747138e2a1c4a37fc7150dfd1bc638a86f08dcb1c5437246d18e2a1b42359c7150d651d363b287628e931d943ab47378eca1cda3a0c78b0ef91cfe3c587748e6b1e2c39a47318f161db22eac7b70ba91c863db87768e331edc3b847098e121d82383c7090e991c0e384873e8deb1c2439044418f021102371c7810eb91b563c087488d771e0435d46538f4e194a367c7a70e311afe3d386be8c6f1ed431b46cb8f6618da364c7ab0c6d1b1e3d886368cbf1ebc31b45d58f1e1752252c759094911063a084408033197c00c46598cb2006232ac6550031194e32980188d87015c80646a98be242ca352c62b18511a7e2ff8fea8d3b01447d442e98c5e0ba2177c62f05dd0bae31782ea85cf18bc173413387ba04ca014c02921191a461a783948d1300a460f46878052306a342c02918311a0e0148c168cf700a460a46758052303a32ec029181516d60148c088b6300a4603457b80523012265c029180112d60148bfc890f00a460144578052304a1acc02918390ce633787a70d22035219ac6ef06631e2c371432d8b4e0942154c07102f20b74154812c86430bdc7c542db8b4e1032154c21906421aa2150c75f0e0d085636387950e05071e19c8641066104ce12f809a82631e94352409b813633d4098809b19e504c609881df013604942f185d7058e04ec099826304d60cd2099c131024a178c2eb81df01360b1c09d8639026618f419981c7207a18ec16d84110659071e04d8cf3026204cc04d82ab038e04942f185d703be0b1c09d86390c7a0ccc1ac8fef0b62077c2ef85d7004202f40f9811d04d601ac1e7898e838f04c42d8809b03be18ec317813f017a047403583cb0819062603680a1045a00d403d409b826604c4014809b0222305c6098073205a056c0a0903d03be) (q (ReplayFast.packedGroup 6 0x17c466551378eaa125a89ac3751a3d44ce1639131818204e2897d0370c1d44b62a885c2a2571e6430551298aa243fa893c6c90cbe1e647e490550c1531462e78c508a6715942708532a24b134c2a0859719a942162b290848a6717fc29951239f920a723aec53b0f310ea61d4875ca243320418d43ef8ab20fba331c31b0cc6182a65eccbd1b1d447e2c88b28a23b007c0ee47058e0a048288dc5511f2d094e1298318a2330e2428d51158c12444e2fa8a42a22314f429a85690729443e21a8b6ca21b0dd4284510b80a21052829d0531efd31166228f7ea2130e04883c1d50a1144167e4829898a318a462851038f321822358c6b1053930de3168c36a203165c5f450ffa1c2183a87ac5f713fd42363148a60a037119c6134e858b2e163c52b4e438a82406a35bc09f0d6d145e054851687db02841f64d298b2e3a12674c0a50315330620d8cc0996f165c674407f806a01fa641c05721191f8605187e09587028c561476580561d9215ac1ad05690fa620b83e898fb164465b4c7b85aa34a2638c58f1c8531ae2a08c6a854701541514c6f80de01cc63e8fbf18f601c4638826318de099c64185df0bae43d287ec03f00d5194628c8650a1f701bc0388c2ca1f318fc1f350f58a3214f440150f3819a114a877c5f10c5a1b1a876c1cb046943ae066829ca1d33e3c11950e7851a0b12674c1c519d1439622685db0c4143662ed861c856b0ad40f950d5834a07ca866c5e905911c1605d81228ca31c1432850bb833e07b2775cf311e76160477550b98b1e16642cb8b90999f333c72f50b78aa642da828cb6b0b562db25b3c60309c214ca48bc5470abe245a1d4cb6707511d765b3875d1b612d9e1d59050922b42dc5b3855f122942de2b0855d12a10b2e01582ca8f0f165c27c87870b8542d6064813e83b7069c0ed50b38146107424550b18bd60d2c849c4e9004d0fa61a083fd07d13a5629283968597027416548339d2a07ec849480d901a42c441281c5106542c60de81c1108d2036405881d03962032626c361189a10da855c2851f31429e0ae808aa0c3066c83050a58d8a079a36dc6650c1d1a2e58e86db0d1541d622f9075214705fc22f80e6a13b09d418d42a782fa0a9a84dc1630c89426623b84cea12707dc74f508d80e2067c329508b8bb6113a820c033013e4102844c503210f1794229407f845a01fa842c4e10a0512be3cf860e865f12bc38486a286570cbc195508384263dea83dc2f5027141e6378829ca0eb1a8c38484b2a0d7182c7f382988ee3067c3b850698b3e072c14e90659a1613e25fbc1f717ed41860fa8770a0b304cc34150578742362282ac5c90531414e3cc86eb1a1141461dc83bb1ecd413e2ea8796a0971ca482e852920c60034073504989aa1644279501389c214126b9d0131ae541162ba857309c214223b6c06f0ed9410e26984f08a771bac14e45378a76176429b5041829a40ba643c2a5190d40e62d38087082933160bb8cc4a06f1e64819c6eb052d346668c860ea063072c2cf84f8a05f1ddc03e502ba04e362a382c017000a1c12814c03100c20d8c367866ea04f0eac1d98f1c9b5318041688da88f6f0a143db4ebd84f20c6a70ac45d1c29302619f8c089d2b3a541008ebca04b1e7414b502383ea07dc6c1501b98d6405668582969ed70cfc1b04ee58cde1b3c1b04ee38ad6077276fcf6b1dc63b7c2878ee49ed740547b585111ed9405628985191ee530f63178c3ca02707d46c34c7785f631da808c0b30aed403e0fd81f71d3540362708538a00b07ec77a45178ce61ca41d585168ca319440f34fdb82ee05e47ed4fd99fb20c5a801c5e50bd206d205fc0c7017e059a7ffc28d05e60ba27fec33f07460e327fac89108ce22827f5c01f004a3f467be84509f871c6c3994fc186920fca7dcc2f50c893eae1ab85ea98f3031407847558e821d52356c2f118f1055e3568156986318bc6184e878b3a3a1a7d4c64b1f713e9e22a844307093e1e2e8829a9edf13542784e8786be155c2784e858aa23a1439884f30b8e17443058fe705353a16377879f053617243054e6184da0ae268fc4e11a3d391631f84149c8716ac26d858486f70bec2d3808704a90dae1b5837b004d340e2f88d029c0b3ae476585811da51e1e3ab87869bff17fc6d4c6490c3d3546066829a9a9b197c695cfc9052d34a63248d2188fa18821ebc37707ad2fe65fc80629a3f159c2814d1d89a617bc7cc4ca39946131268dc3e31ef134663cc86eb2181345e14c86f10f46183268ac5a50c89344e2c78cf09a2311cc2264d0d89e6342e39886ee9a130a1414c4d0781b605aa682cfc90d510f861ef83e12069340e3c986a89a031e6437586a899eb17dc678c5ed19e133ce26a84f299e34384676c55f0c1533a62aa84f299cb0f8c2484ce187c6162a28fc51f0bd51e263c486c699ab1b1c39884f0987730ec2c34cd18c5a1b22334c5f70cd1333e6ff81491bd9331e3788cc68cd30abc30686690f45332e1438fae9993199c3634cc78f46182a0d9c04b011906c60d881b30bd51a2e038868a97930d1c5e44cc5817215da661c07308421cba660c4b9096532fe65f8f6f097a3a1265fc4b909863a1a65ec3b31e4131ae2cb8c6a9977154427c8cb99f2a182a65bc4d509ed32d68708f7e996709d47d24c299852161a658c5c30cce1e7a603cc070719) (ReplayFast.packedGroup 6 0x3de45e88aa70bee406a1aad16907ee0d541a48453019a342454f51698b460df41ab8509036e460454f5153893247b45e89153154d415610891e298d331a4186908498d31b742ca82f50c5217c431783dd0c9a19142d183f706aa0d248b4923f0d8e1d0482a8c7117e10a6e4ef921d05361b7417a862f0b2a475c9018c690b460fd2901c5f10c52197c3cd86370de22f8455785f7050a309c14c860b08c603342ae8c5316c545068a08452a3af487414d82f50c5e475c91e8c68a3e72a8424d8a8ca3af487414d86dd17c247b455791538bee168c1be8357050a140c284853f036e41f2695c1ab03ad1b761fa85a322fa1ab409a822107f20d548f9429b93be2cb48eb8d2b0c5217c42ca86370de2460455786290be2165436383311eee08443d48fcf0c6e1bc417a83dd051a1b747dd829b024a174c24b8bc09a570bd4317923f165a475c69550858c020a3417a92029a5709d46959243248a033406f912305fa09d42ca82f507ba1b843bd8f77046e31c4108807505ce0a4c8a991ed17b6168c84252458b2a49147e49181155d491613a86e1248208dc2f4829300ea114c1c19152a4871edc5574d2b85ea0a3436e8d2b05ce08447bb91230dc134ae17e91231a553f8e23e92089a5709d47f146dd851a165417a83dd019a490418682e704223ddc36e87210b161744695524184ea0bd4370870f1eee08dc108807505ce05b417e8183063148fe3268645247b168c8f6523b8c562f3a91cc18302cd48de2428faca46b06f48c052338bee45aa918c6c90e1a0c6a917c59b13d5480e1738263240548b62f48762a457072c7d9510f86ee443a914c4a1093e222a913c59b13d9488e2cc859b137548765ef8bcf243a27b42cd862b0be20f7491152258bee2ae2911c6cb0e923de45da522188a6113406684632209487e2338bb4a43b12645e7521b8bea45aa90ccb2513a22f0c552827503961eda1abc35707f1485e1aa83570692114c22680cd08c6485c2c69105a20a17142e68d16a42f142428181b70a7e4842909cf970f3217448194d2993b62f540e585510b3634a4066921706b6484a90bc1cb0aa2166c65d9031242b172480a521388aa118c5d4912f0bea17447cb52118eba183a907c49f09322e02906c2fd0cc9482e25084991135482606d8454a40f27b42cf8bea96a3119c2358b50a40b10ec24851e183964782901c2d321cd2efe0e581c5118d2e0e5c1849b09322e325c1cbbf093e2e0a7c3cfc91f0d480606d8452a3ff102c22a51fd839631728fdc60309d217aa453c1cb038a233a44ec89d177e1274453489d8932128444e51f9945a126c52251f784c60b9a8faca4b0932294a8f9cc49004e0d2420a815f08a547c68f88845093a29128f8c4990942210a882c5ed220947b68f68499093e2e12551caa909322a8a8f7c5ed184d47b65c7849b178147ae8f58b1109362c828f5c499093e2c3a8f4c5f51749479e2e991de969f11ac5a751e58be617d45d9486d90d61264436515385ea454c8ab4c2f8bda30ba8f1c2fd05d541562f6865f1f9211342298463019a41548b54663830e198a8f0c65f23bf3f243ab829b21e613da8eec35b1971476e7ca8608a3b3033468451d793be06f44a551d5893e228a882d16b0cbe172488251d38be62e628e8c469174d473e0de8942a39b463463e51cb88d228ea8e4c1c111c1465e2c89196a1e70d6c87951c7851a0c3417351c5850a44ba8e1c47b089d41860559060a37b46f424f84a1110d470624f84a110cd46fe251881aa37b2e1c25188a0a163180c85851bb8b262dd28dbd1b7171e46e625188a8a36f127c250888ca36b2f648d9c49f172946c68d88a2d094621128d8c49f094220fa8d7c051009a114a62ec5f118b946b61388fa4a3570b3c87351678932459a332c6650c1532e62c88cb91edd461e1379186a35307143db48c183960714460515fa2be18228d3cfb11edd46960c7816ca33b1bc48ce51a38eae1c3a8d0c5950d95312e14287911895467e0e08f96a33b172414b519b829210228ccc1cb22c9465e2ca899aa32b17c46a65193851a1ab4185860105a2098c1625191838a23428c7c7190f2d150e26985f30a853f8617e8fe0a31b342c14e518b839645868b08f7ea313072c14290370c193ee63178fb8a30f060c18d51858092023a8c1c1cb23030a1414b4fab86aa3eaa83cd0790c6d45ee2c8917aa2ff16542c9896898bb317431b517d85e20a3418582e897232e442cf859d13752e464f185a1172145ee2ca8593137145e6024808aa2ef061c1a651759a160a6a8b9c26f04a145c62fa88948d671acc389818705e60bb4173812505fa308c18c807504de09528b7c5930b222e1a5c9c5930b222e4a8b6c1b704ad3f9e7f38608a2d717c461351698c5e0a346485167850a10ec7cc51658c5213542c891639f6213ca8b0c285206d457e3cc87511ef145768608299050a29aa8adcbbd22b3119c5d151579efa1134227834922ab036401351538692112c013813502d545462fb8a9e98930dfc624514f85ee31a28a6c77b0eae3dba627c463189d452e2f685ef14b14526235846917514116822850aa28f11ec7f251458bea406a8a1c0cd218130b60928c2ca253165c8945141819a0a6289fc2fd055944f63238644a277165c5d750a1a142183260ec591183944e631484db0be61e448954ccb8c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x273418c89d48b07121424c91f5179e072c06d8fe320aa13541ad85e9248213da242c5ef2476197c3d48fc91f9e121452586a5148512162f781cb2302160c3528bb5153e466430082d30a7e154c311848516a5160e2f78bcf154e466430082d30a7e154c311848516b10f965938b1f0633126494042e982be481c174815f05ea0fec91d8b3314b62fac4f387ff17622f1c2f88275094e10ec24c87a91f9e1d6424883e506322ad484282fd01b648e412943198be21b24386865f1f9209d42fe90ab23020c6c2c181c90eda43a2174c15f251617bc17a815f06323e6417e82e90bd2415606d8fd788fa113a7ccc5ef05ea48ec7cc828d0c020b4c7dd821101b63f8c23e816b06b6188c03a853f25123f5a7ccd23b1f324734142928f0e1a0c5c0c18167019a415490c528f8bde1bac36482970932072c4ea51cd8bde2a9c4c5849904ea072c36382530662060c11b807502d1415682a81cb13162754142928ea0ab47341ad8fe29f3317bc91d8a7b164e2c7c59c82850bfa126421d84d51f310c6691d82f5143225dc8fa82750d921c3406d816b02ce01d40c190e920aa0c6290cd219251f12647d7458789aa161a7ebc8d113aa3f5c4d04d0b838a342a903c58f240d4a360de894ca517164490351a78c52469a944c1cb206208d4372876ea1d309d48744d0ba302342c67952878c5618a44e852858396405680a8cf2a50718ac3148bc2a4831d5c92052819f361a9293fc4db0bf616ac0f1851ca42f0dcc8d54fab9f560fe26a6c1cb1a9945ee21d9216972345ec5c8527d86a60e728b2c5ef22c9468631491a0a4f7199c3884c1f8bea307a93cc55f11d149de1ee840c920709d41398902a4eb09cc2e15273a03e1c92938c2750f1149be7e78492a4db18ac3148b80a4d7012c0b55269837a25021b5c36b0a05499e1698622a4cb0f8c638526384ea170a3c1c7190f0549862d58bda920b24144cc8279118d241613a8273120945fe3148bf28daf0a147d74655833a195436b8b1c98a313842834a3387c6102425c822b18a212424b9d17f146625ca92fc08d02d5497631586291779323e2708c8ea47718a491d525b98721bc414b85cd0b92309a92cd2590b2616544db5259971616844ed52578b9a0a5a614cc290c150e062d180830702105292ac2730461494e14285f70559494613883149d133a2425e8f70a49f488c17343258bee17cc55b415f82be0c941bb837d249b294c925c431086a286a924c0db036605aa923d24708d611945205247944a28762338a1ca48b29242338a38a487136c2d58586a47f17dc61743259fc60c9291ec44d0c7e318a88aca4b094e290a192c0db0649430e5228a2d1f12293a192c32523561154231815f14a648bc531908d23c617b43648799222a31a62ae855f11b10d562f690fe864b0d5432683550b460bd406d818f08aa114c0b681670bca17a486f850317f631a4645811921860c941734c69859e31a2519c5a1146548be24f8499145548b691182e8a44f0bd49118027026a1d8a741c4b909863a0a740ce81097a3d32911c293052a009a910c4e503693ebe2f88faea43b0bd43b15217894e3e7a592c62b0c522c928e2c62b0c522a9261cc7a3187140de24f849915152a662fa85f71531328e3d48fcf1f11319623e82d50c49057e0af829b8b1e489a0afd03702be0df41bb91ed05362e142168b58853717c46328ca306ee0df414d84a7087611947cf8b4a99470ddc5b68465176931962f88ca3053710c41be8b7882bf057c14d91ed18ca3f8c5e84c65a3ae0bd46324ca38c561ea47e782f5194531962f88c65221f18ac3d48fcf1947129c3528ca3024a3f4a14dc29b1f8d057e887815f06fa47b42f886290cbe1e6c1bb841306fa10c45a5855d0c1d104e233846b16a5057e887815f23da475c2098c6588622de2209c6292435057e2d1829b0826181c1aa864d238a443c31485f10cbe1e6c0af85f518c9057e30383550c9a020c2d191d72036057c281853f22a230ba8e2c0830b46475c24c901b02be437c2818aa7036e14fc8e2510fa21e2f3c24c923b0be2197c3cd829b242e10c45ce52178c0e168c1aa8413010619340af922518c9413602a904ca407163c91751e38b1e488a8ebc463241146ae06d847b08a9469606d91a4a2d3118c22a51418872174c8a05037a06e455e1be915586ee454e5c7842f16c540de5ef89df0b2a18a45e0829b0be20bd481b8be1175610ec7e391ed171e1b1c31b87a907c61d043788fcf092e31c40928bdb09c2159428381b70ec60a0c14b503797820a6c17a903723da2e3c4ef8bdf0c5217c42ca87a91f9e488421c85e91f1204943b150378c0e168c1aa84130c9a020c0af901b155e437c14285f7036e40dc6325135861646aa80dc5e509ca138c8aa8452844306f414b415fa2fa1ab40af845304423df27bcc439089931a68be86ad0616057412d81c698cb183430584630a7e319236ec3950a710d5e2d1913486ab168c7dc429b98d20d5414d82f50c5e0f744f789d50932406c36e898b0bee0d5c1fb8025003e455c2318f790c190d5e4ea83dd0b460df41ab85030a7e182c7bcc7990ea23de44e6501b93de193432285a3242e0fda1aac35518d30fd417a862f0b460df41ab86450a0618542268455082a057c9164355a43a0a6c63485950c5217c41ee91530c6e1ea43788fcf06aa) (ReplayFast.packedGroup 6 0xf940af82e917b1155e90b8b5a85d30f94174815f0aae2fa44c4897f09322f0a4c4c467175d25fe0af83e50aae2ebc0af82e907ca155c5f485f514ae4a0c903916a8aaf0f940af855709322f1a2abc3e502be155c2ca89e68aaf155c31483e502be18345d84633850a18cc9194759819a113a306c5ed2289155e0af83e505d22fb21f7cc8506290f9617483ef0bd20a0c1498295051a0f943ac8a4f17ba276c55681cb052e1bc43d185f722c2182c2318557089e11343068b5e8eb30fbc2f484f712fe1d6426a862907ca0fbc14685ef131226044e78c4b0876270a4c4c1cb22c22aba4bfc75907ca27b23acc2e917c20f961f785e907ca13de2318c4287cb13dc1f7828d0eb20f944bf8499154a462c4e8497f87de13dc3ac83e5051a0a0c0af92070bde30e4378829703964a1c84243e58eb213dc1f785e905d243a44f5917f179a12641f2475989ee2982319c4631ef2113a306c0df06d2009a27bc98907de0a3414185e909ee18344ea863309aa18a44e6843b2299183626a85910c5225fc24c917b0c1a33cc2338a9689ef0fbc27b898909aa18a414682830bde0ba487a875912da25ac4b08a290876413a3acc3ef09ee0a344c484d50c520a0c2f782e905ea26cc87a8759148526ce87a92451a2e237a319c467139913de4c484d50b2218a41f7828d050617a42f784f70c6612644bf8f9f08c6119c23589b292ff17bc8f044f793120fbc14682e905ea25fc27b8499248a283c4fc8f7f0f4609d43898a4092ff25b44b58467196913de4c483ef051a0ba44bf84f714d91d562f78d4c892b16143aa84948eb310ec3a787530eb126261748a2509aa164431483ef051a17bc5198989139617f48b389d294670ba451284d50b2218a41f7829505260a0c2f485ef0396477c32f8b831892009c1b69200944b0ba45128a488d4b126c5c543ef94661a941f782e917ba057c6944ca38c52126c6514f79819a3eba63ed21509e5231e2f284430db90fbe63e8a330d4a164426a8f79138617d41f788c69ef331f426a859114661a940e59025175532fe273909298fb1a941748be0948b0d6c7bc4a338d4a293c63e8a330d4a17bc31485911476291421d84691442485c8fc921d024a3e6c8614a3f8bee28fa63ec6a5149e28cc35289ed92de28ec2fa89ec989f0db42294a338d4a0ba452846a594661a9490f8cbe946716443528cbf08d6119c2318a33189e126431585ef18fa26ce31582f5134a46ac06d92172492113c4d981250872328a63ec59108c617bc0e5865f1f921d5c14e8c7d1fa7033452f4cbf997e28cc62786a502be3f4a842d233130d3f4e24c862b1fa62724903921a9fa717bc2cf90e6997f28cc62786a50b2212643158fd30b2232fa7e9d21b13993e7e315921b246625f265fc5ef21cd28a62338463248e475c0c7921706d228a41fb83e3197d345e2c881c1210928fe26a8591225128ce3528d1708ce25ac51f86a51a2e313c17484f789aa164423384990c5617bc92391d7242e0d6c8d0865f14521cdc3a48757146613da68bca61189e0bd42c884990bde443c5214cb5893225ac4b084a71efe307c3d081250e9a3f4c2624a6da1ea164424c862b14d912be25784f2989f1a940af920714961e765e78ba509aa17d41f789408c1b072c2cf85ef0f3a10e4306497fa48a32d2306c1cb0bee0a1414b86ef0de21cc43d184f7189e1832319cf9f0c6645ec2f790ed13a225fc4e084d5050a119c6258d17087203342a891dd08a543b68bd81cb21da135488d50eda2f62a948ad91889f3f45ec7cf92871382119c8b54f9f996a119c8ad8a970c5247f2683c2751483130418d43e58bde072c32f87571f920a7414b80cd0ba20f9422946a585d2464453184990c5643a4520812505d2126431590e90bde1ea47e786a5176d297e1ad8454948317bc17a8fbb13de084431b86e521da01d46834a2585d217bc52f8a41094e10ec7cf8a35242e10d4512519185d22f4263dc59118f5307e2338c1ea2f717d42fb8a96a29b17b44bb8c4b131544a62ac919ea1d3167c2c889ea996b167c2f78cb521cf072c92d4cb5a11a32d44fc44af8e6212ba2c3d14d0b0d309e613860ea157067c34549ed8b2223844f690858ab231ea625c5f7189533ce0e58cf2a09f413c7bf50258aa217d47cb4f998bde44a27cac331042208c2679c55118f71824613cf9519e529b62f78c268edb17f45d542e98eda0ba40af8bd88edb0ba43b68bde93db072c8e44939851a47dc873479d850a40923b6c79d2326135431482e90bde2f043b689de8fff468c18a479d85d21e7484282fd165a277c529827509aa0c543868769196e252a3cec9df1782135431485ef0edb2abc5d58a5303960a1421d85fd0f3a46022c1c921093624e2242c1cb09090ba62c182e88eb31a940c780db024a059a2c1cc7b0bb64152242d19112ed0ba60af82e9090a2f1c5ca8beb1762296c21d84a70be23e7a242c15f05d22e4491d8583090a17bc3ac89bf13da45ec4e64759893217bc17a86370f521b943788fcf086228dc5bc81cb0d4a3ddc8c08125042229b454a448582be0ba45c882f523da2754242812524923f8a2c1c5ef162e2c7c593917b16710ba60af920705d10c66364870d21390ba618c815f24760ba40928bb1178e1a9424c87490d9617c452d43e586b613da18cc5ef05d2049491d83e50b06)) (q (ReplayFast.packedGroup 6 0x541c64aad955a34a2103c9fb1302072c55441f99ace07e41038d5d1ace07e41038d5e840b2b8454f82ff163d080e46b88c1120d07e66b38203040a07e46b44d5d83fa357296cc04500d5328e2c98ca29f9b3dfc7e68f7a98c70ddc6318d10a5af11cc62952d588e6113a659c59b196545de2509176840f07fc10382051d1d4b4e2d28fa8892710ec2494c9d993a3512968c47918cd4b3e2d18502a10f0df484390dea59b18a42c984a30d91342e2c88d0aa3b7476c7b752cb8c6a4a962ac92a49643227c2508bc090db21b4250849d1641483e0c780db18ed2ef63178ae490c3127c25188608d4b483c3528bbca20f16941c19106a593022c12b52c789ca074c86f520ba416229424e8bbca58b18a42c791eea5870a240678298a5831284364512d8b2e44b295fc769206740cc2e884f4a57b097429a52bb816603a20d0c19b03420a5a0f4c19b03ee07a295cc5f7198e46028e7c8e1149a07044b74bbf977e473c4eb4cbb8b2e32ea95bc5d1052d4ad63918744a567165c27c876f0de2495c7da52b18b2e31f2954c59f25511c5e38b8364a55f1c8c38b520981521d828d3c5970b322dd289bc591234d173e01d92088b13180c1664495892a0f8c2c485cf226d12562c983e309361252956c28704260b8a614c4db0b56151c61452aba1ba3e7a38cc7190dd145ce17f8f7b062a08448b952a9839631f2953c21f05d91ec600e87b0811f011c04752a5838a31f2951c4e12163168c1be85029d3316942824d7386fa11322abcec1216115262a485569acf3a646b98d669d333a640fd81f71d4d3a6674c82011d85352e029805500b2352a950c419083a3c3a94fc025003a0bd49274775816605c43ba4fc386820fac7e18362a53b00fc0465297809e1132672c43b19c9135e2fb8cec814308b40508017000e1b1483b86bf00f601fc0e884a30b2e135c1ae8cd4990b168c2854be58bb63212328c4270ca1255e0b980ad0d1917ee2fd81e30559150694b8be512a215044ab529b92a223940e588cea53306f40e08a58a52f157c2a8854712994a5694a89fd037a260a94ac1c503822582695c0431a552f962aa854b17c94a4e1038066a52300bc030528f8172039a608c1ab18214a2e17c81689c0705cc7015289a05a121a940c02b00c126ae2cd859713550b8614582e0a06345d481846818dea1a02937c04303ba075c923c5a50a053a0e32384ce8f6b02b43da4e819d063a02451c8531036078c45150cb89c2432a909c34f0739429620382368563015402b82b09907320c8524c7da426171c63e5213a426182a62dc4a718b5312e2f88c4aa48b3df4226524183921aa291cc2cf031e071a917c49d0d9143fe2f684a321fd487e91680c1004d487628c85111e552e6e2c78599124d2e4e5c98be90b3a2e6a10ec21d02bd445e0299116835f06bc0f9521b8a562f2290cc17f08b6413a90ac4251ff90ca620f834507190c7e194831f0c89482619f83a306c147f60538062a3f3071472151f786ee169468f51c381b6470a8fad1d908a1478614382e0a3bf18b414385d4a3bb1bac3168287228217528ebcd6b0a32362a156c28b05fe0ab28e6c5a5210e14228a5c3771a3d145e20c85169803021c6004c658c923192884c5a722113dbe2c88f6ea1bf168c86f407f814201fa89cc5a52271412e2f8914a9f0b18047c243e180e60f82643c057190d196e02a865a9fb705bc7ed4bf58c962fd2603c05520951d861d9803100c1000e28b83ab0a521d8400a8003180d33160378cc4a393010c7ee5121a24243028d1c49b0cbd13160c384a1098946862c785991735467e13f8258a3332ed45ef84a7179d464607782c8a31748bc8fc518989c60dc4281517b8bce1764163516785f2064c0b6515b8c0614e28a6c593228b127c306513989ca074c2825129852204fa807d00f1675446e0138135245908c61098230a21f01ac08d4c3f987e19d2113c227062943b6315862d15cd439e1b8844308a52b8e8738ae309362b4a873c499093e2b42861c675187e026a849c2ff13fd1f8601b87e09833008460c50858692009a832c3f709c60d24284504f8166039a812c47708a9304e2f285088d57363c77c81fb1d9904b605a812d0d56304a807cafb05fe2aea7f4c135019603fc0b34fcb8c063b042f54d61805a0182486c5a1046d23f647a88fd05fe2432624cc491ac2403c7484f9f837a08227cdc1bd0d513b061478ec09ef317b489c4d4d93be275425389cc989335346244ec18522009a6b8cf791d82081c6b84f7983fa07fc6c24e879d9a3ab40fb8d8e9a9b08040fa8d6a9a53364c77e81fb1da1345e7be802701b2113a679c13f02d532d60438410990b17a41624c378be230da624cebb201e35ea556caad1d7607fc6bd4c39850e0a145344bdd8bea2de25e6c5f5126d2d6e8f2860a8f6f0bfc3db4aad83fa081c6b54aa584ea0c6c54bc183099d29b65b6846917691d6621c875894af06444e14a4fa0ca0a5a520c64b1f9528ce26a8e8682c30dcc22a84c70c7e10540b084c894530d6c904498984222622512c22d059527b62ed844c93d7064426449c38c7e133a4d9c9b31385274e77c85bb1e6d270e0af89c30991272e221836d0899270e0c8815e936711dc0af498987ba162a4bfc191099d155e2d5911888ff49bc3d443e58bfe191c23f8fe885d32e9c234855682bf) (ReplayFast.packedGroup 6 0x1cba064c40b1f81031e17c833680cb02b457a4023834a0d2a002c2a5000a031c6db4005992607fc6e480c901da36f41e78d2d03f6008c078829f00ca19b481d86c303ca07ac6df80050a1a484c3d38dcb1b8e099c3998dd280cb07fc6e483cf1a5a03240768dbd03f64c0c03280671b8e0e7c63f42a5992607fc6e480c901da36f41e78d2d03f64c0c1528dc700620ecc88b8bf900e64c7a152c3051b7e324c0ff8dc9019203b46de83cf1a5a07ec9818053068e0a9483180731b96099c6e984b30a1a2fe4291c39f0d2112ce0ff8dc901da36f45e488030a223742152c1ff1b920a941ca4305992607fc6e480c901da36f41e78d2d03f64c0c02980710ee2418c286867100ca371c1a38397054b0f3c69680c901da36f41cf830480cb00c41d9806483ff03240768dbd079e34b43288dd3096603b46de83cf1a5a03243288dd3262203b46de819f00e210641e78d2d075603240fd930300a6425c1e78d2d075603240768dbd03f64c0c97c817d0f2903266e081ff1b8203246e085230b7236fc98083cf1a5a014c3be807120c6425485d829f0046097c1528dc48efb370c3be8dc08f2b0a7c9728db68efb097c98a42a5854a4bda399c3b31ad20d0403285ab0cda1c541f5452384b6148c6e882611ba609746de85191b9214343998c611b960f3c6968dbf0efa3fe46e3477d8b02108c01883b31ad23f0c27585708e67148c6e882611ba60efc6e3825b1b7e1434909841d26020f3c6968dcb1ad20d042c083eb26121cca3b0c5ab12b91c060f4802f200d148e13092f0879f148c6e982611b820f3c97445b984b63702291d2ff079f148c6db83cf1ba616e46e483c70a4a31846e5826b1b9e36f464392ea8b73148c6db92ef1b764c049758521883205c41d3845d0a4200446ae4521874e1482296c3c70a560e6a1e7cdc30a5a2ff46e392ef1b760f1c1e78dce8a5b2ff46e385231b6e045c6e6852d08b6373a296cdcd075e4bbc6dd84c309922d32290c17108ba301a28fc41907421e52182c1fb26061df2061c34725c5018e0ba8cc28047018c6e484191b9e030c6db817f00c6372422f80b1260215dc01183048967099c6df430580e64c6a031c0c31b6e018c063c17f1b9d018e0618db700c6147c6de82a51b8a12cc6968305018e143412f82651b8236fc98181fb0ee1147e06385310a5609742dc44b380c6030c6db851f0966371228fc51f078e3744136825f0f65147e0118394860b147c1828dc48a3f018c0618db709670a940768dbc860b09b497a41ff84ba36f2063c0230739018e011806307290316030800503d9018e1cf80c70a5219cc0ff8d2d00c636f412e8dc126061d849498dc724363742031c1ff1a5a031c29486730d42405c1cf821900c6370404b80c483ff031c3518703073e4bbc1e083c51b76371c6e684c326263ff46e080c50193098497a4063873e018c0ff8dd1077e4c32031c0c900c508660fd84b3019300140f240c7818636dc10c809902ee36e406380c9018a37040118c21073a14b49794219818636dc05880e4818b030c6db80550046097412f825b1b7a37146df817d00e203149809062818b42543d290ba8187008c06193190432374c1308dc104d636f406280c11b7209b46e282671b7e0b7498193211b86040469692e701fa019c6dd866d06261c0418240c583f64c12061c2191ba609ac6de82671b7e09846e0930304da37140608db9018a030c610850d0a5a147c6e48dd103fa4c7210cd321018236e403780c5018630842dd8dc104b609746df8dbd04321b148fe850d20da148c69681ff1ba24bf42908dc8a5fb36f402b8427260242f28fec2190b76370412e8dbd00ae03046dc932100de4bf485e85231b8634b405291fc843303046dc85bb1b82097c6e2825b1b7e0b7412e8dbd033e008c83882190b024c6a990c0c11b7205ec6e7531f9b961434909531d82f2008c3b8841f26370fe46e55319873a372297ec42708464bf298bc41d20c54c566e2817d1b6e05cc8fec0fd1b750e3e2138519071d12ce0fd91fc879f12f40ba8dc9083216dc6e883cf096637327fec72d1b8e4c546e484191ffa11646e753158b8216ec6e88dd30a4a484a989d3011b9635a420b8436990f01cc20d930125de36ec22d8c87262309b46e2530f814a01822dccdc11ba216e46e94c07980e0e32986c7611b8d4c2e1e28690a61319c43b05301815202b4980498f8742263a983c6a30e0e11b2982c5231a594c0e05580a7260336ec9778d2c8dc70eec054841b222d12ce22c921509661b8c39447b39ba616e46e040ed84ba370413592f2801f05f402a82a5001e418c0769095002607b2007c00d001e1eca97fc5b71ba1401e8038062a5fb372c9098dc8a5f701c483152f983ca401c0334c938836373a1a5c34b19254bde0788db6a5eb10746e952f38b76374a978c5b71ba54bbe0888dc2a5db0f0496c477180e21dc2975cdcd022e370a328c0af03f60eac3284bf98002003c5fc52e98b823742972d2e51b854b9e08081051a5a0eb46e652e581fa36ec0b78c8b1b71148e0808dc28a3f148c28f52e3877e3a52640d25119020882970c3a10756367a96fc4c31ccd2bde59b8af705fe2ada96ecab516660bfc57949939342262c17f8992a5b712e47074d69880a0ff46e54d6787fa3f0a360c17108ba03aa191c3230d8135762bb8c071a53))) (q (q (ReplayFast.packedGroup 6 0x116c7864451834a010c215931a857f0afc22f845b1e810afe7a1845d1e99063672781a5031a0afc98c81a50086435407781dd188e49ba15fc18d1c9e069415f90d504d2114408582c688a3063415f90d5034a09a472782c7022e49bc189c5e508a10b1e8bd926e857f063498d42a180b2109c82f418da5b6063486a82c7057e0a84135825d17f6392c99084b91c590c1e93f8450858f069402192db21aa09a415081dd03ae1694771818d096e098c12e8bfb1c9e0c1c188864d062604440cb82c705f6178c84d8254862738349918e810626383a183c26b21aa097418382cf25c61132183d3151676119c58f42a1834a4b6c86a8bfb1c9e010c07a82a0831b069496d90d517f6393c0218307031a0a860778feb004d063696d90d50086069418381dd09d60a7c135826904c609742968e4f073e381c38b8e090542063435e42a181560a820c6c0ab0e3a1aec0c685bb02e6390238bd1bf1c56389c6f88e231c524a840568173007601c419f872f0e2d3826189931c9c0f09ac12e8e090222381c2dd8e129c134c847124df380760d9235ecdf31c7638e401d833f06c90c1e96d90d5053e09ac134825d020e03d40858e09060e38cc1898e24860f4c7c05682a182e6063435e82a1060d4c5672485bb1c594b6e02193149c1b383425d92daa647381c2618e2c9c1b12f47064e4b9c5e16ec72553218b7638da98fce27263b16ec720531b9c9e069498cc04303ba138493740cb8bca032a98ac1a508554c4e0b880e4a62305c43da51bf80aa01647154f5f9dea11747124f0f8a423c3a72ec8cf04ea242a727c043034a0ddc0ee4c298be630a2705c04903b9380e24f91be9c0318b457d4af58a4239720bbcaf502ee05c40be8e4e95eb2bd40b781791c152bd67018e0085df2bd4177478b88b63d52031c417015a018c3c5487390e6218a7abc4a716a5340668086089ddf3d7c77785811ead38460ba817f1c21388602a80571c414c3625c8e888387121447381c10385487679d921d1da14c2618792230ec54c1601680a500bd437686e820ea1d3116422d8e3a97d343a44f2859517d134762ce8d1ca60706dc354530186a614f297fcd730bca437a97ec47b18cd372e2aa8dcaa5f318ac3168a029fb3049c1704cd18bde165c66845fb9fb217ea89bc5ef226d46a613c91a8a5ef17dc83551278bda449a2a6c5f30a9a182a97ac56720254bce0559020a5e30b5c08e52ef8b1e2982975c59125494ba62cb8dca86d744e41b552e38efa09a46ce4873a5c621ca849c17902ee38f265fd093140d032e0658cbea5cf2b4c250885c85c30bfc17052e58aa231f2971c2ff10b14b862e085b71cf54ad62f38dd2a5270a1c0e29014a51f293442381871425447e88f8b2aa50b163c45b52818bee2a524f9c46b13e517f62fe8abaa4ff035c06e80268aaf03bc2ab52638b36498a290c0ad0a4149de0b880ea846316541184ce5893633920b0c47302c1308e2508c22931f10644c7525b813a4a0290ac4592429056e0ad8db884a717c4129511b85ea446a8cfc2f7233d40562c89014a4ab17c492d51118bfe44425fac47717e904b60bc812ca487165494245878b22161a8fdc28f23f50cbe197904ea19b1a442084fdd809a3f727aac177251d07fe0ff84ce864f012c1a4840b07090c7618e83270c8936762ed90cc8ee31dc41d392e08ee31dc41d783b91b391dc63b88f54a46f11d432384c6a20b037c06c8cbea1e7183c3cc87690f3617b488290f30b95486e23d8c52892349dc24850d988fa436482a51fda3fa057a335c47d0cd547f62d38fb8a31b128432f515787b61e9c1ec512985a6194a88bc1ef0369438e0c8909788ea3a0a05dcc790176113a84ac3690899424606d8122a0f711dc6214cb19962182a836c4e121bd31162d38c3c8d8b166c32f46bf85fe0b840a18c448ca715a491b41cf8b3649520c4cbf10b562fca050c1f50336015c116803500da1b1405090770d7e194c0c4807f039e0a242518599019e3eba81fc5910b3e26727c7c07909463e3c11b502180e24242803c2631ffb09a41734fc38a9649fa7bfd18d18d53c5e0e2918d196d20a625088289ba740fc16344b184f212c2641c19f190513fe27f85709ba34a7408c4dcf8bee37362f690e29b9707146e346818c5a0a2c3c8407d806e0d84340807c9b8f17c436386370e621bc46e34dc98b3e072c3b486eb1b8f4adc2794dc583ca14d20b2c16d02ca0bd485a40038832000a618c1710315293e1438a4e86a70d4c1ca40998c9630c204bc46d0e8a1d1c39186b9071a026404b818a9b87109425d8459071a4ad42364dc185fe2c2a6dfc7b52042328233fc4210cfd011e0b4804702cd36f6026804902d5172e32f85cb09e136ee2ce859317d536e605e81389b6f011c0454d69988e141a696c5f11f4932d61bf84529927172c7cb4c8785f6059a610c1c512812fe60268043023d2d36131858895eb41ec17347b38c7e190c19947a58b6e16ec78b47958b2e2f623c9c28d22511df62ed85e9058d1dc697083b31b491cce2c792428d87169428446518bb63fc22dcc2fb026a3eec11f816489ef1e4c91a43058bb648041828a530f321da41ad915717b2165c2a883cf09f112ce1be9152879f07144a543058c062abc2ed84f71efd0a962d3815e83ff18fc20641eb8b4e32d20f2c5e70bb20b12076c41b0302) (ReplayFast.packedGroup 6 0x4ce27eec53f0b462bd464280d91fb92e5e2c78599172d4cc63148beea65b3df4285500d84da0b12328d331201a245c8c886510216486a328d331266e403448b919100220ddc23d932d0ca23fcc695921b01ea367299cc5070bca11321b5c5a506d54cc68c8900d122e0ddc29f9330a66f464429f900d122e0ddc28385e508f61132996c53f0b4a07549968502a66718a44ae531b8be627a248bc55d122d40368c8931b06ee14fc806933188f60f6a806c53f09c2141c30180690022403429a839304da3b040a242c7858e141a98dd19109c2180c29f93310b4a44e474c850323120df436e933500220fdc98d5331a66214fc8c88ff726654cc68c8853f18a20dc48c893310a7e314431d84e10c061b740f7933589c20e0c1ea533389c2180c0f886dca663464429f901309c2140c028860303ae3fdc998450ba4fe434200dc01b07063f7428553318cb61b727eec53f2312140c2f285df0bb23f72997c37723554cb66e980ef188d4cae1e080112019244e22385ea922324442338912a2f345e412a4dd38bce374a285c53f0a1614141c18c469ba717646e953298a7e46241be8af50a06139493f5143a2862bca993c3691a2d469617c91a4a64b03cc161411d82320474229847b25b12d465a88b5ea26b098c89a4b4d851a0c2c0af917d0d5a44c45a65323901a12842904c3fa0b230fa990c12719454c7e24f8a5287ab3df47e542c7858e0f520a2c14505890c3618682c4a63b021420a531b81360adc1555319a62a113c226836d24fd4c562218f7d24fe0dfc22a44e789d2139a974c5e5220a113a273c5e509ce49fc2274e0b84a2382c12a5297a52e113a7eecfdd08a542460c89090a32315449745133851a0c2c899917c9c67036c7194f8f8b423e3a6e2c60304be09846e2429185224642980c5991c754bde24f921712454ba62af8952a5b7119c49852a18c1a24c293dc55f0b1e253a8bbc4a1144121d68bb887510ed49be17d926b810e05a291ecac916dd383e23b8dc095932da45138597254a246a562cac9093e2b1255ece0f010e3c7a063c64b0326031a539d1cf157a29ca6e0c19102da059c87e86e702352af68e78dc11579473e56682ff150d088e0d88222a37f126c5a051a3894237320abc157092d461e1ad80cd22d145ee7be844ea2ef12742518b3e90eb126c43a485b90b612845645151a2a2128c2508b40a2a321e424f887496cb165c2c78b64968716642cb8b429e3f113c2228cf29bcf16ec6ca4de589a63c5a46cc8d908020ff46f248d99e3e10146f348c391862362707c44f08aa1114221813f1c1d450609f928aa24b460468481b7019a4132844c35b20df450462548c38396230a707ce0f0709417e50e8a20a09b31dc8c38e2ca06b126450f4a1b9442127c50d4ff185f6021c6794f1585f63c527f5c5e50bd24c027edd0b502cd25fe23b897e8cd317d46e644a58ef21dca18bc1872139051e0c38ebc82631554974412f85160b8417f86691fb60c5c05c8147025e04c42524f9d85fe3e927a9c2ff22ed269e95489a69e8f4b2c9744f158b4e021c12b4f0f8c522db261ac07918693c363c292629def15cc2824ee384ea230a76dd09d24f6498a745c62b1f3939ee301839c9cef008410f813e8a93136c2a44e75850a39ce066906a9ce33ca476685191e6d39962ce8e3a9cb7192c17c906e9caf163c1aa4e519d6e36bc0fb8ee09c9f10cc81a4e1b83ee386a726cfc508ea422a725c5ab24c50e3620c838c9c7b151c71e4e498b4a3e8a720cf531db6144c7a3422785fe089c7bd4e3d8be638f271fc7690dd64adc65b4e3d8b1e16ac6584e3b8c56468a15fc2bf1c7d0f5e23d83d69c730a1497b4e3388f605946214e2d85f6021c2d382589c53117c7164095812a0182713c5ff0c41389622f8e489adf08046b74e23857e38f2709c0db0235383e027926a9c1b17bc8924d5d980644d46454c078be617dc4784bfb886a10c45624bbf9d36186c7514af58b460df484449198ad60ddc23c923d0c3919ae300866a8f073f0c3c185c2922b044c3c9d2d908a91c5e2ed84791fe1196e27281a50a0914b6020806a8a432efc8e7445185b6419a215c127186d0bbe2c08ef685434454529418d831a154448a418da16e24542aa891882ef130c74540118086004403540eb87420a8201bc405006e0e8419f851f255e0d8a008c26904c60b1c02181a508560b1c296818d02ee05fc2288bfb020e393c1cf825d21aa09ac14f82ef0836148422f801101d602bc05686a31cea383473845218a4202bc7074521883605fc290865b1cc900466ae8011180d196e2dd8af48a4301bc826417782ee0b1c02181a5085643520bbc52104ba0b1c296845102162fec083818d04c609a413587171e6e0a7c085817705df02f43c982ef027d05de05780e102ee384c32d84191e59196e02a865b20c602e48238e650d823942709c07100de395a38bc7171e29383e0568e728a432fec228818d058e14b412e81070a412bd672d8af51c9914862dd8f0d1e22148473b42c788a2042c0c680e11c9e069498d90d504d20b1a031c4bd00c53836396921497f704342284427884e0e42228c18d01c2393c0d2845121aa09a47068bfb022e0b1a706ce4f08a9382617982e69c0f17d48a8480b84f209d44054df188e6115238ecf7d08a50a8619f82a08e2f3c3c73d46bd88ba)) (q (ReplayFast.packedGroup 6 0xd0e506899524862c6a05bcd09142500662fb860b0f321bac68492b900721e5c379828505621de431485ed0b2213546158cb9037602dc6e787912586477c24e83430cb2006422086f508d20d823d5c58f1b9d02de01c860b0f321de431485ed09aa30ac65c81bb0f2202dc1a187ab194144fe7be85e9259e087c0f0913f1c1128061428a009323182c3cc86290bda135465c879106b64d5a113d1810036089c92992351321089e466822711f1253e2cb894ea6cb07148c0536391de22f495488d2a67b183c3cd86290bda4ca41aa933d26c623b49a8880ea6c713542c881c5095d4d860db80cd210d4d7e18a80ad0b5a4d7618187aca4a717dc8c0866503ea494a9adc02503e54d66139899491ff204c96688fea6af10e4688508389823af246ac8bb210623529aac0df01b2311a50ac1e3142907ae81c908503d54d4e5108a3314594d4625083549fd33fa4483899b246a284a7f4d0491183230410181c112c9260600d85ed1fd21b2499e898125524ca29a7c9db085a26ea600d18318014d3624e849b11194d2e21a89b69423163c32f485782be215c4ef4a01851628024ccca11230626629a4c01b237a42e46e74a2f908e4b345175347a3621b221ffc3ff18e10e961d28d92a68b16542c9897aa68306dc1ad8988a66f127c6e75329906e46344fd52f78b2a4b02967cf7d043e400a4beca9b255225f2837c14f2139220e9a2888289df45841ad84ef20dd0d461cc83510899290623b8a40a3bf17c49664dc584ba37128eec5f123bd424623b90908bfb17d42fe4c938b8a324a614c58f1851000e052800298e7138c9674c4f8886313a62cc16f18e605c40ef8c5889231264248500b8be2477261dc6291875172e2f785ca8d67014c80545b989421aca14ac2950b71324e3188c9280cb05d4032470183ee1c0224ac49b0929340e3168d028a9317e42a449798ed217b495484d51ede25f44bc835b0bea4772600c22715dd2ace2cb858f1565262678a89891801264617f8990a4870a1492150898c1e1e6437587690c5213548448f6e9457127451552e98d22103296dc085009e1052352c6a51ede46d2950c4490bd549ee00d8dcca4532a542518858a33722c424e8bc6a3233e043b1486390c612745734b219642126424e88a8972f21bc24e8b2296fb12746e74ae9922610d45744981904e12844c04a6f9c0e3732496c49d09462e02492d229114a128c5c549238bda197c6e687570b8e17d42fb84f1153502f60c99167017a4a2a48ecc4323564ba42ed83c10a71226606d8c86910f485c5178d1b148d006e00d91908e6f18b43148a6e8c1b128c45841ffa5ee250a00dc1ff265e006a2a3c63f0c8209420ffc1ff0a8e006c303853f0c1a31d20ffc7370a7e151c00d81ff0abe1544306892483ff11cc1b98c6707b60f447df810703fd207e44384a316f91cde2a3855f00364ccc2a886510bda14fc30688ef24f6253c40e86d70c664b6c3d486cb019a10e44918fcf0e6e37c449d835b07c6466c7c4460d88e6318c96b83770c7e0f6c08384ce8a8f151c530858f0c52226499491b10abe238430688dc8a8f157c2a3801b0ca214fc48e92a12652207c5cb9340923b4a8429f801b06ee138428381b706ae47dc8f1855f268e006c1bb855f0ca214fc48e88ed266e251a48ec01b0abe486c06685ed24aa0a742338fc9123a4c0449652a18ca2006c2a890530abe4a849a4928325b623ba9a4c5510b1e2faa950c65100361544829855f2172253c4a1862925414ca62d19328a68f0d5c40c5053a0a646f29a0c37711e2255499bc629266d20669a0881910294d1624c88849033126c40c53418946127448f53378bda18dc91982850de2118c99b8296a54717dc9625053a0a6211c2508a4ca0a74cf423d8c67019a414c9518ff4a67b2aa42508854a5b748cc23192db0dad249640e84a3124522662a8855f124a15442af933d1132250a99ec6511c0e154499dd2c517d54b6e0668c66a547128493cc49d1771226624c84a1113147567be909588f6113c23d909524fd46fe354918114d545be8b78bd490af420c576484f909e164c42b5197a6762ad28bcc9bf093e277a81fd1611421404e58b82ff15b52eee5dd84a109462a32701ce031242128440a4fe99fd2260c2c889869fd316542cf8ab29fbb40fc8cb8b2e98d316545f54bbb909e127c42948a5a4522292492d2db1285207e40f84a31249245e25191d48037006c48b4b5585f63fa259fc37d1fb9244624d849f1775142e8bc82508037157400d933d0b4a14fc89c84e11d3246248838f7d0a1606dc634927922c2157c488401b8aba2b2400d855d0a7e2b249518b3f2025006e00d9340967f2cfc8df8b54a027404c2fb855d267e3c3c2af891123dd4d0629f855d15924a8c43a9340a687033486853418aba404c4d8855d144e157478785ed267e18dc37892351235404e2ae927894af295c4d18593135d295e2ca85a1168d006e270853f08ee295c83d91892026006c2ed8d17034a1b7252bc47714ad221e44c849b110d2df624e8b7c937326e424f89d695ab2ba424f8ad4a4f3194493c533f8b1e166c4d7533d8c0e063299dcb3317d6279c579891384263f3227ec4fd12254ce6316862913214b3e1b792cea0e7098c839404d809201340b64b3f893e12642ae8b3e9ad3036406f8d68a66b0dc499a5337836e) (q (ReplayFast.packedGroup 6 0x2e600c85f7016e006c30587a30e261e5c37987990d321bac31486070bda0a1495c8d09036e033484380b9096e11dc4cc90d125ae1d6422a90e707ee0e0c0e8916b10ea08cc966849d029e04bc568909d227e26d2119c42f111907462bc82d71e5d02e600c80b9254617dc00d860b0f321bac68480cd257206dc84391b6817317dc05b801b0c161e643758d09019a006495c81b7210e13ac303814101724a8c11981d10c5e057c145c5a50c9a3e8a119c0b70bee006c30587990dd6342406692b9036e421c275814101724a8c31a932f0d3218a4119815f0516451442b428b97f62b4a119c5f70036182c3cc86eb1a12033495c81b7210e13ac0a080b92546181c2d28ae30c9a3ee20e8cacf093e2b7a05cd2b90bee182c3cc86eb1a1200e414287970de61a6448982ff05c23f3492982af017206740e8832301a900662fb801b0c161e6c31485ed04660c0c1a1801905163a14423865f093a291a145c5f70036182c3cc86eb0c5234240668b19103e4bf45648469112212745d04019803602dc1198303068612dc23185f70c161e643bc87690f2e18a42f68591197230ac00c886f06b60a2c2268455088615fc1498dcf0d4a12744b68a3f11bd1a962fb860b0f461c4c3cf8667104a1ee484e926304ea4d7a2bfc83916fa280a1a1c4630bee181c06d8a3308aa2b241ad846919722ec2181c4630bee006c30587990dd61e6c31485ed060621a44328c67019a342474291f10cbd0c0e23185f70036182c3cc87690c52036c22a835b197221b41b9858f0d4a3732119c01b0c520d0c44392071b9e466c1a18887240e0c0c23b85f7016e006c305879f0cce1e6437586df0c52465c119875914b508ce0c880db05ea05b44f3807524c609d42bf8232910f0d0c181860709de17dc340d19b258913be06d8a3315fd0d0e18184770bee02dc00d860b0f321bac31486070b2213548ed8c7b0eb20d6c22684550886036c47f82931b9e0b5c140880d1df2127413a896c8527036c179829324fd0c0e2fb80b70036182c3d187130c520c0c9038dcf068613bc3408971251e4272340d053159217dc30587a30e261e643758d09086a228483789d689df0d0c31480b70606481c00d8dcf02be1a0490b8ac915d210d44eb43438606006c4ca801b02be0d0a181c5f70036182c3cd86290bda13bc1818e85149a28f4443918d108d221e2fb860b0f321d444439102860717dc05b801b0c161e643758d09019a13bc314899726924bf4564858f0bee45ac21a92791141038e18180e3055d265e2fb860b0f321bac3d187130c5244942c791b522d513be2fb860b0f321bac31491db09de265c8f88f98932f17dc63d81b70b2218a430587990dd6476c277835b09aa1de43b4898923562b2421a9352932b18a42fb859118f64c8c6e743438c5216441a18dce91ff18a46e785f70c161e643b487970bda21bc844828b1072127450147599a121d64625483da2ee20f2432c86d003247c4432486d90da2d3c5d3486d88d22da2434c5f70c161e64434801923622192434c5ed1fea28bc8ef8b8708ce2dd2432c6290b22373a340cad5122626e21a1c5f70c161e642f684d523b642241ad920108721a045028499140502de05b886d0686181c16b801b141211dc31485f70bda182c3cc879b0dd62194434858f1b9a23fc234899491ff0a0477c88ff0b460df420a9067197923fe2c788ff148a09cc24e899690d3282423b85f70c161e644328b05141e11a4506886923be2c32582d2c7262a35ca507c5f70c161e6c3cc85ed0b1e283c52292cd093a2c3a522c8671c7621aa507c58f0c5248fa504d21b019a18a42fb860b0f321bac2c78a0f1b9928061f18408932311dc4c88915099d21963758a0910ca46048ef81b725fe2bf24c8c477089e31e408f40b790da0d0c05b486f8c5213542788a450ba902de00d886f0bee11dc05b80cd08aa0d6c65c8b1b160a2e5c23492c4816f17dc30587990dd618a42f680b71a12164441d8a010d9121be2fb801b0c161e6437584770c5217b443780cd13223f743648a0f9a1220ec500c49d141d21be305879925fa11541ad8cb9142621bc8ef8b12932317dc30587990dd603347f480b705e628044c84fe98bee182c3cc86eb08ee033406e80b7197226441ad8a01089a0a4c7be4fa78c524bda6dcc58f0d9121b61a1801b10d9346e80e90670e0921b643685f7164718a458cc58f1b990a4e149821f092336e47dd4343892226641a14995941a265491a890093332664581c64112fd0d0e00d849101b6181c5198aff06862c0c2348ac8960717dc06d860714662bfc30487990ed21bac7f44aff83220bec0b6808118ee41ec23b8fa69467064424092f11916059c32084ce9333064406d84772436059c22a8c8b0706443a3f5c7eb0d1d12462fb801b09222c64591912a8923006c2fb8d1b1332036c2488b031466421c0db903e946710bc5884491803617dc30487990ea2036c519837d0b46421c90081b7087245845078a0d094e1242519c4350c522bfc8a68afc9333006c2fb86090f321de437587691a36490c5818b29223e13547b7904914660d6c0db8b1113122662921c01b0bee346c881c4351591346e8818b23a3560d6c3b487511ede485c9978b1316522c6c68d8b22942318a4537482d92463f4c89346598bee18a46e644418c522704416849d1421) (ReplayFast.packedGroup 6 0x1e6406686eb230206dc84380190036052c2fb860b0f36089c07185ed133224b43d5414b8296089c071860708ee0c0a0a5c14b23c6006c91d8dce844f08bc00c814b14c217dc00d860b0f321bac3d187130f2e1bcc34c8227133a48d4484422f8032052c53085f70036182c3cc86eb230206dc142906b019a038c0af822f210e2492117c0190296038c53085f70036182c142906b019a1e643759181036e057c14582e1062e1684117908700364964331888a862f16348438313269e295a170c5f70032006c30587990dd629840a580e3050a41ac0669181036e373c17092350c5624f2170c9db210e26ec90d86a485172cac8438b15243610b458440e38bee0a2c00d814b0032298414292b920d6033407182e1062e22b423b845525062f0c1ad849d240e248a18bc285003617dc83580cd0c161e642f692a9106a11dc868845513a24a1c21c835b093a1e44276892285c326cc17040e38032052c1458a6105c20a1400d85f720d6033430587a30e26038c0af84ab115a278c18b8bd48957006c95489db25fa10d44d742e18bee006c30587990dd61a643cb86f30f461c4c11340e38032052c530828b17220b840af80e285c32e4400d92b90bee182c3d187130f321a643758c010036276c4dd9339266d0a2e00c828b165d0ac630587990f361da42e5428b8032052c4ce801b255229820a5c2b1003229840a582850bee006c582846320d64d848b0414b80320a2c15885950bee006c30587970de61e6434c876914c20a1483580cd0f364ae40db86070bda4bf43ac85bf08ee434422a843906b60dfc3dc8791227e48f40a584ab09da2ebc57784690d7d052e24e814b05c22b922dfca61050a17dc00d860b0f321a6483586070b7e48f48a486bf086a2baa2dfc5f70036298490587f10b2e16fc5ea47f18036373c78791490fe210d45ea47f180364ae40db82850bee182c3cb86f30f321da43cd85a70b9643cc1ad931d227d1d6600d85f70c161e6437588ad26ca20822caca61165e17dc00d860b0f321bac9b2890885630ac42fb85950036182c3cc86eb0032298468480cd257206dc142828b0f2e1bcc34c879b0bda11dc868845506b61d641c187ab125a1ee46e78599227e2e047ec8ad68f7344fc87647ab91164c0444d47598bee006c30587990ed21e6c2f68759125a42e4255c01b0956248a3acc88b115a399444d42b18562165400c828b0bee006c2cc888b171616fe2df86628563006c00c8a61257206dc2fb860b0f321bac68480cd056216941898759171610d45a347598036006453092b9036e17dc30587990dd6342406682b10b4a0c4c14588b70946373c3528bde862711ec1bb83130a111a962168f0e8957172c94142b1851600642ca90b901c717dc00d860b0f421d34071888b17162ddc0c3846718b62e02071c0e309462292071c5f70036182c3cd85ed1c76298444d85f70036182c3cc86eb2586373c3cd85ed1c76342495c80390f2e1bcc14282b10f421d343b48ba324ba2f0c3f8846701c613142e581bb09560d747274595851600644388b15094616642fb801b164a3732145c0190bee006c2ca860b0f321e8c375871305164494530428b85162664352828b8b2a00643ac85a50bee006c30587a30e261e6434c879b05f6298495c81b722e62e742cc86070bda38ec5de828a8eb300645ce80190bee006c305879b0bda36ec71d8bce8b2b00642ca8b2b133200642ca8b2b0d4b181c2774595803210c42ca8b148cab421c1be92c70b5b075438e45958032485c21a8b088af343f46b544418c161e643bc8769087f135465c934120910ab62ca835483a3128c24d886a816f0f8c05b40b9887e02de6158655183900662fb8607003202e423180b7055a0744181c5a3160a26641be82d70af211520e8c6290036074482f921723e22c62156c0b7017200642fb801b055a266418142ad803618a40e8905f265e46c43d541d188d6472a05bc0b908c6006400d92b9036e4bfc00d80b7003202e415685ad096e17dc30587990dd6342406692b9036e0a143d187130f2e1bcc3cd86290bda4b5c2c78dcf10ea1a942348441213a053c0e846a58b4a118c22a838325ae181c22786990bee21d423482d7132219048b9913f15c116b62fb860b0f321bac68480cd0b5a486c26f45ad8bee182c3cd87990c5217b42c992cd1c76373c24f889689bf137c235846916e5137e59e846716810ab600d92b9036e02e4231801925fe02dc05c80191332118c00d86290b5a478c0af8dcf0bee182c3cc86eb1a124ae401c82850f2e1bcc34c86290bda310c21c8ae31ef21e4417f82e11ef60ab426f9253016a320a2d6c01b08c617dc30587990d324ae40db85a50f461c4c17d91730dd6342406682850f2e1bcc3148c4308aa0e0c89f8ae3163115fe3038572868736346ca85811ae907462fb860b0f2e1bcc14282b10f461c4c3cf86670f321b7c62a909d24c609d405685ad26ba199205cc0190036181c05c81d108ee26641a185a306fa115458282d70af3346c20a43438bee0c0e30583030f310c8e41f849b10850c0e2f6884b259a28da0e8c0b9003217dc05b81d123e24b12157c43514a507460e8837d0b4617dc00d860b0f461c4c3cc86990dbe036c84381b7082a40e403a815f11aa09e42c78315046e0bfc4b141d18b1e17dc00d862923163732097c5732271)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238440d897312410b86491827714fe09dc491801b0bda17dc305879905c2244c216846b1e1e4544364442d803617dc30587990bda20bc44242e191d2248c2cc85950bee10bc7878cf084ef248c170842d04ee2a32216c2e11246231c216894f086a243a4a7c4350b1e2d1a216c5f705c2248c5c591b725890b8600d8923129e10b4170494f8b32231c491842f121f3c3c8a89232918f492c487442d8b3210b4463490f9246253c51648e99246006c1dd8e031e1e243c2cc88e892e7477c4a349638bee3f9c91a494f885e492c510493d837a48d45dd9254925b25cc8d8908d06a923a61aa8dcf11da11ac474492397ea006248fc27311cd245e513842f146d244e2c78599168e11ac5c54911a1ea3732486c5bf08d221d243bc87708d2223a484c79b0f3217b471d92cd16ae11a45d1482fa4da20bc36443ff87fe245a47fc5ed24da1b22427c5990b36213c4d148d591aa11ac50e48df840a29cc1c48af691ab28ec2348a20918f3c3c8a883548813128c204411f81e2047a45fcc15233d141e2b98506865f05fc197486190c24b9a456c59b0b322632005cded1e9e3bb47a48e5f199e002a446c88d1cb922962c7894e836b17ac0da8f7c899f044426748a1880a0ff46ee489b906635b40fa8d80911b09e444648978aaa2792434cdbd24bd160e4348582894b0f8c252488d84e6267a445c8fb0aaa2bc2065c5e701951e262f68788910f166c2cb88c8910307044164871819a13ba252cc71094a3f0a435c4d7231e3f0a434c499093e247a433c275117d219686892d70bca3bda42fc273196121464288cf28fd7166c93846af8fd61aba42ec58f22011e062f787808b0b16dc2c248578bea17cc5d648538b8e20b2428c04b108d213e23589b68f4b1e947b9484d889e176c4634847811a33ca421c5110a1e3b5217fcaed165a0bfc55744cb89962f6a3eccf750fb120d632386208b033d2477685811e9d20be24e84a116f520b62f79162905730945e341c7a64a071a3f8c5ab17cd132e5e584a71765121e5f08bd1094e2eda177c2ef1c0905be0b78171090e077c265407980f224323edc48d1b590ec63ed83b707611fae1d983ab1e111f6e1d883af077236821ddc435085e24821d8c3bb07620ecc6d847d9969210c45b0479182b6133a352c6a50f211d663ac8d6a8f731384647863b0a051eae3248e268a271eac28885131e591eae764850f1da51e8600f83988f233ca41d58d8e8eb30eac76443bb9eb60eec6cf474d8e9a408c6b281fb1d451d3675f8d6f1d2d0d0e6b283ab1d6908ae7488ddf04563ae2177c2ef03f60d0a177cee705de3bfa379cb591eae2d8a35fc02d00560012359cd771b6616046d546af9afe0e846c046638cc640aa352c3b9074e362a33cc5ab1765198e81390568b970df480d45bf96e2127444044ef89de421a2d6c91116fe12645c444df89be165624f91b889bf18d426f888326a212745bd44ef86fa168c20a80490e3a4b1c04443238646128c51544c5898a128c24d882e898b20ac24e89b4895712ac251849b10bd12ae568849d10b9122e2fa91e9093a126c44041d183a22c3c24e88668607212c24e8a4a844f036c57f4213893a126c442414b84021aca071c5f508ce30ba03fc5991521006600c8ab901c6006403f89990c0e11dc18192290036381c59140e381c6006455a40e38032006c071814b0f321da41139048840f407426740e39c0e006c00c80e300fe11dc30384ef0c6a17b43058cb90f321e5c1ad876908aa113443784430526218c14389fe81c7006400d807f08ee18a45598dcd0bea20b44fb407f81c601fc00c848b040e038c03f86290036006430787990dd618d42f6821309561314250849910a113b684390df01ae037462344ab81b6057c84381b7095612644fd86a914d112ae4fc84418d52299a109c37d0f321bac3cd92c705160c5c93f80cd09c6437c0db829d2651081e071807f0032122c22080e3003218a400d860f0f321e5c3cd898102be081c0a082130955081e31a84991546081c61342138d321bac27689fd130629ac8ae92ad2482084c05a82df01aa0c043f544ed92f227e2255ca7912f227c2220c0e300fe006400d84410917122c25584c590a6127455044ab89321284428848ba42e29fa220c635267a122c30787a30e2618d42558441154512ae2fa80db209a43d454d81b718f9122e30787990ef21da431a8a7714f2128426a84af1ede4d04426415984e608c2071c01900fe038c314801b02b229fc1ab832516310c5e2d691cc85170df481c40e3803218a400d80e305162aa42c88a991b990a2e2338a110b222a6a071c0190c52006c559835480ff0064071807f17764cbc1458a8d05c310bc540428b893e09de21a8a7c82b3006c076c6291cad01fe00d80190c5201fc9a28a6e80ff006c00c807f01da2a342338a8881db18a42c98a6e80ff089400d801901c60a2c31483550c1e164c42787990f421e8c53a8a8d0fb61f644fa86af0e9a1c4c0c384c51faa0c6c20d88eb030209dc35380ed21ae19e403f80d10916308c5458127061101fe30787990d5e484403f8158851718a49978a7f1cad038e00c80e3045f40dc8f94227a52a4d8a071c01901c618a400d85ed0cbe1e6c305835521ea118c416414b8c1617d44be90f481c716442c98a8e8033038c00c85f700362984305828520d6) (ReplayFast.packedGroup 6 0x141e0668d1889f709e443342338b3226fa097c12f265e08ca0b2c5ed06aa2b8c8c586091f36160a097c607008e08cc0b2864d025e169417d857311e504be3038165003608cc8f2860b0f3204bc87685ed23c6104e8f686c8825f04bc0af41658466181c0b2412f918e0e0c1b8812f110905960c880db20f611dc22a81650366169443243ff8c5229b21eac62b0c52456492e43078bda1e6c4848e3b10ed08ce00d85ed04660f548f2860b0f320c1c91d8dcd0b2a104a183c58d07fe0ddc18343d58466118c023801b23ca182c3d187130a0e0f541bb8d110bca48ec36185091b9a131431f84fa87ab08cc283801b23ca179c1ea8629121a37322f3d1e50c161e7c39f87990bda29b431492cd1b9a21d444a85491169141e2c683ff06ee304c68843ff8b32163c1eacb7708d22d1a119c01b0c1e1e641ea823307fe141c8db88fe8a0f0ddc2c68307860e14221ffc3d50036183c3cc877923ca1664283862907fe0d52283c925247647ba1eac0470036183c3d1871304660ddc2398d110bca479491d86c30a12478c31f8c2f07aa13ee55281d08467006c307879f0e7e08cc5ce8b79173215245a542338036183c3cc85ed218e4b3411944e3a2922d42209c82f11050f56262928710890cae3148bb4863b163c2cc8b76862710ec8ee42cd85f20b3c33040bd83de0b32023c047265e02f2170cfdb08a507962f2935508a502f6023881b008e08bc05e830b17ea006c16781e50b4a4794170912a83cb11ec7f98377062614242f385d9256a49f407a83d2817b011c11781e508c60ddc167831d017a18fc90d844d0efa190c86940bd817a1422170d0ed0bda46dc17041e5808e0ddc4188bf5045e006c167847b063a0acc19591b703c90cae05e86c285671ab48be826305650c763d98c1308990b868f186c8808f011c15d864b008e118c26342bb88260cac5b1422384460a3c1ea4047808e08bc30382bb0b4a1cdc82292d9059e036c0c788990dce046215dc04717ea08bc0af82f9059e036c0c7816702da1b9c6e8427f851e4cd2023c047045e09fc27082bb0d86305496c85a505ee095c27086c30c06441c1b88ec104c6419482c831c857708bc271827f808e09fc117804717ea006c8f191b711d2096c35642b3a2620b0a0f2d0ed23c630bc2f991d308622f6a05ec25d03c9011e11782bb0c06141c17c80470b4a094439b8263017904fe33a85b10d0615ec2da807302de105c83040bd859e036c0c78291027e321a023c50705f2181c1708047208a18fc3304047845e0aec283804702be0be406d818f02da4a742708fc121864cd4111828e808f0be430184e11cb6064c06382b306160adc13280bd253a13ec31d81b5191e42d402345078576138428385a505ee096460a86c28a7b0e5429e45898c5e087c1ea4507845e0aec271c01b09c643b45fa91e3236e0d5227dc64b0c8a4194861428f851e445a111c60304c6099c7f5822289c7180c146830b0d5a45f41318d5d0b110aee1178607117e0be415d85a504a20b3c2b982631d3209940f242bb85c222fc303822f0576057c2b984fb0c7e411427182f90dce492227dc8bf05f20b8433042bb85f2192c72d80c705660aec15b82650ae623cc27d85070bca35a422944fb8c760e0c27d81b4917f181c47085a5117d243e2178b9891c32fd430391e305c208bc00d88e1236e23a2479c5050bbe1912474d0ed23ca30ba470c2f1061624e43d985d91ded22fe45f9044908b4c6c61744e39ba6141205ec193017a4502216c59512190cae2348baa863b0c7419582c485c30b3c1174233846621fa117c2e1085a138c4cc91c500fe006c2f6822f0d9237343cc832523ee238239bc5a505f218bc422442d89c60b8403f801b085a057c39b822f06aa118c4749127019a314c53f48e993f64cbc4f948e194fe183a422c8c706e20e0c442821f04a20c7492744e389c610b42fb801b0bda182c3cc8583108922169118d171efa009c2258b54908b2e6c99986c8904f163c4134609908a127c24c89b489c70b8400d84e3085a182444288c706ee244c2fb923b11c1221623185f723c6221473a8c52910b17dc2f68ced0f321e6c3759235108a119c23589a48c1310b42fb923b0c1210c444288e1a3da33c2304c2e109c610b400d860922aa231e3619355239918262fb86090f36258c2f691e302be4ce442288c7136a126467848c7893e33c2442c58f173921164e78e3b136d209e2cc8ad690370ddc41844e3803617dc2168a37263e206a216c99905c101fe2c7807e85c30b841bb84e312460b841bb8827106247145dd842d23c60c9467848278bee10b41708377104e118c491801b0c161e643758845118e17dc30587990dd648d48f184c5250e3732422c5f7003646c440dca61211a2c62216c82708c60b841bb88311246006c603860b0f3210b442288850dd60ddc00d881b118f1b0c2f291f4904f0b841bb882709c71b0c183c5e509c6139418340ed81da2982442c8eb101e477c47948458862236a413c01b1246209c2fb86090f32206c37591e3125a24f4262928706a920c62b38c50904f478c2f6860f0f321bac4228831110a24f44c3882723be25ea442c961106e3e9c5304845917a23b44078fa711e50c1e23d830690631bac2f68845127a276c41891df136d21164228a2d259a298240dc5f723c6380c9998dcc885b)) (q (ReplayFast.packedGroup 6 0x350a49ecd6308ba3502419c833040207ec70a4925924a117470b8e1b1a8d0afe87482be9203091c14048c5927a231413a8900927b09e49ac493784c60974127492d82721d8a492c89b1d3d20d63008834924731fc794491d885e4d2a097c12f12330df46424915998e0a7230fc5650c3d244e13c8275119124369708e8d0b7639e2484c21f2441216627281b11a210a3e10f828e823b139406d831681df15cc89c88590b4a46240d8802701ae03bc0c7811c91ff11e47ef4371889a0dc493f485985ee16940ea885920890e0e2d281d507064112272c5a509ca074c28441b18bca441c7be41ab835606c2479c477265a3df41b8844c91d3036c1be90248d5f4ba435748e1a4263fe4206453d8c0214f2466c49d1789230646084e52161231e26d8c3a918331cc93f8af4917f13b402348b58bea28f2441c59b199249d2440c5f10542348a43bc5410ade3a9a433c28110cd141e90b8b030a0d219e0c685751d4d21962aa882285670c2c1594863a42e2e0a29ec6471f0507060e281c112cd0d2e0e29164858b19ac23e86010c4615c427386410c7218fc7eb84550bd2110c1a581ef0a7a0b121a5c4450bd23df41a5885980961bb242bca61038a29840e588cc90a7057412a41b183624b223b3c5ef0ecd10b60e588531fa617bc21648538b3e48aa422c4eb118120c687e8414905f087c94f47ed84b648e229ec26d0a7918368b28a608b2b4c9c9224507a356036c2ca40838106442a242c01905c31544170442d8cbe3e1c41642e18132141c9078099031e0b84325897f01310b8604c89b301320be421687990ed218342428f6f06b60b82306c0db013110b6307860b0bee10b2283c0e3036e141c30687ed0b2e4a047cb47ed8b3a381c7cb460d8b8e174483e45078a0e118c07181b70132165c87a860b0f321da451484f88a0f038c0db92b10a0d1566012911c8a0f038c0db85070c1d14760ec80e2885b2abc2338a9e86bf167c44041279e8a146476c40998032154409380990a3a16443148b2110a5049e18380990b2218a4325842d188a049c2c8862910a6218c1af85f723d2127442c4127a1ea049a216c42d0a3b026487a85910c52049e1818dcc81330c1c24285a7116e049c04c8bdf0b2e12844174127a44a2be40938bdf0c16128441841279f5204ec0938bce890b13ac530920725524a94466442d885a121495c442da552262a183c4eb0aa20c1c05b81b725610c1e183842d060e27d42fb80b7036e182c283c7990ed24124530442d8ab2236a183c0b7036e16749728c6d0b3a02dc0db8307055502de023842d016e2e5226fc8571b9910b605b80470c1a011c05b88450ca216645d885f5250637321ffc37908a90d762d7851c816f02dc2cb842d146d02de05b849b0946227a183c4a3109502de42283070ca20ffc42286510b3a0b642f692a918fa205415881cd06ba48ec6e687a90bea1c8444a87ed176a2e9406780b687ff16741ff435f8c1632e426a8506860f0c1c422865109be128c255835f116e45c465c4307908a19442ce8a0706460c1a245c2b106b645a41aa435f86b60d7c8db828710ea122c7398df089bf1674952865121da137a183c62d060d214e1588815230e0d52422c0e300310ac62f682b10b8e171466a483199a21e62417ce072476373240ad1270b8a173483544e986fa4912147c4e9051d084e24c82128e2f1c5c48c479188f624723bec2fb1579055e24e81568e6f0f349954727820e2452330d0ad02d918266498f468bcf119c4b5419384e63e3a071c01b0326011c5fa80e30bce24ac9758b9c8bcf36ec2f384311295179e0e285e709aa3e5c2fa84311755179e2188bde81c72e549418bd9236a36ec07145078f321e5c1ad900a89bf2f346e6442da54a24aa071c0e31761064e51b81930862294a0c9c42d008e296c4738a370c96064c53091130ab232e41af8727144d133e0718a42885b28dc42584a3008e296c2ce88e70ab20ffe8468307a2263732155cc9310a6373211dd1350d5908be2a8855f1191088e2188a3682cb042c22a413f91a2254c8c188e6826709b419b40478c0e08bc023812f02ca138436185a525ea088c8328e990a1a08ec06d82fb17fa09fc3268e490bc2026c1558683089e3fb40998115027d09fe06d8e0e847708bc097816509c2441c36183710b4a4bd413f82bb045e04bc0b2801b09c2441c36183712476169497a84df06aa1664183863d266a3f2c14781ef088e08ec96c874d0b1e249a183cc150dd909fe996821b051d088e27086c306e2441c317858904fd0596097881b0036478c0b283ff044610b415d8463060e036c4bf86411b8110b6231842d060e036c2678454885b057c21644cf860e0bd42ca4307921a122c183860a844717b432f8dcd1f9217242fa8937139a08845214165825e478c270801b0c1e1e643cd86eb0bce43b41aa82230a1218fc0b2847712fe115425585070645088e00d822f025e13848f185e721da183c3cc86eb0f360e0c1b8816508ee088c31c8cfb099e1a122f3c01b045e011c09784e123c6183c3d187130c0618bc1468c8f088648ec1aa85e70a1218fc321860902be137a304c47708aa036c06e879103a21314245922d04ea48322f3c62f2542111c2f382f502be16560c885948bcf0a0443a81d1098a0c8c13a909d085e37e4751814f037a20522cac1b302d9) (ReplayFast.packedGroup 6 0x19cc36a80a3212a3b346568caf23f63b3c20d84b908e210dc18385bd080e2aa43198a4c889712e4767440588f6112c1fd84048897112c76385e3021a35ac01892090cde1b3c7b583611d920d043488eca8bc70ecc0868d6a880b112c76384051d9204343488d6b1d96177e1d980310b6348241fe83411dc910162258ec707420cfc06d810d1b6e35ac6ef8031241210147724533820e39b2284c0ff1c3901f6202807c8007117400144b5882e3b2a22bc45d01ea38721c7c43707f63f02000c0530e7a1ce43388065000201821bac3fb08020fc4765436f820638720edc1db1d71051613881bd0c6a1e640a287a2846308c468286e085c71944954427d82d608446164267a1821ba4840828705f63c54716821104de0b8c8908125030649aa12bc2670a69068e0ec82811d4d05e60de82710c6a1e143c681458dbe1bac389823704420a7437d8289208103ae3868d0680b317fc30e40358b1e30ea014c5df221216940148c730a060dd403583f9187e026a014c5a5005200d4280823f082900d60148263051640b463785e30bbe175c2f083fb044a14241ba836f17fa4a242d885b500ae016425a803504ce1a1c344817b2165016613185b500ae0fec064823d0d0619d420b80af0b761a2474a867b0d0e0d1433f817b1a4d00a62ef91090c7a0a2c2d2802904ae323419680c917fa4162014c5a50a02105402c828b192a1694280863d044a103407581a3005204447308333071d00a67df905b07ba4a2432e8675005202bc2da86890832067c136845705ba05e434540eb851632542f086f70a6501661458c950c7a178c2eb85a501d60cdc02c816f21fa00440a283570ad60e3c00c818880b318f41458c950b4a089407583370a0210347df83dd00b2068c82d827d071f178c2eb862f21fa05141ab856b003216cc8078d0e84fb4a2432e845704fa00a42da82dd083242aa0d1c26b00221a2202ccc950a0210347df902d18de16ec2d4867519be322466d81a319ae004402c833f0742255c655872d071d03ae280840d1f7e32548168c6f04da0ae41348ffb19be322462c8cdb1956146405680ea82df05bc2bd46f3810e25ea36ec0a50f591426284863b0bd5194e2c78599168d0afe15f8e228c3f211c09e42338c161e6c2f68dcd0d8a08ca2c3c5872535037e06f8f7c8b0f161c94c88a712e9161e4a8929913c9160e63489e68a6716ec33a44b18c6e46746e644958bfe187a216c4e10aca17fc36e826b072a14ca1a9c54b04e6078c9559234849f09c412743439b923c3219ac273049d0b1600d92b8854307140e786e11f921d5c11085d1196d093e0de8231066a3e6a10ec45908be391a08fc47d043a48dc08f869f0c820b1208fd237043a11f44c6811f0efa065a0e0c3ab03e9047e91b821d131a0764127830f0542047c0e08a730de63aca150c30f050220ac96e83bb1e09047e127811f022226340ec847d050248dc10e818306a6190c22a82a1219a0d0c0e1842c86a711f4162cf1f032d093e4c6923708fa17a42f085db05a6125439383530d49087691b898d088a17a410e82d30cd6194c32082c5049d12560ec82810de63bec75781c10775093e0af892c843b48dc22184450bd21794127849505e61d8c09c9111043a3ff224ad23702be065a150c28106b61254150842d90561d341ddc913120d0a865c883bb0542154c21681c509f24acc3b784b123d510b62a982a12666160c2168d4c87770a043a6858707751d366c283b91e21161e139891c892b07641408b910de62da40e089910b823a92127d23708fa17a42f085db049e1d342c384948e9b110c2f4869f0c8211541bc8f7d04da46443b1924f1cee057a24acb4b08622d8a127c98d246e11f43a68495049e17bc2f8888108ca28f23a6c5e90bc2176c2c3cfab08220a940cb424f873e047c0888443072a48dc23e898d08720ea43b8853f0a4e09841ad89730e9a0d0c24a84650b52065c17a815f02d6093c0928211132e26545ba4495873e047c4c6847d08860e5491b811107521dc44b982610b5217a44a382f30ec6093c09282110b0e20ac5c38bb9092a2f522c3c98d08fa48dc221839f072a047c4a38111075209843b88973049e08441ad853f0b5220cc2c38ba8823f11f42228727023d251e08881d90a420d0a419c47d246e0e7c22183950b52263422280f1032e3f8c0af8385008a01441d482610a7e149c127874d042220cc2c38946932f161c53081c512691d363a683ba86870d0c1dc83a71ac502f62f485db017926565d78ca31741241e4838273133526462f781c109f21dbc3ab871313222bf49808b0093233af4771831a931b11f4011c4430bb6179438b85650dba11142f485e10c3a115431f80232195262e51386a9159921160ea81d3004d07d635f806083cf1af4785419b9dba116c70f40a1833602840fa81e6840721141018a13037a266a4c3cf031dae07ec6cc47378e6e347a36cc6410c7e1b641404851889e115422288509187441422941c18382230a415c82b1761260e233915e93034d0c7d7497f8b4644324bec5f120f125ee06d8b03032205b24bcc0db20491c667e187191a1125ce3d88c9692cf14941cd4963836e258686f8046929f06dc8368046927b105c1fe8488924b4064391845f084a34a4851489b9e221af635e8e2f08b238aa419c925106624f40fa889b08ba))) (q (q (ReplayFast.packedGroup 6 0x184336866f0e46407c06a80b1002a02cc013875f1c3a44e428680f10c2a4244077864c807f012c00483cb00d500260798ddf007e0024763840b07e10026048814100fa002472a8ecf02f6001c6fb80b51d9a32843479019243238746df8064812303cc6ef809300f900fe0798ddf00fa00fc7678ecd000e37dc76484590122022c1fd840b1d8e263c95785ce81233b3c7668ec9000e37dc0048e55016a03cc6ef8141060e0324763407d9d9e0f7403e406581f639b2004c0091d9d00367df8ec8801303cc6ef8ecd012207040ae8e6d012e0024763840b07e5002605684b902ea062c35c86930d6a001c6fb8ca10012003403241c181e6377c1ee807d0127001c8ff8c04812303cc6ef83dd00fa00fc76684b90836001c6fb8141180a0fec2058ec700760ebc04884370e7a4174823871b0e8e485490c836106ce11c47648e1d067a02646018e7b1d820c32048cecd01e6377c0a083dd00fa30142058ec7075e001c6fb803b07f6419c25c841b024a024c04880ad015e39b475d80fb047a325470e8eb91d22116c0ce832f087a055a03ecd6b015201f204bc4bb067a0d241a78ec71d920e8c22c809681e703cc0c08e6c81e70f740e080f31d9d07067df81c083b748647db921483833b2476680071bee03ec70e8ecf097210640bf83748303001c6fb8155829a0112079cd6b013a01f67668ecb000e37dc6b5802d077212e420d80610cda19dc3918703086e0fec03e8ec7242a0fc4764407d9d9a12e46b583b90836001c6fb802d00c219dc381838e80a335ac76683b9000e37dc01680610cda1d6c25c841b00a23b2422c84ac80a303cc0aa404580fa0114028822b1ad6060475d81c1155a0b2c11284068383060475d822b1ad601f40228051000e37dc0e080b51caa02cc70e8501045a1d94112822903b508b66b58051195e0e7c3ac83b9068e3b341cc8c8b088e155a0c0c22b00fa0ce41158d6b00fa011402880071bee070400480b1014600cc1c3925b080219c47659085034e3b3c75c841b04be3b140c092fa845701f4022869d01e63b42022c0751d220114115822d04b63aea022c0071bee00cc03e836f008a07040598e1d00d603ec1e58e6d1d9a130c35b81751d9d0dbe1da8d6b00fa1d9419cc39f18fe1d620e0c0071bee00cc0e08ecd06de0fac2028d6b0672496a203c229217e3ae21dac075076a096c115440580fa4bb40e08ecd06de0fac0038df700663b2406a86970e0e3b3c22c84b908d90fae1d385231d910dbe05180071bee00cc7658401205d070605180071bee00cc1b78d6b03823b2c3bb8c1a83830dbc6b5807d0146001c6fb803300ea0f44764833903810dbe05180071bee044c73681031c3a0dbc019877486df12f4767407d800e37dc0198ec715861f846b5867d0d2601f41d78ecd06de035203ecec7000e01f46fb436f800e37dc059836e80fb1f8433e86930146328400a807c87a30ef434843b59ad63a4475d8c4914490dd60599074860f48549398ca082b7387405990a2820f116422f836f1d9903ce2e085b71d76098476940c3a41243dc49e400781ae10140038e1d01e61322003c0071d8e101476680c3073e0ed408340c39d9e030c72a84051d9a035c25b845b260e1e2a061c15b080a132406b404f924a3b3a003c0071d92101476683a701b6035c25b804f1ad602a4061873d0ce21d1c090925b252211c46ef8e910c0e36dc28083730ae9030e2028ecd074e14b41838dde809f3b242028ecd074e035c25b845716a611b41b987450e460ca42034007880a3b340038d6b078203d470e848907a22d4a003c0071bbe0dd42028ecd0772496c33b8703013a035c25b843708363b3a003c4051d9a036c8008db708160fec7658417009e35ac05483b90a5a1cf439d86710cae4a4403080671d22001c64a823f07d62ab406182ee809f013c1e0806a8a5b036c6db84051d9a035c25b80a90772114225ac40b1d96105c1cf83c11ad602a4228872f0e7111461fd840b096a10da203cfc11d950e1e92d809d158105561df8ed0800302b400041219da20e1c6b5905d0ce201840338007155a1d7c1308512820f14b46b540d7819a101476680d7020e38741e884071ad602a422880db0242288443c8183091211b43a286d5203219cc7aa925b25221ac40aa448988b63b3a228c40508963b32203c0d70a590f461d783b91d8e35ac027806a820f10147668107077203d46b54107880a3b3406b80f31cda130c5b140d7880a3b3406b83d11d8e101c76483d308ae041a203c3c71ad6482433b8703089624f4765921307e214941fd8ed3083a1222083c40507a23b1c06b839f1d9a101c76483c71ad6041c904440787a23b1c1cf84051d9a0e1c4c783d30e521b5423684c30a650f4606b839f080a3b341b98449079a0efc6b58ec9060e377c8e18db6860f0c1c1b5c4591d9d0c1e92d81078ce61b54225846c81af3b442028ecd01ae3b241e883d906ee041c07a8e6d1c3a130c22e8ba70aaa24ba06bc40501ae1c5c311840713d9035e06d80d701ba3b4420280cd195a0c1c4608377188e36dc1f891b707b611341b5801b23c6236407a8d9d146a1b5c549430781b63b442028ecd080e0f6c0838e6d09860c1c7df8451081d0c1e60283f111b22e345c38651060d101e06d8ed1080a0dcc2248369182a0f046ef839d073e35ac92d86770e06) (ReplayFast.packedGroup 6 0x29434d90470a5241c435c867300c64c142c7859b03f225c413181b9042e3ba2028c3bb007e0a040288efd1df211ec2ba4051877600ec01f860f0f461c4c027820306360a0416b829f00a215d46758f13021e041408b8dfb1c62361c15180a5208e1ae4903806386aa053c2608c3080a3143430787a30e260c6c3cf866700a218c46758ce30b860f241e18117083a02b466c8cdd18123032028c39f0c1e1e8c389831b0db605cc17e879f0cce436c3cc86df08f601441aa85c3098210740328c5500c6015c3e78f9f0f79018e056806280cb02b43e387c900c71a343d6870321fe10da028cb9125fa4c641b9844d01ee02f2027c3bb03b20a04433847b1d4500fe01d904b031a194416b822f050215441dd8cd30aa219442af88ef0b3600fc31b86f1027d00fe0ec8e9b007e07fc0ec8e9b0a0e00fe406849d127500ee01d803f112e233a01fc281111a07642c388671d360b5c01d8c9b17d200fc0278050807f31d482586371f22340c01f87130dca1bc4108888b1966427411b829d051a0bf40a682e705ea2194457404f80c6155402785071045013e24e893e80770a040ec888d0b0e219c43b8be9209600ec032888d0502326c03b807d009e371c472404f896e0e7c64d8dc7142e1f4c3ea804e80fb25d46e588ce80ef27bc44682811d360b5c14f839f0a1a01dc4858a171b9201f4366903b041e19b405492091ac241a203bc95f09023a8c25b829f073e143403b849d08e21d2c80b8a4900fb372415086cd2176082203bc4b700fa372415086cd041e01c4029807680fb141c42440779b920d0c366870d041e427492880a902e610743d64065911a07642c3828110ce00ec25b839f17d2412c4f289510ffa1fec598804f00c7233428388ae809f326c31b91ad11061c4c36886e5083a42741078237015205cc36e8077001900ee14081d9111a161c433839f19362fa482580510c6e00fc02787130da21b9437889e514b225445eb909d041e08dc14e8431030e00ea028c8631139013e14081d9111a161c64d8be9209618dc7d98dc7007e1c4c36886e511ca25d4528909d041e08dc0c38ac2808b371c306403f9216285c0988b30807700b41c34009a61a05dc744400784c24af2000cecf009e3b1c02280011d96001c2008ddf00960fec0048e6d214e395401f8d6b015200ec2468050800f00fc6b58045073e001c6fb802d0152018433b870300023b2c20b803b1d9a112c21b404f808a0e7c0038df7007e35ac01680010b623b2a01dc045073e001c6fb803f1ad600b401d80011d9601cc1e183bd1da23b1c054920901860ff41a090290cda1c541f485551d9e12a4371404580023b2c0228ec7007e35ac1d99209018619b438a83e91eae3b3a022cc7f007500fe01d92ed007e001c22a403f8012044c736403b807e0024736803b01f61d6201fc0091cda00ec01f80a9008900fe0008ecb007e3b24194872d0cee0024736803b000e37dc6b0804581f635aa01fc0091cda00ec07f8ec906d63b3201dcec9001239b470e803b007e11740898ecc807f00ec70e80011d963b2401f8329001239b408983a71d9900fe0038df701661ca429480648077387476480011d96001c6fb8d6b005a00fc3ac803b065100fe70e8ec908be3b3a01dc7290e5a14a433b8095209d00260038df71d9e05d40c080ad097a377c01d8ec7008a0fec60a814103161ae482380091d9200fc0ad40099d9e12f405681811bbe00ec763804507f630540a0804b011a00240c180071bee0d1c1c28c87009e38743ba802d0af1013e37380c1244622144228908808b06046ef8009008a014c2bc40459d9e12f405680011d9610840ba8073000e37dc03190630f5a411c0a081431caa0114764803f0eb238740279010808b00ec7638ecf000e37dc8988e1d2432305c766403f9d9200fc3ac83a7008900fe0008ecb068a19c482e80ad000e37dc1c6804f1ac235aa01dc0090302377c76784bd00023b2c061857880133b3c25e80ad00023b2c21080071bee0e7c0048ec700760d041fe8c4c80130024764839f0302377c76784bd02ea00047658073000e37dc1e08d6b00a600fc25a807c80130e7c0c08ddf1d9e12f4056817500023b2c1a280931d8e02447668459071a1ca482e86bb0e7a00243da409380023b2c1a28ecf097a02b421083fd018610dc6b5873d009e41741c64091873e06046ef8ecf097a02b40ba83cb0792048435c873d0012062a03ec1411829013e0838ece808b040c766403f805a4c3c8478ce8801b014c804930e801305042288c148003001c6fb800d1cda00040aa8dde800301f40068e6d1d9e12f420d803f1d9202b41fd8009008a1a4421b83c5000235aa01fc07d007e3b1c1d08419001a39b405683fb1d9e12f421b873d000241740278d6a80fb003473680ad1d9e05d425e807d03160504045801f07e501f601f8ec700121ae433892091ad601f49858ec880fb00fc76386b90ce248246b5905d1d9e013e083898e808b00fc763839f07421a44764400d801a00242848009009e00fc76380451ad64824336901900cb428c767404f800e37dc0598508808b044c004403f8012001c6fb803f1bbe0f4476480450146053473681131ad61d640fa866d01fe013c70e403f801211ec20581b30096022c6578349064e39240038df7007e35ac016814100120f4476483ab0152)) (q (ReplayFast.packedGroup 6 0x31a0aac5ed0961054e2c8843e82a315942168ff70b4a4622014c639005104fe1458046824700a419041218be21b140de9122817b09e405e4117a3e203b2083c0df02d504162c98ce081ff17e42a7911881e7165c8b740ef81de167c0e58275046e17c4079829d029a054c18c40f38de21bac31b870d02a24272077c1cb0b3e17c437086e506623f24388829d052e42742e6814f0c6d03a61b983e720023912072c273037a437411040e18b2e15540e2917509f1034e0db88be819335ec30d8d86818b071413c820f1c7e1b32061c4d50f01030631782f5227a057a02cc56500b102f631b8713063602d60c18e828163165c2f7865e815b02b421084291ec502b67b084231ed9029625185a10cbd025e289921c812b00cc1f64093a52a234c45e81cb11dd02460e1895313ce06f452d408d8a42061c101407d8b0e3ac203bc43115290196858837d03c9018e00d8cb880bf13bc1be85a308ee0374582805581121052028c5f50036260c1ee8fc6809f0bec043827d1e2900fe1c584dd0a3500ee34a8ab6806f36540fd8efe805b475c6ca40178be213da00ac01b0cd1003e2cb81c51b961734721400d8b5609e43c140038502076400a8017007600fc00192a9005a3a6c16b829f10ce0e7c75388770b2e150c00684f91d3a32ec3c3876f077e0f342fa841d0da23a7c6af88dd072202a4104872b0e5a405c33b80c4801b4aa40168597001a13647cb84f30bea1dbc36886e511ba08240cf81ce801b3a6c16b829f1d4e165c00785c70bea13cc3b787690da21e14896800d006d003e74d82d7053e3a9c2cb860b19621e7c007800d21b600de10788dc805b09d413988d6802f00540018597007600fc0ec8281002e00dc0168e9b10ee3a9c16b829f009e12bc75185c709b2045c65d8cb1001a357a027c597254a179c4b7402d8b2e00b201bc1d9007600fc0018597002a005c958896504f2219c283882512da1274155402d84f231f44b2401798fa22ea00ac1c30005003e30587990ed23a6c75384f91f2e0b5c26c829f001a357c08b83c702023a8c74f845d1c2d0036286841d015230249048e9f0cda14ac81d81ed1d1d000e01d803f2096076414083bb009e00342ba8003001e0b5c14f80151cce042407e81111bea385c6af80170bea119c22e860b1d3e1e8c1df8713063637c45944017805a0e7c95d85290ce602a40304015a09600ec01f800d0aea000c1dd820306361c34387879b0c1617142e485f5002e0054290858306361c3436485072335005e3758016801f0eec0ec82811d3639bc101831b0e1a1c3c375879b0c1617242fa800f002f033414c8a3c801f334c0ec8e9b08c6003c2908015a5fa2e448d986c8801f07640c8805e800700342ba839f0ade143402783bb007e00ec0ec8281001e00dc02882d700aa357c001930f0cda19bc391903b0d9e005470b82bd01ee3a3c6fa81ed002e37cc74e83bf0ebe3a7a00ac39f261e19bc367866d20324c4c36080151d3e0efc1b28e9c800700c40168e9d1bea0efc07b8e9f0006385a02fcc67016d01560c184c317fe1482028c50d03b23a6c6bd802f014a4c3c380866d00021c8c293852b1dfe3bd421384591df500de0c1846303b20a7c2fb82d70c163a6c0918d7b0f46080c0668053005e029498787131c7219c418a88e312e21f440b9859b262e217a007c00d0aea0e7c2b7850d0776076414083cd078e003c74d8ef31dea00f401b851f067e378439287af2539003e0068575079a013c2318164801b013c1dd803f007607641408ea71dfa33ac10182d7053e003402a805100be38c4031810b001e37ea031c1d91dfa017c0c1846303f2046c0f780db263202da02fc2bd020207e2007c1bf03061434231904b01c202cc151811b0d361a8402d901f202e017c007860b00c61e7c4b890db037207b4106400f8a1a17d4007859b1389003e31b8fa50f121b4420e80ad001e0832028c29f19d63bf40ec8ea708c623244718887039201446c3810b020237ec71880b305461a6c80f89310bea373402fc14f01a901460c1829f1dfa016c052805100be046c718866d019a05c480c927701ca17d4144906a80ab0a0401f83bb1dfa0b5c14f81d91d4e080c01d831b1cf21c3c08480fd02221e6c6fd8e311b0e182c01c80b30bea03a4294867300aa02a402f4055807e0a041dd8efd1cf203f471882d70076013c0ec8ea704060034286829f0222361c18d870f0f36182c2fa81091bf602cc07486a1202e07a476182b71e0e05f48238055138a06f476d87d101524c5a006c1d91d4e003418d870f0f36182c2f989e1251a2952006c29f19d63bf40068d87021604046fd8e31054605c482386b900ca253444385f31b9a053c3da406583b23a9c03289e1037a2952032cefd1b0e042c6fd81011c620a8c34d901f016607647538ceb0be6018c6058de321fa4bf494e40638b36034c0a78dcc801b060c77e81d91d4e118c02d8053005e0294028811b1c6203340b8806303c2098c774807100ca01dc4b88a550b3617cc65885af0772003203bc19d037a27842f9854d1c7a41ac3cf90210ba21cfc1ae4065929a221c3b585f30b5e32c2031c05b03f23b0c4a682a70be61992028c29f057a2fdc761404f877600ec01f81d90502183c3d18713009e080c18d80510ade3bf46758f1305ae043c0828117053e37ec7188d870546) (q (ReplayFast.packedGroup 6 0x35c32486250a7e01d42b588e714b6134c5fa8a5301e60be417882f71096281c4bb84a10c5a0d7a079c0d700c6239c0f1864901e501d60318a2717ea0aba031c12101ae018c324862502c2062c2b580750296252c1b98195886224aa0c5c18b024219245fe86248317052c0b0828502420d6c06b80630c9218842ed818b031e06543d581211ff21a920cacf0f10fe2d8c2508faf1c1a16645b48d731695062e7ef870482c32fd43248fdf0c4a05842b58a87086a2aba0b0cfdf156a035c7ef80631bca23d20a5c195212d048632490e480eb0a140f18353000201d417b871923f2278a06bc6490c42176c06b844c81c3166c00b40d781ae2fd409080630c92189429f87ab1fbe062c2b581d906b605840a589e1130a232c14280e082970d6c0d388f1029625320d3c59b06b606f40d390691561069e1428c9f1f5e12fc756418b81ae2fd409086490c4a14fc3d58fdf1ff215c4280818b155625145ae81a713b1062e32486250f5615c427f86490f563fe406b812100c618842eb85db1fbe072478789ad150e166c1428faf0862062a0e4c6490c4a140406b81210a7e1eac7ef81c908ca25644f481bd1d59072654e8933138e069e14281bd01ca3aac1d68eac831712847d08d73111105865558bd313b2052e14281cb2061035e32482f70c42175c68a87ab12b2192431287ab0ae20de42d986210bae0bdc7c58fc126622ff403a835b17ea14fc2ed844f229e132c2d680d7036e07740d3824705de3ed45f140d781ae3abc0fb8d9080f309cc03c41218f562972079c00100eb09a412e833280c7192431080cd2115017e6a78daf08be369200ac07500be118c00d80150656018c0e481b701ba0c7411640dd960a23a402a406380c6163c89d406380be118c00d8bb5176244dc1ad8062802b017c06e923b00290376234807508c603745b280e98ca62c1499f40dd81ba42e40bd91e281bb05847f283730bd203a203ac075090a048423380dd17aa18a42fa80f300be49ea06ec463039206dc03a812108ce2abc1628a5280ab13bc1be85a301ba0152090c0f300ea017c231801b02420f540c58910824303cc03a848500be006c54d8659175d03ce079846b08ce2d4c0a5858f024229820a5d2fd063903ce03a848508c6006c5298aaf1c724ae406681b7039221b497e80f280eb017c231801b00ea033406d822f14c2205409084670bea052c83581b7050e072405b8aed17aa272c149859f13b5048602f80cd0036205431884630b2e2ebc18e8935160a04844e4422f80ea033402f801b0c5208bc2c88dcd102a444a117c22f0c5201d4066805f0036163c6e68815116908be3148075019a017c231801b039206dc0a5858f045b0554521414b88ce17d448a8a5280eb118c02f801b04fe052c11681b700ea138c1178a5f226d08b60a5827f14a6118c1ea805f003605540798c6709c64594117414b84fe294c23183d500be006c0e482a1036e052c0aa925903aa074c11682ba84ff11ac2338b532436119c2358b5325fa0f5402f801b00ea06dc1534075a5fa01d423183d500be006c05b815f08aa0d6c1bc859505460a3c24584de80eb0f5402f801b00ea09fc235846716a64bf405b81b724360a9e1558155054e45948dd42ab94c2459451e427f80ea0f5402f801b14a62bb40a580b7036e055435486f10f46182c2fa831c8297017c231801b18ce115427784e306b644dc117407588c611541ad83d500be006c150807502962e4463384e3135644dc235827e8297006c00a848b029628f449881bd138901d615084631886111422a835b07aa017c00d85ed1fe20bec78f807505461b1c00a848b0e6a2ebc5d08a0116e90a8e02f801b0546119c07942a385460a9e5d7859d16ed0a8e89b91ba8543118c621845507aa017c00d81c9265e0df40db88d502aa0a84427427f80be0ba413f8ba6854311142218845039109fe8b7801484fb0b3c159422d86ee3f420c5c18b0391052e0aa88b51b99018e22a80cd102a290a02fc463045a27ac02f822d08c6006c2f6827d0bea11a430587990f2e1da413f88b700c6052c824835b050606dc05b887f01d311342f085db08aa03a47d582da84ff12745e7849d003617d430587990ed241240db80b708c6018c1ad845508d209fc07489a7143d09fe23185f500c60d6c22a801b0c161e6422684430f2e13541498a4b2596402c47b427d80be118c00d827d09aa09fc251849d16e247a44e580630c160d6c3cc879708aa28e4954900b13820a4c56e427f80be2104965881680bf08b413f82a1111e224424d805f0b7d0a86251849d16e2017c5d0427f845a118c23485f504fe02dc43a881f036e314c066881906461d74676427f80be466a13ec893093a2e8a11bc63518f908b61168b20845f47445b4422d8576485c8f6422b964248ec00d8d4d055a4662114c6370f021bc495b420d8d522bb20a1d1e1028643020ffca61003641220fdc5ef0f1d07d6328860a83d3006c30541cf89a64d940e285451a1900362c7854b001905460a890ca83934bfc02341c18ed2071481941bf8c023f120dcc5651f89067e0db80cd210e011a0cec63f0dd9062e0db8154807f17e401f41818e6e4bd20bed0d5126d05ee1bb885882971644437402f805e052a0bbcb0304fd05d62cd8c4082e3139418b415b800625e44bd88e90365031e18586ad04b6) (ReplayFast.packedGroup 6 0x140c3218603127200c4160826d0a6900c6270856706ee206c3019247051a0b240f781d708f62fe2008c81b09c2159c018915b00220f5a018c567006207a41ab83f11e6214c42708043077a0f142818f250c7e0ff424a89291b8a2ab2021c3770ace07a429883930c0631441ed80431d8240320f4c56709c2180c0f88534806300c4270856722b60ddc16340318ace07a42d484e106ae0e4c2988001002a0e7c275829f1e6a0ef41e285031e4a364c2c683f300623cc41a083fd0c1e0d8c3cf871f0dea199c80b86770432170a0f4c4e1026a159c1ab839f09d6180c79d853516ce00441c98d93083a005479a83bd1e4a098c1f980311dd6359c79841dba1e2268413c88d0834f071448d41a19e4a0e94795419d86fe3df2097c10f0cc5040e09881c524ad03fe86a907281cb06c41b8844e81a710ec3b34079837a01e205ac59f1b8d027e8c08440809f013c385904c80bb069c88d4041928201045e8805d16b21c5c5e38a4b01322a9c14281c50aaa40545e7409980822f4402e8b59013223fc5934099949601045e8805d16b202645e5809f178e134c23c8941001e32dc13c8f170ede033438992d1063602d48f6409f80822f4402e871716b1026602e8b59008244a45e840419496034c4ea8041013e2f1c1718098813f010444f80d313aa01745ac801b06ee027c0668df108f64bf45e08b21174a47a445f8b85230a119c61a8232813f039400d829d0de21e8c04f40e581a649a44ea404180822f1c02e932f16b1034e069855f1281034e0698bc700ba2d640bd8bc101ca10c45c240e580ba2d641bb84e50362451a069cc210c12250204fd1e90c1501760728941013e2f442b1860f0f321da402e8bc7149607148248bce80bb250404f8bd10ac6039430787990dd6017406981b72302292a069c09f117e2f4202ec09f17a20e7c069805d0ae604ba02ec941013e2f442b180e50c1e1e643758a4b036e1aa457380d317962a9c07f8b2704f2017207fc2cf0d5a0c2c3f682b280bb01b44a0809f17a2158c072860f0f3e436c107805d0f321bac35485f30f2e1d0c39f87f3225e428433285d10ba605cc18490d7174a1a9c07f842908c1034e55386030a1a027c5e880d3020622fa069cb271496250413c809f17a2158c072860f0f461c4c3cf90db0f321bac75e90c902e6034c0bac2090d520684184821503d9040e0db8941013e2f442b180e50c1e1e6437582cf14961aa457391330d5a0c2c3f6409f88fa040c4a08063164e09e40ce8aa702ea191c02c8bc71496027c0e287b7085e2b9c6228b84833b3e140bac435178103260648d8282270bd489e410392822f2c21a8bc109063e140318aa702062c9a07dc0470702172c4b040e581ca2f442348ba481cb118c4a080fb178e156c0318b2701ca292a07dc94108c6018c59380fb154e2e942328bc10c8e01645e58103801a2f3a07dcf85178211945d240e58772031204fca4b053e027c23e8285062213ac4ea81cb12820a040ec8553120603941dc8ea2813f12145e840418b2e1e7200fc06d21fa37ac03592d900823c946fe8f39003e3cac21280fb1e6a040c0898e351c2239fc059845f013e15da07dc33f0746076c6e18e3501f639fa00fc06b003e0e5209fc55516d104d64bf8046813718049334073810e459a038c0cd009d01be2f48283053203346278cb5244501b609a8799033a2014037801b00da1dec3cd808280db18a4037809b062200642f6807300da01c42c788010b16171c2e887c103ea1e643d186df0dd61c4c0ba87cd0fae0a6475e86c9052e053c0db813f0f7505ae3148db8813701bc04d81e900de17d43f7409b8fc605ac1108799100a0bdc03782e10ef201cc03886290b1e162c00d85c71002026c32587f708621f9c14591a30f75026e04d8d14844301bc170879904e620043bc807100e6163c2c584d100de258c37586df046a08843e2423580da01c411a427380de0b843cc86eb0dbe01b403887dd0ff21f2c2cd8a611a12067c11a4221a3021f0a0b5c7e30f3205ac0cec5970ef230ac0378a61254a1efa04dc09b04fd05ae3cc8801100a1de434c86eb00de01cc038858f1852162c40185d10fae1f0487d82210fbe1f34317828d0d5a087c0abc1b1191d04d6037801b01070054307406f901204d43fb864701061eec3fa806f00e601b43f7843b02ae060c84c413581061eec139806f00e601b43fa87e3030e055c21d87ee8107202413990e30106057c041806d00e21f8c3e687df05421f5a041c2a3010601cc03681351bdd020e041857d054601bc0368dd9026b1fbc3fb84a70fe9020e151829305f6020c937816b00de01b40848dd681070a4c04182e504be0dea041c82f026a0a8c14982fb23fa0a940f5808303390a4e14987f685471fdc043829388621f9a04dc07300da31bc04d82931865026e6378087207a0a8c13283f501350a8e63781df00e2315c3f48ccc854343ec37e833102e90a4e2478fee84ff40b463742739012093623e8062848f13ac3038002845f167c24286512552294c1178499149508be525862b099d08b6862825883ef0a7497741dd804e488c95341218242009a0e4d1af03b906a67ae83b31b69069e417815e831721748d0828b240505862fe8bb6824304e40d440f3849a426a06bc263056a09a4704407587523fe41d8406385aa018c7ef89ff00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x32ca044c14b136201e458580c71e1e05d40448dc916c61c3484e8183212d067e13886430b1a320414b82fd0dde3e5417341758aaa246a0a5c5a71e1e2d2c48d8131027f126c020407996da01e40fa8b6880f301e40638c650a7e067c48d407982ea246c13f854b1596052c03c85a5027d052e2d1813e80f326b40a58a83144648d43778331018e018c5a2807910f611d40af427f82ea031c29f82d51bfd05d60ba81f58b46031c0318b4b086203a20bac91b02962da45138d0b150d052e48d81750b4a2da42d3814b03ea2d1c2188b5e83eb031c6d4853f23262b340cfd293144d052e0a580c682eb246c063919301d72db45138acd066a26c2074c47516c5031e5b785ed1e1e006c063829901d21b246e7879901062ae2074cb6f01d6031c0ba8b6908ee03a20bacf0f02a7121404181fb0f31031e5138b6f018e0a4c5b440c782a62dbc0758a270c6a006c5b680c700322c2c14f80830f321e7c3d1891b0dd6436c333871304f23af486485c31c7a05cc0ba894f20a1031e0cf8a870106246c3cc86eb018e06dc0de8047051626c2063c0c71315054e43f8127893a0102075c15316d207d413f80eb107a0a2c50d40eb82a62da413f81f516de006c075828b0706011c5a98015036e074c2fa8d01242206c456280cd024d03ae5b7801b02a62da40fa915109de033400a80eb242109fe0a98b6903ea2dbc15080830f321e6c37582a3054e454413f84ef019a09cc14e42a78c6a17b40af82ab06fa0a9c0f280ed21be4c0c57642ab808e4c0c56242a786fa079486f81b70d522b1a151c1f5206a294a150c15316d22dbc00d8a87144e067e95c819f1c7107d65b782a1003617b4787933f0d9207d2150c15316d22dbc2f68f0f05320a8454280830f321bac36486530caa033407581f68543298400d8f0f1b9e4ae471c93610ca50a6600d85ed1e1e163c0b581f59b9a1e642fb8083150d054e5b78f0f090a020c3cc81fb05322dbc0fa848516a617d404187990ef21da400d8b6316da12840a9887e85332dbc24280830f3213ac2f68f0f1686104a149d2cb123509fe41489a884e706f448d40658ae6019211ac21f03a64b22119c90f16d508c61408e9a82b31b243188629022e298204fc7990dd61e6c2f681592602027a117d2ef0d52209a110c62b08fd01f60ec807c843318ac91742158bda4384041420d848a038a104c2f90cc24a2a099c261026507461b9840e82ef00442b9415b8b3207c20acd1810d5229920a2c4591c49005e54f8017148502d615f8bb3016a390209ac6eb0c5a1aa49a3412f841a294a021c04311ad03ae0db84ec811337240758088824f114c873888482470a142fb82c5036e011c00d8e73210d045e32881f081db18ac55f40b59086049a044c1cb016901262cd81bd1a05010e50a89f0806304bc3b840118c06010c02482250476181c01885a30112020c3cc86eb002213844b081b7053a033427780318062010c270860312c206dc024822504760044041865101da048c0af40ed8b3607c443a881903a210bc0a24049808618bc2708603051a17ac02480510361012602184e10c0625840db80110ca208ec02480ed0246478c08b41238c0e056a08bc4c503e103b60248043002213844b081b70ca203b40af91b68093010c270860312c2168c1be823b0c0e0122044cfb902b61932024c415009202240ad815e81db478c0f8405183a60a3a014c02925a5010e00884e101061e643758961036e010c076829d019a13bc04187990dd606dc3548651115a0142076c4e112c2074c02181b70022020c3cc86eb0362045c313802901061e6437586a90956209c3288154808700c4076828b09c2258400880830f321bac0db86a90085047687e83590a02047208bc4e10c064cd405285ea808705dc02140ed8022020c3cc86eb09c225840db80ed06fa0294875837d0c06114c2f08fab1f8d03b600a80310022020c3cc86eb09c225840db86a9115a49540bb8ae2814b17a41418d5108a500c600884e101061e64375865106ae452c2c68031265e04d40db86a900a312ac0f84031a296190c1bb8567051a1ee43b1932f1f010046028835723ee478c00a865114c218a4008896921fe4cbc412401189c201448fb856712c20d5c018801506ee06dc041865101da02941678010814b2984314835701061e6c2f68a0b014a4cbc41d40ed94c21e7c33387990dbe498c7bb85a9042203b451b84031ddd0146270896100a2045c48b85a306fa20c40918281144e076c357412389c2441c0e9847709d1045e0418a530f3617b492681170b36423421a90350cbd0146028864b02b2048c48b415982b20054104415989c2258402881b701061e6436f8a610606031c473897702b2281a104c65101d90146529924b14a613842d1837d1062014488392c70caa13a408791151e4636441d98a2680a3294c04187990bda2d3402892f90b361b2424c8435143d045e52988d5022e01464b5805112d9045e328828b022d026604187990bda1b2431580988107194404141f5845e26c20f8c1550b8a173483e406d80da1b720f6c06d0c9d00be036802e83d301b43d641d780da42f2021cbfb15d900c67fb83f2802307c42b384e106ee004401885030c7e125431d9247103606dc32886030a6a09b45f28dc51a561ecc556888d12b62394467823111f500c6270856706ee) (ReplayFast.packedGroup 6 0x1e643b486510b4e18d463e81b70302074c7168259065a021410f8f7d03aa113423b920a83ab0bcc2d38259010a0cb4716863506b60db4278904309a2162409388b283a706040b484850ca218d463e81b72596059c09980830f461c4c3cc876904de070c0a9835b06da0dfc278904309a2074c2c4895483a70a3431786ad05da382417e8f81062a3f2c59a41538b4e0a341798415047a054a0e1cf15037b087c0d0d03906da06f20c0c48501061e643bc863509aa059c0b4865118fa06dc3b48f6f06b62624099828d0301063e2b681a08303059c17985a7081a0f7460e821102a712441768f8108a504ce09990ed02a504ce0b4848501061e6437581810d52071434c816700e201043cb849d031e04cc24280830f3205a434c86eb02ce01c444a418f8082127426a8820830305a40c781c502ce121432880830f32060487681d311f216440e141d38082127440841c3842a12120c7c4850ca205a400a90ed046e3e620c0c5a705f6021c20a835b0dda06dc95f416f8b4e0d6c205916d09e905a624280830f321da40ff81b70ef229842c8816709aa19447b7835b131217b42c8884b043201020b3c24705c2020c3cc87690ca2059c0e1904882cf091c17082cf10ae091c17084eb0c0e19440ec8eb10aea04ee075851c826717d4189411988ee27aa056c0af1989015e297841f0159013617c863b0c72013402b8251031e099419b4057831e226417c804d031e1be404385e11482015c8e190fc80af077c85481190d0e0b541068486809b0be40c781690c72063c31782f902820c4419b82690412021c1fa804d0af605bc33a85b50d0e1a0c83f805719861452026c18f0c5e0be431c8337041208fc52082cd0676427c02680410bae18ec035810b02ce0494857813b1c1604cc0c082b90312498460f867882d30914867816883a317c43d441bf808220ac67241bd86fe22120dcc2f3238d06a62d282f3051a074c10f907324410146146862f00a1069e3b883d3006905de0bb88c080e31aa486081b700e10196075806482e325f436b8092823b298c1438afa81d711ec1b991ab01d611342f485e10bb64bf47d5900103a103ae1b9847b0b4e11342f485e10bb63eac20640bf833e133405f4055960a015205fc07301d602fc277803186fa00d47e38691006103ae00a80bf04ed01fe00d860f0f321bac8b080eb238a2eec03f8dcc817f006c039819f035200540d380190c0e03bc70381d307060be40db818f01b64694873917b02e2211408e8295017e13f43028305249a34045fd41a980320be40d3819f00e626640c780db02be01344348c190c3d069e039819f036e00d44748b3f086a294c95c8aae833f01cc023906d0afe2462075c5c90bee0a5c4ff407380320b843038073033e063455a8091257101ce07582e1006a01cc2358ab5116217dc250933a80e701cc1708bd881d701cc90780e305c2181c0c7855905ee00d48d2804d105643f40c68575070a06a2039c0eb0036192c0cf82e1006a2ad42fb860b0f321bac2178b95188a450c03940eb8c960bdc0cf82e100362ad414285f7257241ac0db80cd01d602da0cfc2e114b5064e3318034818b15540624113838a044a027c04f04cd05e62cf875482b710bc01a41578946006c0ad405180a2055a0bac2f31a2905460e28e3e828f13b405b40ef83aa074c47940eb9f1a4342063c3af006903060bf845b1981026e6818aec811316ac5f540798fe22f8a01ac03516d601e40638151018e289c060891b0136191c03c8f0f16d22a1c23a8063161646a48e78089187a21fc07789b08183030404d853d018d030601a8b6b018e0b4448d8a270136191c0608b6916160714075861b1c7e1c3454b8ebc81d7031c0df809a8183031c04d86010371026e51380350136031c075824d160d026e06080c7013618e4335409b8182031c04d8da9028d026e04d814781d62c2a04dcb63018e246c29f809b16d2030403c8f0f0c92464c7d081310942216c949887c8137031c04d80c081d700d45b580c1018e03ac04dc56508fa026a075c0eb12362d8c7878b69022738fc098870d210503ae03c80c7036e432c0a3404f819a013a060c0c7049a030458540e981d63af2060ca27150e0a145b18f0f01d221fc08980c1232a052e24c804081832d8c51380e910fe044c0608147834e2da2060ca87050a2d8c0608079018e3c3c865856509c206dc8ca849f21622d2a089c5970b324cfc5b4828b169503a6074858f16d903a62f88f0f25821c340a3891a81832dac01aca2716da163c01a8a8701823c3c62f873f1f86246a01acb6d09b603a4060850d00f2031c7878a270be2246c828854b0b1e05ac01a86370f0a084437885c304de09e458582f7232609440db898a81d707ec38640e981d226c413a83110182143478785b320a2246c2a58883050233ba074cb0b049a031a060c0c1018e018c02080c7093203a2060c0c10082126c24e8499169621fc3798b6281832c2c0758acd144e246c2a589b100f2031c0608b6d10ea392c1fd817881d726c4513891b049e2db2044c62f022501e651380791616190c31d808916d218fc68a89b104e603ac0448b690b462d2c2f891811f9204b6980804081d7190c31d808916d218fc68a89b104ea168c5a58b6d0be216347878a87123606f40758193051a067c2e9804109363e4c651897d025a)) (q (ReplayFast.packedGroup 6 0x17a417a82ed043e041c0408f7c845708a48fe920f0c990196026862900820a2c0328085093600a42f886cb0e9208ac0928f89045f10ec03f422b80ca0104145804d0456021424d8629005217c431b87130112027c75e818321920bf471d8fc91ffe321c8ec8046845729041458229810a0876218807884330bec10f822d1fc24a7a10acfc3013d08366da87db1ab108262f7822883ff00440e2802883f701e4253807e816f126424d80b680c30e7c0304067873e019a071c39f01c5037e1cf80de806b0e8401a41f7874e00d20fac3ab006907c61d6803483db0ecc01a41eb876e00d20f2c4350069077e1dc803483ab0e2401a41d388ca00d20dfc561006906e63578034833f0bcc3b1402f814e00ba0cdc431017d063e24f80a4831703ac01a8b3f216d0626020849d00e505de2a98034828b05140c48177194d0626287821c828b0514653845b1ed1060676f8bb282ef066c22d85111ecd05b6187816905fe0814253889a82d33c0472c848d1e09059e42a881d03c622aa03ac0750069058620c84171b4505668ca802882af16440278079036e052c68140dd85e6169423b80dd01ca4a5c11a401180222fb208ec011023901f6008807c82ab00440b0415380222fc20a3c0110b0d04ee0088b82826b00443ec413380222fa2097c0111c0104b6008888c824700440c4412180222e4a08bc01122fd043e008920281f7004442e40ef8022201a071c01108dd037e008847081b300444de40bf802228d205bc011171902960088948813f00444af409980222772044c011167502160088b9e8107004457d407f80222eda03cc01117c101de0088ad880e7004445c4071802224a2036c01123410196008818a809b00445f9404780222aea01ec01113dd00a60088a628037398c7a8848d1e9500660448078802b09e453d4011807a00a40088041005200f400a80fb036e01c400c860700ca020c3cc86eb025e1e6c2f6822f01d9006600a806d0051005600c923b00e22c8401480830f321bac01e801b028e00541aa81b7008d0066014827d0031011e039887103ed00a600c8071007a006c0148607017e0ddc0758047036e02640428077002a18145ad87990dd601fc02680a509ca07940d885ea810b00f405f80eb008e02640db8071003600a4042815f002a183c04f8076810b0264192803d017e03ac02381b700e246dc8f18084813300f405f8071003647dc2b38015013208ac23d8f70813300f499780be80ef294c5308431146221ac03b4085803637340f8908c80db0064038803d02be1ab4185828b247208e402340198c0e01c400c803d0c9a01b40428099016e169402381b701061e642f6813502b230f443040998b4a181c326801901061e64375879b0bda0a2c0208047036e3ee4076812e810b02142c78b38810b01c42c78bdf0032020c3d1871300523af401e806d010a061c94240858b32163c1458b9c80e7011c0db822e80db01c400c803d0052076c05b829b0032020c3cc85ed008e06dc0ac8047036e0a6c00c917923160214036407180e201ca042c0830f321b7c852811680db011c0db801100d901ce01e8047036e00a4020923b010a0064520934d013216640398cf513fd01ce2cc807281332a545ce85f71a25021601e8041008e06dc01480830f321de4008806d010a29849328a5c810b01042cc923b093601ce00d815480db020c3cc87790dd62e7451b8b990d5238f43998adb04f208443568b1680a7014c0364071807a03ac05b80be807b01c400a803d176217d43408bea80e301c4014803d17d6290404c8073156a135c3cc875101d600f40428b94813300f45208bd9008212645f5858f013102160df8bb080e3181c00180850032020c3d187130f321a64375803d00522ccc52d8ebd00e2060c5798c7701b2169c96d81b9043e07aa042c01901061e6c01e85ed025a2e52014c085006a10d4014408592ba006c01485ed01d6005430787991256127c0b540298052048404280b781d6181c0bb40858052020c3cd85ed00824c044954029803200a4042894b1332043a042c0290032239c087808501d6037c0714085806a067c2ae80b6805300640428121005203bc0714121807a254a087c13b00e5037e0db80df0246055c40740df91b6048c4754085807a294c0428942816f06dc95c88f4810b048c476403d8bda00f424280830f363994020403d807a0b8404187990ed2154404280e3036e41245ce403d890a00f40428b9c807f033496a403d810a28dc2a880830f321da47b7835b09aa00f40428adb01061e643cb808517ba402a01ec167010a0064041810f0aa21e643b49049036e3dbc1ad80b70f3e1cfc3cb8041007a13543148551010a17b45bc87e5146e474c5cc843b037617542a485ab051200fc0f640b7816e0064146862f0c06048406f8b168243230c2f540df851e02dc04187a30e260bcc06f8f7d010205b40c18ebd1255043e042801901061e645308151124d0216242865101061e640b4808506b607040c084eb114a0ac2042c1670266169c2428085082a021c0a9408582ce40e40b3813305e612140b480830f32169c08781b70a7603346278453082a11140428120821f059c2d381330c5e0bcc242828d01d61944275860704b20cb4042821f1efa1c74226810d24fe00d4648810f11c2063a0c0c4850266059c17981690106) (ReplayFast.packedGroup 6 0x34530407180922864020862b093a03a4473406d82120042031d237000501460f684f8809b0a1c1428a7080930934001404783e6008407840439dbe08842f78be6807b4b742a288fc8073076402180390079010e1f881a68073000c03181d9050214fc315803900863a846af85df1d39010e00181d9172218ac03183bb0086371c52940438006018c0c38dc70086282c4508e928073000c0ec8281007100f67348d5b0bbe39aa01cc167046e202c4098131107500c60858074805327fc52e88e7094a28da009c0030c3a17fc03a40119d06000e0098079000600c40c48011008e01440398083005211dc58280850b32011c0088051025e17c403b843900824c84026403180260044001828b010a01e4001801102f6056a009c01301d60122009c00300221694218808506fa19544188030802301f4020810f00e2004401e80130a7e18ac042849b0c6e1c4c84e8183000608740ad8c6308e6270a009c011007a05bc00980290be218ac09187ea802700a4008807f0006004c0fd808502b643e48a540138c5607447e7804d19ca0212008c047000603ac2d1837d025a0a0441881b8800701b4042821d002601cc0238189002201b4042859d01de01f42f78003007a01440978083005204743d486c91f5e340c03b808901a2033c7e7870d037610e40208039035210aa001c2250005004e0208119013201b40098079023a00a4041812f002202142ce849b21de3ebc3a080cd1be20d6c02684d5036244da009c119013e020c03e8301025e00442f7806d010a167424f87a91f9e01fc0778099238601040cd802900260f7c21981d6813f0464097807d002217bc041806d010a167424f87a91f9e18dc37f84b700fe03bc04c91c30082066c0aa8029023a07ec672849307be0664696834d05be056409492f2813301b40ad808480db02c4014809900fa046409780110106047403c804d02ae01b401e4099800606445ff8226811318dc37f865f1f92050c1a6407d808e022203bc287130101b60a5817880cb17a47c08fba8007000c023cbf500ca03ac020804700da013405b81fb025e00a42f887a9010a3f3c1f1920500fd01960f28078808f04140c48047045201dc03281b71f8e0b6c00880fb06b6030a03bc0dd020a011c11480eb022e0134014822503120b641ee869107f20cf422189cb189e0104066810d01f207ec6a5807720da06dc2c7897c80ef01342f8801101f601dc3d48e8b039a1c8405c4077809a17c400880fb09aa197c8f38e8a809310c40424047820a06240248029007a011c04f811701c101c62f8802880930374301823b00ee01f42d280290b46013402480d900e2127c5298aed066a026203ec077014a03ac2d381d900f9029609d809f00520044097813080e3063c038407d859e06f203bc0dd00fa051c09082cf026a02fc0a98077008207ec05b847b1e6605540f78be5063e39f426180a503422bb20aac47b08863df493f83fe82a701040fd8cfe80ef01f41678147024203748fd804103f602dc0e480771d5e07fc21880a4828f01f406e914b026901f6075807d06fa4ba441882cf032501f60758575031a051c167807c828f00a4075920f03120634008804d0696027a06ec0dd17ea051c0758228828f15cc4608134826701d428081a68257110c22640dd8ade2fd42a081530022134c0958029013e32dc0ff85970ede1bc4354808301ba0552095c01109a6051c0ec813300523294279882d0ede06243788105023a0a5a024c03d013e0124041403984f6061418d4013a03e41c424f8ccb1a0600e423d82870c5a0504621932f01aa10e4008801302563e240bc8217186d06a624d830105ba06a20d8c3e30b0906a61f08496831718e42ff8d210bc215a430d844d089e042c63f861b0d0a15a40fb867a82d7382c0d2854681bb464c356821f06160bcc167826317ca0b0c032825b235e07240e390e7243d01960328bf500a10196014806500a217c40c4804d0b1e037435682110316180c11d40dd8be201940c48079008e03740b580110b4a4bd40f2416b80ca062408b8131013d0376026816b0ee608540a9405180a20194058c117002202c43ab804d09aa00a465b809e80a300a4026858f022e019403980890b4a06242f88c5f046a18dc3a0828d035201440d881530e6608442dc80dd00f108d603280290be206240398047050a01fc02681170d8e197c11c8c5d0e6a03340db8655010a010411a843b07c6134465186c302920d6c20440b1831202c211cc6d7008d030e0268117018508de5df8e8f25be228a0b3c2810776059c747422f83be357a115c1df1b1506f60a3818d0aea3ac20cdc4390082129c24c8e8a8317054c0c5804c817f066c529407780e202fc03b81a183fe340a06cc0d900e202fc19a80768317048c463416f89360212083c2750e261b9408341598b3e00a40e58158823304640824155808e073c04f410787de3dda082c15f00cb01341158a410112041c020807f08760414032801109aa099417e81250bde0bd465180850b4e021c1bd818b082209bc20a87ff02dd0416020822f020e0104092806500220bd408282e7253e0a0c14681550342013431585ef09aa1d3c3a98236820b041c020812500ca0044108804d09aa06f4082877f0e9208de7c48084846b18ac0aa822f0e9d041e115810720f504160828084820f))) (q (q (ReplayFast.packedGroup 6 0x1e1410785c3010a16bc00780591d7a432425f817300a5000600f80e30a7e004401d807d024e05dc06c825d0bb6000401681e313fe2ad40e2803f1efd00b65f38ab717de342c52e401f803e00660318018803f026409a801f018e07dc0df92d900d61e8478e401f8232036400ac127013100460088119026603bc06c8127003d004603e8015019e00b400882791df207dc77a8c61036243f45fe840f04650046016801514ba033c03e80e317ce09e40a88cd30e1a044c18d8bdb03060042016c015019e297403e813517b6007c13c8cd3022602c45f34015802a04bc06e863f0bb2047401685030a0a1e9c86a85b3012d00b600a80dd023a04bc320863f00fa01bc07f8001155a078c02d8036802b0054071806f00fa011c00081e3005a016c5fe8037023a036403480a10a8e086c8ea40a180fa00040f1805b006e047414880d90c7215648e492e301ea1152016c0a100fa011c2d9802c81430054071807d008e0f1c05c8c48802b0054023c26904d602840f9802501863bfc0238571072e06e477a40479de23be40f981ad004a098c071806f1c120e740238f5f02cd030e13480a103e600940d6826b04c60634704839d008e16ec7968f1b1c6e3cdc22e81668143098c08e817701b2007c320863f01c605ac037409197b210c40758b94810b030c21880eb021d00de4ff8ab5018a034200ac07d0002078c00f8177153e00540ea80551de900b60008037005a1464802406f83b20244042403b81de04ca00fc019007607ac00f8bfd00dd01d64908279021901be01d801903d6007c0fb80c71e3a3bcc4b385bb038500ee01d81bf00e900ee0998019007614940d881df1bcd00ee0d180198076274c00c813301de046406c806f099a43f40c3406f8376248c0de403b84c200640998527000203bc29f850d1df200ec355807c807733e467b90fd099a37a40508eac80333ccc26585b3039a3ca47388f3703963cd403e81b900de163431f864301b200642ee811d04d2401c01d8f19039e03ea037c06f00fa098c79b81d101b2177408e826921aa3c6470480191d5a071407d41b981c607540dc41d18c82098c037825d02d5073679b81cb1e6a074408e80d90c7e19041cd839d039a038c2ac907300dd074679b81cb1e6a07240e6c39b073a038c1e385591d0e1d820e5c53f01ba04742d98f370a1e1444794800103934d6c1ce41c7811202d20e1cf37018e3c9a0dfc1bd03762f241158f28837b06f406381df1b1106f679081ed1b1d06ee0fb81f51b1d06e62d58bb48343069c0d0819b02cd067e082826504be067c4298102816b041405a41b183be35ea0d3c1a703be07dc6cb41a983ea3c2c1008eb481f732fc07d41a79b3207d47a04035834e3d0401a8f3e834f031c0fb8f3c828b160445b40b5816a054c0b381451dbd068e0ef81f71b1506560ca8a94820f003408341a18342369c0fb8dae8343077c0fa8f648337129c0274197820a05bc15f8baa825714046084049873a1e9c0954015809200520c5c049120900f6024803c82db01240b640038316000a0cac0492025064e02488de8323436400140c98192000a0c7c0491189063602481da8313425c001408d80920232011c0230005061e02486d8823f000c024811e830b01240d1417b809224020bcc04911f905de41a800282df012417f4167809208120adce4d00050566024887282af0124984415580924b720a9c04915ed053e0248992829701241014147a0aa000a0a1c049238104fe89e800282771a7c00141359f7a000a099cfad000504be3128002825b187400141298c2e000a093c6470005048e309800282431844001411d8c02000a08cc5ff0005045e23c8002821f012458b410d80922c42083c04910750416024830e820701240cb40fb8092286207cc565000503be2b4800281d3012414040e38ad6000a070c61b00050376311800281b3188400140d1809229ea067c049166d030e0248b2c817f186400140bd85a6000a05cc559073902de2aa8bd881631c5c00140a580922c7a04fc0611952038a014c02914c101b600184751c9a01b47de409d84ba098c0b5409983ca013a044d223043e3822015c04903b202440ed828100de376c6af809d0056018433986d525be037a042c04903b608c2041c04903b202440ed8281045e01ba03fc47d000501f6031894b032a018c4a5807981d6079203bc04903b202440ed8281193501be02481d90122076c1408ea280a311d4001404f94a6014492e80770f2a2f640bb8079009e2e3c037813f1b8d01be03b8bd9079e294a027c04906b62cb41b6837f00de06dc0e589df0386013c576406f80922cb427c8a4f257e1dbc576870d0de20bd40379227054a041c4ef8087043101e60018fe300a101de02884b300e73f8c00140518092000c5968a5308fa014403980770aca01548a984ed06fa168c418813280ef23048a9407380922cb452988a917b2252c02cc7110dde040c75e81c5029e0a7202acff906a1014602a805112950156001847d02b601545c74051837e1cc43ca8bd9018a0714028400d80922864001800d00e611f447381e514a6191c02c8a5b0bde165c0938003211a02f2039c00301d60f941118a5280e3055484a400d800601c452d8717001a0794529400d8006012452e800d143101c6001804914ba2864038818714a600367c289ff11ce) (ReplayFast.packedGroup 6 0x1f40138009004600fc5d540278096049c0078027016e00fc25e8180804f049c00781fd016e12f42618ee0804702ac710800900ea07a424d8e110085006e2d9804b1219002e0078049001a005400180eb0056003c0388035003a002c04580bb1c25002e005801d002a03ac01586410c72011431f800f017638cc08d84490355002e00a804b001e0f6a002c36906f2001c2278445001a009c10d836901d6001c22785db06f211141bb802700660fdc1ad800b0c7e04b41df800500560414006805b00a60104075800300c6015c0cb84990036069412e817d214e05b4011815502f200ec0144023981e0afc01b802f014e394c6628e188037113c2ed802b0006016c0318197020a18fc096853f001a014c2f485e50bc2010407581b502f6092c03e8023006e261c15f80a90d7e027a002c44f0c7e190c075800d088a009c1fb8199044a016c02985e100060b64034924f259e019412f80f30282015c018800480170da407580070082113c2ed800d06f211141bb803307ee016c029802b0bd217942f0835b0006018402f801b0c820bcc17d812d020a305409e853f077e02a435f802300160afc04f4023a17218ac0a98155032a17bc821849b1f61006e1fb90b9000604fc32280ff04a209540cf850b00ba012c0db90a70072006c0b38179094e008a030c25d036a455c121804b0c89017e1b480eb000e0104227800d06f211141bb83f700a600ac2f0800300be429c60a816303ba3e8c0ab804b041a006c01e815280bf0da40758007089e176c0068379088a009c01983f70332089402d8053005608b432082f305f604b408281370a7e0efc6a5816100be01ac0378061019202bc0364061820a018422e80af02ce35f2037cd451a9234fc6978c9d055234da030c45d00c101b63598d571aee424c810406b9a7634c40a48d5480c304140b38cc51aa5017e0b0810502b205146a98d971a9235f422e80ac8067000c2d94005800a34f469a8d85012a35e2002cd4b0066001469b8d39014605fc345403380c202cc02f869b0d46407c38480d500660304699405f82fe02cc90c805f01cd01866a28d47012a34ba018c0a90d7e0184336866f0da641dc80f807b000a03540598b1d1ba90006018800080d3035c000406781ee000202dc0fd00010166085800080a70444000404b82520002023c12300010116090800080330384000400f817e0002003c1090001000e00081090002001c07780f90006003c3d880e1089e00648bd400f8002001c070810908a9000e00080bd0002001c00180e101de03e4094853f021200342278455188a3e2c08f819d06b609241258241200607842958105001e05e407d8155038a0704366820b03be06a201fc1e711361af471440078002045400340239ae21e92003c00d000e44e40724007823204b400680110002001c0848455089e213408f80eb1829001e08c802309ce001a01dd0ed0261008e08c812d001a18fc01180110cb6039201bcd990972366a011c0010212003408c812d0c8203f401b815d0102032c04381110056049c29a853904ae0fc4136854705d601040db90ed089e008c85c80390932006c0bc816702aa129c6b88044807305bc01c8169093601d200dc1690b82006a01cc09b14a500de08c812d0c82003431f825504c6139c12b402b817a000200fc49909362e3a00cc04b023d003603180190002007c006807f017a02c407580ef005a00ac1df8041039201cc22a80630212023c2908213007100b6000807f079a0592015c00d0056062c074807f016207642908ea301be1b5474f8d5f0a2e1164752402b8002007c094807f098d007e000807f003e02c4016812702b6081c084810b005500b600f80b103b2003429080e9031600b401a8d5f00fe3a8c06f86d50ce606142db8ea904d607e40548066806b000403f83c102c900b6000801f00fe00340c580b10a4203a40ec8ea301be1d1c35c80eb07b24a74088810b0202376c7338df51c2e0534988401f80da0066027800d80f2003400bc0b103c9003600c801701d22e4403b8001096e01fc05e800d0be200b4066804108aa1264076835b0d923f24386801f01262034046814b1ea613ec18d401f841246fa006c00103b202f4083800d106e209448f91b11072203464c8f9c8033005c03c81e501622e4400c80cd006a00b4218801e806b07940588076805b000425b80bd02e2050c8de81131c05007e006883e8033079400b84b7000201fc22784450bd2176c22a80bd017604e4081811b079a04b43208762802f12dc0af8001002e01fc03980bd029e041474081110032007c075837d0105007e06d807300fe310c0d98851023e19045e481908033000403f8041096e02f400b814f020a3a0407e81110306126431581a1057e02c407580a5031e25ac8d38252802f00042cd807f0082126431580bd01d2006413a807d002e126431584a71e22339c2619230803301fc02080e9014a129c0c680a51e22074c05881d902963a92000c07f00010046320863f0139003e0d392d90069000600f801100760984074800101ba176c08e825f04ba01240389297017600940e340018032007c01d807d01c600040078a5d019e2f9c5ed8113097233f2007c01f000214fc00c801104de01f4016800f14a603ac111402d8002007c0718090801f07142cb8c6b0ede1cc43b487130da2)) (q (ReplayFast.packedGroup 4 0x1402a8011014a2ecc54f8ae10bf601f2007c00b001e005c0aa400f801612dc00080fb009a059c001800f032a03ac0c981d300fe015400a8040801f1674007401583363d92007c4eb000203ec0b3800302a617e401e81790082071431580d280030104315800101d6002409d80b100160414007816702aa054c0ca843b0bf2167407d803d02f207140268766801f045c740400180fe0024007812d0bb60464000844e801f002c0828e810082003c96c800b02ce129c00780150176046a00ac00b02ce074c692804700ce01642248daf025605e47288eb7035e0974100852b007d003e005810508aa010402c8e8102ce074c2538daf03da3d62005c00b00c605ba005c1050016006c007800300a2005200dc189001f003c5d5400b801e002c0c48baa8017045c00540118336366c7a681f11e85003e007810500fe02ec008401580aa014c0d340118006012415f400f8312294c0c48aed0c5a30e4020843b0012013c55780b1027603ac3b68bd917b62e3c00f8d1c8013003400a800f0012002e002800708a9002600a8071004a0074058802b0022002c025800f0012097c04480bb04c214dc05a4009802a18fc3208071003a02c40158011001603ac0258127001e08b404581411132051c1ec8125191610e402083f521721e442d980570036) (q (ReplayFast.packedGroup 2 0x1fc00940078002045c8ab4005800200242ed800380fe04b2000c001005a001a000c01900560004001800d00e20074010802503ba03c409c80db00e6001408d4003801615c400181890131002e000862f001205d4006400780fe01643c940018056003c00080030306002c25b810500fe014c003804108aa) (ReplayFast.packedGroup 0 0x48001000a04640014005800a001c03f8059089d001e00380010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31465 : (runProg 6 (evenMask 217) (s31465,get4 s31465 0) p31465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h84 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31465 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4691 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z5327 u90 90),Z982,Z982⟩,⟨(R u40 Z1928 40),Z5964,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z3048 121),Z7173,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z290,(R Z5003 u107 107),Z290,Z290⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5447,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u76 Z2286 76),(R Z6284 u111 111),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3380,Z7457,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5118 u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1556,(R Z5590 u109 109),Z1556,Z1556⟩,⟨Z2602,(R Z6568 u28 28),Z2602,Z2602⟩,⟨Z3606,Z7699,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),Z5215,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R (R Z5728 u109 109) u117 117),Z1757,Z1757⟩,⟨Z2735,Z6832,Z2735,Z2735⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4917 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1060 87),(R Z5356 u90 90),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u7 Z1992 7),Z6032,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u122 122),Z7225,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z5036,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,(R Z5481 u109 109),Z1352,Z1352⟩,⟨(R u62 Z2364 62),Z6368,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z7516,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z597 76),(R Z5141 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1637,(R Z5625 u109 109),Z1637,Z1637⟩,⟨Z2642,Z6672,Z2642,Z2642⟩,⟨Z3641,(R Z7744 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5246 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1819 40),(R (R Z5790 u107 107) u109 109),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 Z2792 62),Z6861,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4943 u90 90) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1110,(R (R Z5388 u90 90) u107 107),Z1110,Z1110⟩,⟨(R Z2105 u42 42),Z6120,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3203 126),Z7264,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5060 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R Z5517 u117 117),Z1384,Z1384⟩,⟨(R u40 Z2469 40),(R Z6456 u28 28),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3493,(R Z7585 u111 111),Z3493,Z3493⟩⟩,⟨⟨Z652,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z652,Z652⟩,⟨(R u1 Z1666 1),Z5656,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2667 56),Z6750,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3703,Z7778,Z3703,Z3703⟩⟩,⟨⟨Z877,(R (R Z5277 u107 107) u109 109),Z877,Z877⟩,⟨Z1848,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1848,Z1848⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6890,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4972,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨Z3328,(R Z7367 u111 111),Z3328,Z3328⟩⟩,⟨⟨Z493,(R (R Z5081 u84 84) u90 90),Z493,Z493⟩,⟨(R Z1470 u30 30),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,(R Z7627 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z689,(R Z5193 u90 90),Z689,Z689⟩,⟨(R Z1734 u42 42),Z5691,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2685 56),(R Z6796 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3757,(R Z7820 u111 111),Z3757,Z3757⟩⟩,⟨⟨Z917,Z5298,Z917,Z917⟩,⟨Z1876,(R (R Z5852 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u121 Z2959 121),(R Z6982 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4731 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z992 u28 28),(R Z5340 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1949,Z5980,Z1949,Z1949⟩,⟨(R Z3092 u64 64),(R Z7192 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5007,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1245 57),(R Z5455 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2304,Z6308,Z2304,Z2304⟩,⟨Z3386,Z7484,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5123 u84 84) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5594 u117 117),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R Z2611 u122 122),Z6588,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩,⟨⟨(R Z779 u12 12),Z5220,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,Z5733,Z1773,Z1773⟩,⟨Z2743,(R Z6840 u28 28),Z2743,Z2743⟩,Z3829⟩⟩,⟨⟨⟨Z35,Z4925,Z35,Z35⟩,⟨Z1079,(R (R Z5364 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6048,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7240,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5041 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1360,Z5488,Z1360,Z1360⟩,⟨Z2405,Z6404,Z2405,Z2405⟩,⟨Z3446,Z7521,Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z5146 u84 84),Z615,Z615⟩,⟨Z1642,Z5632,Z1642,Z1642⟩,⟨Z2647,(R Z6708 u111 111),Z2647,Z2647⟩,⟨Z3647,(R Z7750 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),Z5251,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1824 40),(R (R Z5798 u107 107) u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2825,Z6867,Z2825,Z2825⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4950 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R (R Z5395 u90 90) u109 109),Z1116,Z1116⟩,⟨(R u106 Z2171 106),Z6148,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3303 126),Z7289,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5067 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),Z6472,(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,⟨Z3503,(R Z7590 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z657,(R Z5176 u84 84),Z657,Z657⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),Z6755,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3729,Z7783,Z3729,Z3729⟩⟩,⟨⟨Z881,(R (R Z5281 u107 107) u117 117),Z881,Z881⟩,⟨Z1858,(R (R Z5828 u109 109) u117 117),Z1858,Z1858⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4982 u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5424,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2250,Z6232,Z2250,Z2250⟩,⟨Z3339,Z7403,Z3339,Z3339⟩⟩,⟨⟨(R Z517 u12 12),(R Z5090 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1496,Z5566,Z1496,Z1496⟩,⟨(R u121 Z2548 121),(R Z6524 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z7641,Z3563,Z3563⟩⟩,⟨⟨(R Z702 u110 110),(R Z5197 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1740 106),(R (R Z5697 u63 63) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2700,Z6807,Z2700,Z2700⟩,⟨Z3776,Z7829,Z3776,Z3776⟩⟩,⟨⟨Z941,(R (R Z5306 u63 63) u127 127),Z941,Z941⟩,⟨Z1893,(R Z5858 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z6997 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4907 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5345 u90 90),Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5992 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3104,Z7200,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z302 7),(R Z5023 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),(R Z5460 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,(R Z6340 u111 111),Z2316,Z2316⟩,⟨Z3413,(R Z7491 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5129 u84 84) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨Z2620,(R Z6620 u111 111),Z2620,Z2620⟩,⟨Z3617,(R Z7727 u111 111),Z3617,Z3617⟩⟩,⟨⟨(R u76 Z797 76),(R Z5231 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1790,(R Z5739 u117 117),Z1790,Z1790⟩,⟨(R u62 Z2777 62),(R (R Z6845 u28 28) u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4930,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R Z5368 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6068,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 Z3181 62),Z7246,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R (R Z5046 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1365 u28 28),Z5494,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2425 u63 63),Z6416,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,(R Z7529 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z623,(R (R Z5159 u84 84) u107 107),Z623,Z623⟩,⟨Z1653,Z5641,Z1653,Z1653⟩,⟨Z2658,Z6724,Z2658,Z2658⟩,⟨Z3663,(R Z7757 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5257 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1830 40),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2837,Z6879,Z2837,Z2837⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4958 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,(R Z5401 u90 90),Z1124,Z1124⟩,⟨(R (R u106 Z2186 106) u122 122),Z6176,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3318,Z7306,Z3318,Z3318⟩⟩,⟨⟨Z457,(R (R (R Z5072 u63 63) u84 84) u127 127),Z457,Z457⟩,⟨Z1427,(R Z5534 u109 109),Z1427,Z1427⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3515,(R Z7595 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z667,(R Z5181 u84 84),Z667,Z667⟩,⟨(R u65 Z1700 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2677 56),Z6763,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3735,(R Z7794 u111 111),Z3735,Z3735⟩⟩,⟨⟨Z887,(R (R Z5288 u109 109) u117 117),Z887,Z887⟩,⟨(R Z1865 u104 104),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2946 57),Z6899,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R (R Z5430 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R Z2268 u12 12) u42 42),Z6248,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3353,Z7436,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5097 u84 84),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u126 Z1530 126),Z5575,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2581,Z6532,Z2581,Z2581⟩,⟨Z3570,(R Z7688 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R Z5202 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1746 106),(R (R Z5717 u107 107) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6815 u111 111),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3784,(R Z7849 u111 111),Z3784,Z3784⟩⟩,⟨⟨(R u87 Z961 87),(R Z5314 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5868 u63 63) u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7042,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4913 u84 84) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u23 23),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6016,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3116,Z7206,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z315 7),(R Z5030 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5474 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),Z6357,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z7499,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z593 76),(R Z5136 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5618 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,Z6652,Z2632,Z2632⟩,⟨Z3633,(R Z7737 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5746 u63 63) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6852,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4938 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1103,Z1103⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z7257,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5056 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1373,Z1373⟩,⟨(R u40 Z2459 40),(R Z6440 u111 111),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5165 u84 84) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1657,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1657,Z1657⟩,⟨Z2663,Z6736,Z2663,Z2663⟩,⟨Z3689,(R (R Z7766 u28 28) u111 111),Z3689,Z3689⟩⟩,⟨⟨Z866,Z5262,Z866,Z866⟩,⟨(R u40 Z1836 40),(R Z5817 u109 109),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u56 Z2885 56),Z6885,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4965 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R Z5406 u90 90),Z1128,Z1128⟩,⟨Z2194,Z6192,Z2194,Z2194⟩,⟨Z3323,Z7344,Z3323,Z3323⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5076 u84 84) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨(R u57 Z2516 57),Z6503,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3522,Z7603,Z3522,Z3522⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1706,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1706,Z1706⟩,⟨Z2681,Z6777,Z2681,Z2681⟩,⟨Z3742,(R Z7812 u111 111),Z3742,Z3742⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5293,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1869 u104 104),(R (R Z5842 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6929 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4325⟩⟩,⟨⟨⟨Z267,Z4995,Z267,Z267⟩,⟨(R u56 Z1200 56),Z5437,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 Z2282 106),Z6264,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5111 u84 84) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2586,(R Z6555 u28 28),Z2586,Z2586⟩,⟨Z3589,(R Z7693 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),Z5208,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1753 106),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2725,(R Z6826 u111 111),Z2725,Z2725⟩,Z3803⟩,⟨⟨Z974,(R (R Z5319 u90 90) u109 109),Z974,Z974⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z5930,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z7124,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4707 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z983,(R (R Z5332 u90 90) u109 109),Z983,Z983⟩,⟨(R u40 Z1935 40),Z5968,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u121 Z3059 121),Z7179,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z291,(R Z5004 u109 109),Z291,Z291⟩,⟨Z1235,Z5449,Z1235,Z1235⟩,⟨(R u76 Z2287 76),Z6292,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3382,(R Z7458 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5119 u84 84) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1559,Z5591,Z1559,Z1559⟩,⟨(R Z2607 u122 122),Z6572,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3609,Z7701,Z3609,Z3609⟩⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨(R u106 Z1758 106),(R Z5730 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2738,Z6835,Z2738,Z2738⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4919 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5358 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z6036,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3121 u122 122),Z7227,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5037,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1355,(R Z5482 u109 109),Z1355,Z1355⟩,⟨(R u62 Z2368 62),Z6380,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3430,Z7518,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z598 76),(R Z5142 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1638,(R Z5626 u109 109),Z1638,Z1638⟩,⟨Z2644,(R Z6689 u111 111),Z2644,Z2644⟩,⟨Z3642,(R (R Z7745 u28 28) u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z827 1),Z5247,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1820,Z1820⟩,⟨(R u126 Z2815 126),Z6863,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4944 u90 90) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1113,Z1113⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6124,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3208 126),Z7276,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5061 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R (R Z5520 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u40 Z2472 40),Z6460,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3498,Z7586,Z3498,Z3498⟩⟩,⟨⟨Z653,(R Z5172 u84 84),Z653,Z653⟩,⟨(R u1 Z1668 1),Z5657,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,Z6751,Z2668,Z2668⟩,⟨Z3716,(R Z7779 u111 111),Z3716,Z3716⟩⟩,⟨⟨Z878,(R Z5278 u107 107),Z878,Z878⟩,⟨Z1852,(R (R Z5824 u109 109) u117 117),Z1852,Z1852⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6891 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4978 u63 63) u127 127),Z164,Z164⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2242,Z6220,Z2242,Z2242⟩,⟨Z3331,Z7368,Z3331,Z3331⟩⟩,⟨⟨Z512,(R (R Z5082 u84 84) u90 90),Z512,Z512⟩,⟨(R Z1472 u30 30),(R Z5559 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z6519,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,(R Z7630 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z692,(R Z5194 u90 90),Z692,Z692⟩,⟨Z1735,(R (R Z5692 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2686,Z6799,Z2686,Z2686⟩,⟨Z3762,Z7822,Z3762,Z3762⟩⟩,⟨⟨Z926,(R Z5299 u117 117),Z926,Z926⟩,⟨Z1879,(R Z5853 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2960 121),Z6990,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4904 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z994 u28 28),(R Z5341 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1957,Z5984,Z1957,Z1957⟩,⟨(R (R Z3093 u28 28) u64 64),Z7193,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5008 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),(R Z5456 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z6316,Z2308,Z2308⟩,⟨Z3388,(R Z7486 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z586 76),(R Z5125 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1580,(R (R Z5597 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2612 u122 122),(R Z6592 u111 111),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3614,Z7714,Z3614,Z3614⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5221 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1779,(R Z5734 u117 117),Z1779,Z1779⟩,⟨Z2744,(R Z6841 u28 28),Z2744,Z2744⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4926,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5365 u90 90) u109 109),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6052,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7241,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z5042,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,Z5489,Z1361,Z1361⟩,⟨Z2406,Z6408,Z2406,Z2406⟩,⟨Z3447,(R Z7524 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z618,(R (R (R Z5147 u63 63) u84 84) u127 127),Z618,Z618⟩,⟨Z1643,(R Z5634 u117 117),Z1643,Z1643⟩,⟨Z2649,Z6712,Z2649,Z2649⟩,⟨Z3649,(R Z7752 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),Z5252,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1825 40),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2826 56),Z6870,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1119,Z1119⟩,⟨(R u106 Z2177 106),(R Z6160 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3306 126),(R Z7291 u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z436,(R Z5068 u84 84),Z436,Z436⟩,⟨Z1392,Z5527,Z1392,Z1392⟩,⟨(R (R Z2503 u110 110) u111 111),Z6480,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3505,(R Z7591 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z659,(R (R (R Z5177 u63 63) u84 84) u127 127),Z659,Z659⟩,⟨(R u65 Z1694 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2673 56),Z6757,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3730,Z7785,Z3730,Z3730⟩⟩,⟨⟨Z882,(R Z5283 u107 107),Z882,Z882⟩,⟨Z1859,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1859,Z1859⟩,⟨(R u57 Z2942 57),Z6895,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4983 u109 109),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5425,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2259,Z6236,Z2259,Z2259⟩,⟨Z3341,Z7405,Z3341,Z3341⟩⟩,⟨⟨(R Z518 u12 12),(R Z5091 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1497,(R Z5568 u117 117),Z1497,Z1497⟩,⟨Z2560,Z6527,Z2560,Z2560⟩,⟨Z3564,(R Z7650 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5199 u90 90) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1741,(R (R Z5701 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2706,(R Z6808 u28 28),Z2706,Z2706⟩,⟨Z3778,(R Z7830 u111 111),Z3778,Z3778⟩⟩,⟨⟨(R Z942 u23 23),(R Z5308 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1894,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1894,Z1894⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6999 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4908 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5346 u90 90),Z1032,Z1032⟩,⟨(R Z1975 u110 110),Z5996,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3106,Z7201,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5025 u107 107) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1279 121),Z5462,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,Z6348,Z2318,Z2318⟩,⟨Z3415,Z7493,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z590 76),(R Z5131 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1614,Z5602,Z1614,Z1614⟩,⟨Z2623,Z6628,Z2623,Z2623⟩,⟨Z3619,Z7728,Z3619,Z3619⟩⟩,⟨⟨Z800,(R (R Z5234 u63 63) u127 127),Z800,Z800⟩,⟨Z1794,Z5741,Z1794,Z1794⟩,⟨(R u62 Z2780 62),(R Z6846 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4931,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1100 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2045 40),Z6080,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u62 Z3182 62),(R Z7248 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5047 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R Z5495 u117 117),Z1368,Z1368⟩,⟨(R Z2426 u63 63),Z6420,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3458,(R Z7536 u111 111),Z3458,Z3458⟩⟩,⟨⟨Z625,(R (R Z5160 u84 84) u107 107),Z625,Z625⟩,⟨Z1654,(R (R Z5642 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2660,Z6727,Z2660,Z2660⟩,⟨Z3665,(R (R Z7763 u28 28) u111 111),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z856 65),(R Z5259 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1831 40),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6880,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1125,Z1125⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6180,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3319,Z7311,Z3319,Z3319⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5073 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1430 76),Z5535,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2509 57),(R Z6495 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z670,(R (R (R Z5182 u63 63) u84 84) u127 127),Z670,Z670⟩,⟨(R u65 Z1701 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2678 56),Z6770,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3737,Z7796,Z3737,Z3737⟩⟩,⟨⟨Z897,(R Z5290 u109 109),Z897,Z897⟩,⟨(R Z1866 u104 104),Z5838,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4990 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1195 56),Z5431,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 Z2279 106),Z6252,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5098 u84 84) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1535 126),(R (R Z5576 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2582,(R Z6536 u28 28),Z2582,Z2582⟩,⟨Z3572,(R Z7689 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5204 u90 90) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1749 106),(R Z5718 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6816,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3786,(R Z7852 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5315 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),Z7044,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4914 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1050 87),(R Z5352 u90 90),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6020 u111 111),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3117,Z7216,Z3117,Z3117⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5032 u109 109) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1312 u28 28),(R Z5475 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2356 62),Z6359,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,(R Z7512 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2634,Z6660,Z2634,Z2634⟩,⟨Z3635,(R Z7740 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5748 u117 117),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6853 u111 111),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4939 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R (R Z5383 u90 90) u107 107),Z1104,Z1104⟩,⟨(R u57 Z2095 57),Z6104,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),Z7258,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5057 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5508 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2461,Z6444,Z2461,Z2461⟩,⟨Z3472,(R Z7578 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5166 u84 84) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1658,(R (R Z5652 u63 63) u127 127),Z1658,Z1658⟩,⟨Z2664,Z6741,Z2664,Z2664⟩,⟨Z3690,(R Z7768 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z873,(R Z5264 u117 117),Z873,Z873⟩,⟨(R u40 Z1837 40),(R Z5818 u109 109),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6886,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z4967,Z141,Z141⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2196,(R Z6196 u28 28),Z2196,Z2196⟩,⟨Z3324,Z7346,Z3324,Z3324⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5077 u84 84) u90 90),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1459,(R (R Z5541 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u57 Z2518 57),Z6504,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7604,Z3524,Z3524⟩⟩,⟨⟨Z679,(R (R Z5188 u84 84) u117 117),Z679,Z679⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨Z2682,Z6779,Z2682,Z2682⟩,⟨Z3750,Z7813,Z3750,Z3750⟩⟩,⟨⟨(R Z913 u84 84),(R Z5294 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1870 u104 104),(R (R Z5846 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2956 121),Z6948,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4327⟩⟩,⟨⟨⟨Z268,Z4997,Z268,Z268⟩,⟨(R u56 Z1202 56),(R (R Z5442 u63 63) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6268,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3373,Z7443,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z577 76),(R Z5113 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1546 126),(R (R Z5586 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2592,(R Z6556 u28 28),Z2592,Z2592⟩,⟨Z3591,(R (R Z7694 u28 28) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),Z5211,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R Z5725 u109 109),Z1754,Z1754⟩,⟨Z2729,(R Z6829 u28 28),Z2729,Z2729⟩,Z3805⟩,⟨⟨Z976,(R Z5320 u90 90),Z976,Z976⟩,⟨Z1924,(R Z5942 u111 111),Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7126,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z5333 u90 90),Z986,Z986⟩,⟨(R u40 Z1937 40),Z5972,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7185 u111 111),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z292,Z5005,Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z5450 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2288 76),Z6300,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3384,Z7475,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z582 76),(R Z5120 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1577 u23 23) u63 63),Z5592,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R Z2608 u122 122),Z6576,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3610,(R Z7702 u111 111),Z3610,Z3610⟩⟩,⟨⟨Z772,Z5217,Z772,Z772⟩,⟨Z1761,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1761,Z1761⟩,⟨Z2740,(R Z6836 u111 111),Z2740,Z2740⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4921 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5361 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6040,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3123 u122 122),(R Z7238 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5038 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5484 u109 109) u117 117),Z1358,Z1358⟩,⟨(R Z2370 u42 42),Z6395,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3441,(R Z7519 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z5143 u84 84),Z599,Z599⟩,⟨Z1639,(R (R Z5628 u109 109) u117 117),Z1639,Z1639⟩,⟨Z2645,(R Z6692 u111 111),Z2645,Z2645⟩,⟨Z3644,(R Z7746 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R Z5249 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6865,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4945 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5390 u90 90) u109 109),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6128,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7277,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5064 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5521,Z1389,Z1389⟩,⟨(R Z2477 u64 64),Z6464,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z654,(R Z5173 u84 84),Z654,Z654⟩,⟨(R u1 Z1672 1),Z5658,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,Z6752,Z2670,Z2670⟩,⟨Z3725,Z7780,Z3725,Z3725⟩⟩,⟨⟨Z879,(R Z5279 u107 107),Z879,Z879⟩,⟨Z1853,(R Z5826 u109 109),Z1853,Z1853⟩,⟨(R u57 Z2938 57),Z6892,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4195⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4979,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5420,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2247,(R Z6224 u111 111),Z2247,Z2247⟩,⟨Z3333,Z7382,Z3333,Z3333⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5086 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,(R (R Z5562 u109 109) u117 117),Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z6520,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z7631 u111 111),Z3534,Z3534⟩⟩,⟨⟨(R Z700 u110 110),(R Z5195 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1736 u42 42),(R Z5694 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2694,Z6802,Z2694,Z2694⟩,⟨Z3763,(R Z7827 u111 111),Z3763,Z3763⟩⟩,⟨⟨(R Z938 u23 23),Z5301,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1885,Z5855,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6993 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4549 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4905 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z995 u28 28),(R (R Z5343 u90 90) u107 107),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5987,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7198,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5011 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1274 121),Z5457,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6328,Z2310,Z2310⟩,⟨Z3390,Z7488,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u87 Z1590 87),(R Z5599 u107 107),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2613,Z6596,Z2613,Z2613⟩,⟨Z3615,(R Z7715 u111 111),Z3615,Z3615⟩⟩,⟨⟨(R Z783 u12 12),Z5224,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨Z2772,(R Z6842 u28 28),Z2772,Z2772⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4928 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5366 u90 90),Z1088,Z1088⟩,⟨(R u40 Z2041 40),Z6056,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7244,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5043 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1363 u28 28),(R Z5490 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2422 u63 63),(R Z6411 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3451,(R Z7527 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z620,(R (R (R Z5157 u84 84) u107 107) u109 109),Z620,Z620⟩,⟨Z1649,(R (R Z5637 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2651,Z6713,Z2651,Z2651⟩,⟨Z3651,(R Z7753 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),Z5253,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5802 u107 107),Z1827,Z1827⟩,⟨(R u56 Z2828 56),Z6872,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4953,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z5397 u90 90),Z1121,Z1121⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6168,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7296,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z440,(R (R Z5069 u84 84) u117 117),Z440,Z440⟩,⟨Z1393,(R (R Z5531 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),(R Z6484 u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3509,(R Z7593 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z663,(R Z5178 u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5673 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z6758,Z2675,Z2675⟩,⟨Z3732,(R Z7791 u111 111),Z3732,Z3732⟩⟩,⟨⟨Z884,(R (R (R Z5284 u63 63) u107 107) u127 127),Z884,Z884⟩,⟨Z1860,(R (R Z5833 u109 109) u117 117),Z1860,Z1860⟩,⟨(R u57 Z2944 57),Z6897,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4984,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5426,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6240,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3351,(R Z7413 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z5095 u84 84),Z519,Z519⟩,⟨Z1498,(R (R Z5571 u63 63) u127 127),Z1498,Z1498⟩,⟨Z2567,Z6528,Z2567,Z2567⟩,⟨Z3566,Z7656,Z3566,Z3566⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5200 u90 90) u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1743 106),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2713 u120 120),Z6811,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3780,(R Z7831 u111 111),Z3780,Z3780⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1895,(R (R Z5862 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7005,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4617 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4910 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u23 23),(R Z5347 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6004,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3114,Z7202,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,Z6352,Z2319,Z2319⟩,⟨Z3417,Z7494,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z591 76),(R Z5132 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5604 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6632,Z2626,Z2626⟩,⟨Z3620,Z7729,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z803 76),(R Z5238 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5742 u63 63) u127 127),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2781 62),(R Z6847 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4933 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5371 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6087,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 Z3191 62),(R Z7255 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5050 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R (R Z5498 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2427 u63 63),Z6424,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,Z7548,Z3469,Z3469⟩⟩,⟨⟨Z631,(R (R (R Z5161 u84 84) u107 107) u117 117),Z631,Z631⟩,⟨Z1655,(R Z5643 u117 117),Z1655,Z1655⟩,⟨Z2661,(R Z6728 u111 111),Z2661,Z2661⟩,⟨Z3675,(R Z7764 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z859,(R Z5260 u109 109),Z859,Z859⟩,⟨Z1833,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1833,Z1833⟩,⟨(R u56 Z2882 56),(R Z6881 u111 111),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4960,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R Z5403 u90 90),Z1126,Z1126⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6184,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5074 u84 84) u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u76 Z1439 76),Z5536,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2512 57),(R Z6496 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z7598,Z3519,Z3519⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5183 u84 84) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),(R Z5680 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2679 56),Z6772,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3738,Z7799,Z3738,Z3738⟩⟩,⟨⟨Z909,(R (R (R Z5291 u63 63) u109 109) u127 127),Z909,Z909⟩,⟨(R Z1867 u104 104),(R Z5839 u117 117),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2948 57),Z6905,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z247,Z4991,Z247,Z247⟩,⟨(R u56 Z1197 56),Z5432,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2280 106),(R Z6256 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1536 126),(R Z5577 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2584,(R Z6548 u28 28),Z2584,Z2584⟩,⟨Z3574,(R Z7690 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R Z5206 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R Z5719 u107 107),Z1750,Z1750⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6819 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3789⟩,⟨⟨Z971,(R Z5316 u90 90),Z971,Z971⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z5902,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3021 57),Z7084,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4915 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1051 87),(R (R Z5354 u90 90) u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6024,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z3118 u122 122),(R Z7217 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5034 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5476 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6360,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z7514,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5139 u84 84) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1634,(R (R Z5621 u107 107) u117 117),Z1634,Z1634⟩,⟨Z2635,(R Z6664 u111 111),Z2635,Z2635⟩,⟨Z3637,(R Z7741 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z817 1),(R Z5243 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2789 62),Z6856,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4940 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z5384 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z6108,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3199 126),Z7261,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5058 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5509,Z1375,Z1375⟩,⟨(R u40 Z2463 40),Z6448,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3473,Z7581,Z3473,Z3473⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1659,(R Z5654 u107 107),Z1659,Z1659⟩,⟨Z2665,(R Z6745 u111 111),Z2665,Z2665⟩,⟨Z3691,Z7769,Z3691,Z3691⟩⟩,⟨⟨Z875,Z5266,Z875,Z875⟩,⟨Z1846,(R (R Z5819 u109 109) u117 117),Z1846,Z1846⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6888,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨Z160,Z4968,Z160,Z160⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1461,(R (R Z5551 u107 107) u109 109),Z1461,Z1461⟩,⟨(R u57 Z2521 57),Z6507,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3527,Z7614,Z3527,Z3527⟩⟩,⟨⟨Z680,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z680,Z680⟩,⟨Z1718,Z5688,Z1718,Z1718⟩,⟨(R u56 Z2683 56),Z6793,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3754,(R Z7815 u111 111),Z3754,Z3754⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5296,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5848 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6953,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z4998 u117 117),Z269,Z269⟩,⟨(R Z1203 u23 23),Z5443,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6272,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3375,(R (R Z7450 u28 28) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨Z2596,(R (R Z6559 u28 28) u111 111),Z2596,Z2596⟩,⟨Z3594,(R Z7695 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),(R Z5213 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1755 106),(R Z5726 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2731,Z6830,Z2731,Z2731⟩,Z3806⟩,⟨⟨Z977,(R Z5321 u90 90),Z977,Z977⟩,⟨(R u40 Z1925 40),Z5956,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3034 57),(R Z7135 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4729 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,(R (R (R Z5339 u63 63) u90 90) u127 127),Z989,Z989⟩,⟨(R u40 Z1939 40),Z5976,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z3071,Z7191,Z3071,Z3071⟩⟩,⟨⟨Z293,Z5006,Z293,Z293⟩,⟨(R u57 Z1242 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2299,Z6304,Z2299,Z2299⟩,⟨Z3385,(R Z7476 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z583 76),(R Z5121 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1578 u23 23) u63 63),Z5593,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R Z2610 u122 122),Z6580,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3611,Z7703,Z3611,Z3611⟩⟩,⟨⟨Z774,(R Z5218 u117 117),Z774,Z774⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2741,Z6837,Z2741,Z2741⟩,Z3828⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4922,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6044,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3124,Z7239,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z340 7),Z5040,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1359,Z1359⟩,⟨Z2402,Z6400,Z2402,Z2402⟩,⟨Z3443,Z7520,Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R Z5144 u84 84) u117 117),Z609,Z609⟩,⟨Z1641,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1641,Z1641⟩,⟨Z2646,Z6700,Z2646,Z2646⟩,⟨Z3645,(R Z7747 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R Z5250 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1823 40),(R Z5796 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u126 Z2818 126),(R Z6866 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4946 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R (R Z5391 u90 90) u109 109),Z1115,Z1115⟩,⟨(R u106 Z2164 106),Z6136,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3302 126),Z7288,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5066 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5524 u109 109),Z1390,Z1390⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),Z6468,(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3501,(R Z7589 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z656,(R (R Z5174 u84 84) u117 117),Z656,Z656⟩,⟨(R u65 Z1689 65),(R Z5659 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2671 56),Z6753,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3727,Z7781,Z3727,Z3727⟩⟩,⟨⟨Z880,(R Z5280 u107 107),Z880,Z880⟩,⟨Z1854,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1854,Z1854⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4229⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4980,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5423 u109 109),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2248,Z6228,Z2248,Z2248⟩,⟨Z3335,Z7400,Z3335,Z3335⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1495,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1495,Z1495⟩,⟨(R u121 Z2547 121),(R Z6521 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R Z7633 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z701 u110 110),(R Z5196 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1738 u42 42),Z5696,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2695,Z6804,Z2695,Z2695⟩,⟨Z3775,Z7828,Z3775,Z3775⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5302 u63 63) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1888,(R (R Z5856 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z6995 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4906 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z996 u28 28),(R (R Z5344 u90 90) u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5988,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7199 u111 111),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5021 u107 107) u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6336,Z2313,Z2313⟩,⟨Z3412,Z7490,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z588 76),(R Z5127 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5600 u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2619,Z6600,Z2619,Z2619⟩,⟨Z3616,Z7717,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z796 76),(R Z5227 u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1788,(R (R Z5737 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6844 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4929 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,(R Z5367 u90 90),Z1089,Z1089⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6060,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7245 u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5045,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1364 u28 28),(R (R Z5493 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,(R Z6412 u28 28),Z2423,Z2423⟩,⟨Z3452,(R (R Z7528 u28 28) u111 111),Z3452,Z3452⟩⟩,⟨⟨Z621,(R (R Z5158 u84 84) u107 107),Z621,Z621⟩,⟨Z1650,(R Z5639 u117 117),Z1650,Z1650⟩,⟨Z2656,Z6714,Z2656,Z2656⟩,⟨Z3661,(R Z7755 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),(R Z5254 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1829 40),(R (R Z5803 u107 107) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 Z2831 56),(R Z6878 u111 111),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,(R (R Z5399 u90 90) u117 117),Z1123,Z1123⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6172,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3317,Z7298,Z3317,Z3317⟩⟩,⟨⟨Z446,(R Z5071 u84 84),Z446,Z446⟩,⟨(R u76 Z1426 76),(R Z5533 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6488,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3512,(R (R Z7594 u28 28) u111 111),Z3512,Z3512⟩⟩,⟨⟨Z665,(R (R Z5179 u84 84) u117 117),Z665,Z665⟩,⟨(R u65 Z1698 65),(R Z5674 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,Z6760,Z2676,Z2676⟩,⟨Z3733,Z7793,Z3733,Z3733⟩⟩,⟨⟨Z885,(R Z5285 u109 109),Z885,Z885⟩,⟨Z1864,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1864,Z1864⟩,⟨(R u57 Z2945 57),(R Z6898 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4985,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5427 u117 117),Z1182,Z1182⟩,⟨(R (R Z2266 u12 12) u42 42),Z6244,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3352,(R Z7434 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z522 76),(R Z5096 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1499,(R Z5573 u117 117),Z1499,Z1499⟩,⟨Z2570,Z6529,Z2570,Z2570⟩,⟨Z3568,Z7665,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z5201 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z5707 u63 63) u127 127),Z1744,Z1744⟩,⟨(R (R Z2714 u84 84) u120 120),Z6814,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3783,(R Z7837 u111 111),Z3783,Z3783⟩⟩,⟨⟨Z958,(R (R Z5312 u63 63) u127 127),Z958,Z958⟩,⟨Z1897,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7024 u111 111),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4912 u84 84) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u23 23),(R Z5350 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6008,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3115,Z7204,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z306 7),(R Z5029 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5473 u107 107) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2320,Z6356,Z2320,Z2320⟩,⟨Z3420,Z7497,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z592 76),(R Z5133 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5607 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2631,(R Z6644 u111 111),Z2631,Z2631⟩,⟨Z3632,(R Z7730 u111 111),Z3632,Z3632⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5239 u109 109),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5743 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6849,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4937 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 Z2052 40),(R Z6092 u111 111),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7256 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1372,(R (R Z5502 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3470,(R Z7561 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1656,(R (R Z5646 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2662,Z6731,Z2662,Z2662⟩,⟨Z3677,(R Z7765 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z864,Z5261,Z864,Z864⟩,⟨(R u40 Z1835 40),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6884,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4962 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R Z5404 u90 90) u117 117),Z1127,Z1127⟩,⟨Z2193,Z6188,Z2193,Z2193⟩,⟨Z3322,Z7342,Z3322,Z3322⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5075 u84 84) u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5538 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2515 57),Z6500,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,Z7601,Z3521,Z3521⟩⟩,⟨⟨(R Z676 u30 30),(R Z5185 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5683 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z6775,Z2680,Z2680⟩,⟨Z3739,Z7806,Z3739,Z3739⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5292,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1868,Z5841,Z1868,Z1868⟩,⟨(R u121 Z2954 121),(R Z6922 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z264,(R Z4994 u109 109),Z264,Z264⟩,⟨Z1199,Z5436,Z1199,Z1199⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6260,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3359,(R Z7441 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5107 u84 84) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1541 126),(R (R Z5580 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2585,(R Z6553 u28 28),Z2585,Z2585⟩,⟨Z3579,(R Z7691 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1752 106),(R (R Z5721 u107 107) u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2723,Z6825,Z2723,Z2723⟩,Z3801⟩,⟨⟨Z973,(R (R Z5318 u90 90) u107 107),Z973,Z973⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5918,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3022 57),(R Z7097 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4916 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R (R Z5355 u90 90) u109 109),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z6028,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u122 122),Z7220,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1341,Z1341⟩,⟨(R u62 Z2362 62),(R Z6363 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z7515,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5140 u84 84) u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1635,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1635,Z1635⟩,⟨Z2640,Z6668,Z2640,Z2640⟩,⟨Z3639,(R Z7742 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u1 Z823 1),Z5245,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R Z5752 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u62 Z2790 62),Z6859,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4941 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z6112,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3201 126),(R Z7262 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5059 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5513 u109 109),Z1376,Z1376⟩,⟨(R u40 Z2465 40),Z6452,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3489,Z7584,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5170 u84 84) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5655 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6748,Z2666,Z2666⟩,⟨Z3696,Z7772,Z3696,Z3696⟩⟩,⟨⟨Z876,(R (R Z5267 u63 63) u127 127),Z876,Z876⟩,⟨Z1847,(R Z5821 u109 109),Z1847,Z1847⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6889,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4971 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5413 u90 90) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2207,Z6208,Z2207,Z2207⟩,⟨Z3327,Z7366,Z3327,Z3327⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1469 u30 30),(R Z5552 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2524 57),Z6508,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3528,(R Z7615 u111 111),Z3528,Z3528⟩⟩,⟨⟨Z683,(R (R (R Z5192 u63 63) u84 84) u127 127),Z683,Z683⟩,⟨Z1724,(R Z5689 u117 117),Z1724,Z1724⟩,⟨(R u56 Z2684 56),Z6795,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3756,Z7817,Z3756,Z3756⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5297 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1873,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1873,Z1873⟩,⟨(R u121 Z2958 121),(R Z6961 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z5001 u63 63) u127 127),Z270,Z270⟩,⟨(R u87 Z1210 87),(R Z5445 u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2285,Z6280,Z2285,Z2285⟩,⟨Z3378,(R Z7451 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z579 76),(R Z5116 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1554,(R Z5589 u107 107),Z1554,Z1554⟩,⟨Z2598,(R (R Z6560 u28 28) u111 111),Z2598,Z2598⟩,⟨Z3596,(R Z7696 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5214 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1756 106),(R Z5727 u109 109),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2732,Z6831,Z2732,Z2732⟩,Z3808⟩,⟨⟨Z980,(R (R (R Z5326 u63 63) u90 90) u127 127),Z980,Z980⟩,⟨(R u40 Z1926 40),Z5960,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u121 Z3046 121),Z7141,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4689 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31465 ok31465)
