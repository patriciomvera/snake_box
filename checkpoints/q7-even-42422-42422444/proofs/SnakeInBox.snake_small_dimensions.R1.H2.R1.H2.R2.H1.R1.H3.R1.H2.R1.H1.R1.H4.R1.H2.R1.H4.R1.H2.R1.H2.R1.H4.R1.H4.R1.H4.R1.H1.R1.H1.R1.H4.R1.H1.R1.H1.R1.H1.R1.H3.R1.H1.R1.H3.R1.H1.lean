import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s28361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026906486007955484) (lf 130851950936086) (lf 90117)) (node (lf 15235113123) (lf 7084360458003596869660) (lf 15235113123) (lf 15235113123)) (node (lf 729169) (lf 8855473083357955145782) (lf 729169) (lf 729169)) (node (lf 132507192058063) (lf 2056224) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293082253) (lf 112159514787898) (lf 12349423658) (lf 95118293082253)) (node (lf 26941055082509) (lf 9150666010240467468316) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 954868682575216704) (lf 7583965261) (lf 7583965261)) (node (lf 136905708437720) (lf 16443326538) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83418980732527781374738436) (lf 1117018061242564708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 9150611975841031946284) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 1080990361923141718) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 972881979022753800) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 1080947480969297944) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532525) (lf 1080962874132316212) (lf 532525) (lf 532525)) (node (lf 123709958062288) (lf 1103475376589717516) (lf 123709958062288) (lf 123709958062288)) (node (lf 3285391) (lf 84672327663636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 1026915282369413164) (lf 7674701303260138422298) (lf 1204359)) (node (lf 125906229502117) (lf 819740901202378780) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982156300426) (lf 105561572507706) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507124990160) (lf 1130496976098770982) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1433745) (lf 136348770959418) (lf 13154844740) (lf 1433745)) (node (lf 7449485359) (lf 819749694074175532) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 8855464081656258527296) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3187075) (lf 792710503452475400) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 6641530511643681980440) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 819754093999734836) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 9150612004428334268512) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522871) (lf 81373255860236) (lf 3522871) (lf 3522871))) (node (node (lf 10477894764999764770828) (lf 954846689658306584) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864796144030826654) (lf 1026919679543509044) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099004218327990436) (lf 1130494775867523092) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539321) (lf 12349243412) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 918833289358835764) (lf 936853181466918944) (lf 2483134469)) (node (lf 15503646887) (lf 8412580074508629049372) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 1035947767908483130) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 16845717546) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1080976068271767563) (lf 7969876249829001691198) (lf 5435957261)) (node (lf 16040583343) (lf 94565114003500) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 8855473095452583051340) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 10066509832) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 8264916047727113371672) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653869361651925142) (lf 98964502691892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 1080990362862747750) (lf 14832804045) (lf 14832804045)) (node (lf 3211601) (lf 855760899175350284) (lf 3211601) (lf 3211601))) (node (node (lf 6375596059) (lf 981868288764755992) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1035927976698921014) (lf 1597507) (lf 1597507)) (node (lf 8121098343) (lf 1130496975025029142) (lf 8121098343) (lf 8121098343)) (node (lf 810731504870522904) (lf 8781559987581718446100) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 9739988966106397196292) (lf 1080962875944468532) (lf 7969786163542802956324) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 981870489130188828) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1080990361923141690) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 138002266783818) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1008926172358901850) (lf 118761215164496) (lf 10403094675)) (node (lf 16174686383) (lf 8412634126500250615852) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 1035944470984310868) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 11140382728) (lf 3293463) (lf 3293463))) (node (node (lf 101715094462613) (lf 810731502924365848) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 8855355988668131672116) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 138001460477960) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 1116976278525526040) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 8486457137089800208438) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 1130507970409906202) (lf 15906676941) (lf 15906676941)) (node (lf 1035911484024225803) (lf 882806692101259286) (lf 1035911484024225803) (lf 1035911484024225803))))) (node (node (node (node (lf 548871) (lf 1080949681804935196) (lf 101165404782618) (lf 548871)) (node (lf 10773132750418740527108) (lf 8043591149838238384156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1477229061658411016) (lf 1080963974583681078) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1080995317645164718) (lf 138004682096672) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 119855827861562) (lf 7453340383171314171946) (lf 112711552966797)) (node (lf 97318390243469) (lf 810742494819418156) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 1116998268757917760) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056411) (lf 16443441240) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626131) (lf 1080990363466727526) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 9150620983040286703660) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026649) (lf 136347898544214) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244331) (lf 972885277557686280) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 864774697110732824) (lf 120407060603027) (lf 120407060603027)) (node (lf 368669) (lf 8855419039062914973748) (lf 368669) (lf 368669)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 792714901499150356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 94567328989228) (lf 118757591285786) (lf 1335435)) (node (lf 1368103) (lf 864776894657544220) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1080976068271767610) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990543024) (lf 1130511269750145062) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1695883) (lf 105562445103168) (lf 14497022040) (lf 1695883)) (node (lf 4228243495) (lf 8486322023603420708908) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1035933475868033088) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 81366008102920) (lf 3285391) (lf 3285391))) (node (node (lf 7822230218758660702340) (lf 7526974227183351070744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 9150404814656219037748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 8855473108646722584676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506497) (lf 6272568601973985820684) (lf 3506497) (lf 3506497))) (node (node (lf 86321998758028) (lf 8486457120597125791768) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144030826654) (lf 1035926878798266420) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927779) (lf 1130507970007253012) (lf 7449927779) (lf 7449927779)) (node (lf 3359103) (lf 7453340371076686266388) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 98961818288139) (lf 13153894432) (lf 11074117765)) (node (lf 12416589991) (lf 864776898818342940) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301381) (lf 119855223881786) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 1008922873824018516) (lf 122058542137406) (lf 3288604689)) (node (lf 35737416605713) (lf 7527136367765052981292) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406084) (lf 981901273039814740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 101165404733448) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 9150359763266782461976) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 8043645206227906461748) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 136347898544234) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473749) (lf 972854491231813644) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 8855446045267516456984) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 100064014319670) (lf 15235326147) (lf 15235326147)) (node (lf 925797) (lf 16442900502) (lf 925797) (lf 925797)) (node (lf 83572212318232) (lf 855766396733489174) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 352267) (lf 864791193341919286) (lf 93469628776486) (lf 352267)) (node (lf 90068884532267570048622602) (lf 9150593952646429409308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 136347495776314) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 138004682702958) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 119855828156506) (lf 8191327260602071187536) (lf 12013723795)) (node (lf 16174686381) (lf 918828890439909420) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348761) (lf 9150666041026793046100) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244315) (lf 1071950177184858120) (lf 3244315) (lf 3244315))) (node (node (lf 101165338640532) (lf 819738698957897752) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711688377) (lf 8043735278220454035508) (lf 16711688377) (lf 16711688377)) (node (lf 53332287299617) (lf 2056200) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490145) (lf 118756651761676) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 774704901707366428) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1116992771199778870) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 1130517866014703642) (lf 1957999) (lf 1957999)) (node (lf 83571944439832) (lf 999900282413105174) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 548899) (lf 94567328596012) (lf 909811792090497050) (lf 548899)) (node (lf 125905692565667) (lf 8855247889082935050268) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 105558888153146) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1130500274499485732) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582794) (lf 125353654517818) (lf 7453340386469849055280) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 810742496698466348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 981890280339488832) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007261) (lf 16846274670) (lf 2007261) (lf 2007261))) (node (node (lf 99516339658901) (lf 1117019160754192486) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 94566456573996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454554264) (lf 8855473103149164445786) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244337) (lf 14496235528) (lf 3244337) (lf 3244337))) (node (node (lf 981870491076804746) (lf 864774699795087384) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356211759) (lf 8486511179185817124916) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 1130514566540247052) (lf 15369789603) (lf 15369789603)) (node (lf 3506547) (lf 909808493555613716) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 94566456066059) (lf 11811553312) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1026906483658801180) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104516) (lf 1117009263874179130) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 1130517866820010022) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1035933476740448320) (lf 972888582535184458) (lf 1433759)) (node (lf 11879702695) (lf 819749698637578284) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 9150666030031676768320) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 909808493555515400) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 702645111867277336) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 98961818337332) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 125352782151780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195211) (lf 828747003226963980) (lf 3195211) (lf 3195211))) (node (node (lf 120956816359564) (lf 981868287690981400) (lf 120956816359564) (lf 120956816359564)) (node (lf 35738356162593) (lf 1080962875072053300) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 1130514567077117972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473791) (lf 7969876226739257507860) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221798021) (lf 1008905281637974068) (lf 13556596768) (lf 13221798021)) (node (lf 11812520100) (lf 8043735265026314502172) (lf 11812520100) (lf 11812520100)) (node (lf 130306155323533) (lf 1117015860944044090) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 16443113520) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 123154362794070) (lf 8191291221909447508030) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 8486367059599694495788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 1117009263874195540) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 262152) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 7084360455804573614104) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 864790091615698996) (lf 106115288719513) (lf 106115288719513)) (node (lf 105785658228184424664121374) (lf 137998775795720) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408215) (lf 93467883945996) (lf 3408215) (lf 3408215))) (node (node (lf 14966579351) (lf 1026904285038542872) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571944112152) (lf 999881586956828694) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1400971) (lf 1035927976698888203) (lf 107763280150566) (lf 1400971)) (node (lf 94569476931722) (lf 9150611967044938924060) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040730831) (lf 136347898544186) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 1130517868430622782) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 1116987273641639980) (lf 12953460881) (lf 12953460881)) (node (lf 6510288981) (lf 1026940568519524438) (lf 6510288981) (lf 6510288981)) (node (lf 3211553) (lf 1507336) (lf 3211553) (lf 3211553))) (node (node (lf 118759605084308) (lf 819738703521300504) (lf 118759605084308) (lf 118759605084308)) (node (lf 4228341787) (lf 954862084163272756) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401054597152) (lf 138003205521416) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457381) (lf 6493929535256949604372) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 981884782781349942) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929839) (lf 137999715434528) (lf 62129856929839) (lf 62129856929839)) (node (lf 85765799510027) (lf 7969849206241004863510) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1204357) (lf 94567328825388) (lf 7010555466210603302938) (lf 1204357)) (node (lf 15369347237) (lf 7084369465202851627036) (lf 15369347237) (lf 15369347237)) (node (lf 113813212455107) (lf 1035933474257109050) (lf 113813212455107) (lf 113813212455107)) (node (lf 1657386792661942320) (lf 1130514568150859812) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81605370723245044590002182) (lf 9329000506) (lf 12752191550) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8486313016404165951532) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 9150593972437638709312) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438225983) (lf 1130534362313244752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136316053) (lf 136348770959466) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 819754092120686644) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 9150666044325327929434) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 999917870841004040) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 8412634115505134338072) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 8486529193584326639668) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603336999258325028) (lf 1130485979774369812) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424633) (lf 6493992585651732906004) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 98965375107124) (lf 118759604551712) (lf 1409359877)) (node (lf 12282290339) (lf 85770363158556) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920055308) (lf 126450683002938) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056437) (lf 1130500274902138922) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 105562445430848) (lf 999917876880851032) (lf 1187857)) (node (lf 12819226795) (lf 981879282807029804) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 1117004865827684428) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 82465519747080) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834835) (lf 6641602569237720039448) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 1035926877187293236) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 1080990361923174502) (lf 14832853149) (lf 14832853149)) (node (lf 3440973) (lf 7453178237092054122508) (lf 3440973) (lf 3440973))) (node (node (lf 4228128799) (lf 83571340132376) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 100061329965110) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 1130488178931875862) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 702645113813434392) (lf 122055723565076) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 319495) (lf 1035926877187244043) (lf 999917870841004064) (lf 319495)) (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1080989262411497530) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 1130525564072607792) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 136348502523990) (lf 118760409858116) (lf 1543675923)) (node (lf 11879702701) (lf 864785694911365164) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788950) (lf 1026937271729553492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162391) (lf 122052099178504) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233365) (lf 8043591147639215128600) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614297241) (lf 7822338320538517733428) (lf 136901614297241) (lf 136901614297241)) (node (lf 123160269373598) (lf 137999849668616) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440987) (lf 7969786150348663422988) (lf 3440987) (lf 3440987))) (node (node (lf 35736342732825) (lf 1035911484293300248) (lf 35736342732825) (lf 35736342732825)) (node (lf 6778691653) (lf 9150449851752004452406) (lf 6778691653) (lf 6778691653)) (node (lf 1630361895557480490) (lf 1130494776270176282) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1008889888743620632) (lf 8191102048734865047574) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 80999653353768227677749252) (lf 100064014286859) (lf 122056931524646) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 9150620974244193681436) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 954868679890862144) (lf 1712209) (lf 1712209)) (node (lf 136356019617974) (lf 16443277380) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29138736029701) (lf 1080989263955099748) (lf 29138736029701) (lf 29138736029701)) (node (lf 8855301943827497320592) (lf 8486511174787770613804) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385241) (lf 1117015860944044118) (lf 5973385241) (lf 5973385241)) (node (lf 3195173) (lf 130854232637448) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 1008889885857628184) (lf 50031738740763) (lf 50031738740763)) (node (lf 483381) (lf 981883680853770292) (lf 483381) (lf 483381)) (node (lf 123709890961617) (lf 137998104789004) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391851) (lf 693635708623208468) (lf 3391851) (lf 3391851))) (node (node (lf 11476983971) (lf 8855211860285916020764) (lf 11476983971) (lf 11476983971)) (node (lf 5436383241) (lf 8486529194683838267446) (lf 5436383241) (lf 5436383241)) (node (lf 69826438324327) (lf 16845832224) (lf 69826438324327) (lf 69826438324327)) (node (lf 981870489734168604) (lf 111060741341206) (lf 981870489734168604) (lf 981870489734168604)))))) (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 7969930271034297679894) (lf 155653)) (node (lf 8338730055520019054755) (lf 7527082315773431414812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352457) (lf 1035927978309894198) (lf 5973352457) (lf 5973352457)) (node (lf 132507192058031) (lf 138002265882656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479126669) (lf 116553870163979) (lf 936849888971980842) (lf 112710479126669)) (node (lf 97318390292645) (lf 1080949680932519964) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 1008911876090413120) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905708437688) (lf 16845979722) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321931657363) (lf 125352782102539) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 1026915281496997932) (lf 12282405043) (lf 12282405043)) (node (lf 8120901657) (lf 126452293746774) (lf 8120901657) (lf 8120901657)) (node (lf 3309863) (lf 999903577189629960) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 1116976278525132824) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532509) (lf 1116991671688151092) (lf 532509) (lf 532509)) (node (lf 123709823844560) (lf 1130496974353940492) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309935) (lf 7453178241490100633620) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 1035922479140667403) (lf 107762474844186) (lf 1335431)) (node (lf 125905692565637) (lf 8855256896282189807644) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 981896874993221690) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507124990128) (lf 1130500274633703462) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695889) (lf 9060728890) (lf 936856486981271620) (lf 1695889)) (node (lf 3154468903) (lf 7084369473998944649260) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1026926276613275712) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 9395339272) (lf 3195139) (lf 3195139))) (node (node (lf 6641530511650192507012) (lf 6715317487938654404632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 8412535051706494795828) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 9150666047623862812768) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244351) (lf 7453151215494289850380) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 8043735262827291246616) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550638) (lf 1035926877456089140) (lf 105565935550638) (lf 105565935550638)) (node (lf 9003074083391570215076) (lf 1130496974890811412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3187075) (lf 972878684514615316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 954862082686615563) (lf 972881979022753824) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8486367050803601473564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 119853881704506) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 8781532989073698357310) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 1080958476085575724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237781) (lf 9150621000632472748108) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 936831191234035720) (lf 3195149) (lf 3195149))) (node (node (lf 819738705199775878) (lf 8412490000317058220056) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 7527136372163099492404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1117019159881777254) (lf 14832803997) (lf 14832803997)) (node (lf 3375445) (lf 882782497342226444) (lf 3375445) (lf 3375445))) (node (node (lf 4228112407) (lf 8855419023669752184856) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 100062672142390) (lf 5033730115) (lf 5033730115)) (node (lf 925799) (lf 1130500273559961622) (lf 925799) (lf 925799)) (node (lf 810731505138958360) (lf 7969930269934786052116) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 1138699) (lf 1116991671687872523) (lf 7231979450987862016036) (lf 1138699)) (node (lf 58827831861283) (lf 8412724189696705167388) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 1117019159478976570) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 138002669437008) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 122060286967896) (lf 12013707411)) (node (lf 132504104607919) (lf 8486421102795223040044) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603545) (lf 1080980466318524500) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 999890383049900040) (lf 3522841) (lf 3522841))) (node (node (lf 119307280507029) (lf 8855247886883911794712) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622837) (lf 9150503893848021368884) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 134703328296968) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375457) (lf 107761535320076) (lf 3375457) (lf 3375457))) (node (node (lf 87046200935750735069642768) (lf 9150666008041444212760) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 8855392018564662329398) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 16442933274) (lf 15906676909) (lf 15906676909)) (node (lf 1035911486507892760) (lf 12349259798) (lf 1035911486507892760) (lf 1035911486507892760))))) (node (node (node (node (lf 286731) (lf 810742494416699403) (lf 855768595756744730) (lf 286731)) (node (lf 11611185315) (lf 8264952078723155656732) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1116992771602710582) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 1130494776941264932) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 6346382602072256233604) (lf 119852807700491) (lf 7969849217236121141290) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 7084360466799689891884) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 105561572687936) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056429) (lf 16846094424) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670547) (lf 1080990361923141643) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 1035922480751755308) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 8855446081551400173658) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309867) (lf 1071964470836232200) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 8412580072309605793816) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 9150566944242804670516) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3359091) (lf 101165002129428) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 1080958476085461003) (lf 11006148640) (lf 1597579)) (node (lf 56628540203047) (lf 954848888547131420) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1117004865827602490) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 16443031590) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 981890281211904064) (lf 14899675230) (lf 1302663)) (node (lf 7449468967) (lf 819749697295401004) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1080969471202246720) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 792714901499052040) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957683957892) (lf 702645110525100056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544503480342) (lf 819754096684089396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029675162) (lf 9150621013826612281444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567))) (node (node (lf 120956816408724) (lf 954846691000483864) (lf 120956816408724) (lf 120956816408724)) (node (lf 105015575691422) (lf 1080962874132480052) (lf 105015575691422) (lf 105015575691422)) (node (lf 7449927719) (lf 1130511268542185492) (lf 7449927719) (lf 7449927719)) (node (lf 3383707) (lf 7674701299961603538964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 98965375336500) (lf 972885277557686304) (lf 13221601413)) (node (lf 12416589989) (lf 8265060165114212745244) (lf 12416589989) (lf 12416589989)) (node (lf 130306155323589) (lf 1026943867054456890) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 138001058758704) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 1035944469373550603) (lf 130854635290686) (lf 5436088337)) (node (lf 62126769446957) (lf 7822284272944942678060) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 1008922871206690900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162383) (lf 10334978056) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 774702707247513624) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 8265006135112823734324) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 1117024657439916144) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490133) (lf 90169349013516) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 9150593950447406153752) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 991333) (lf 16845553686) (lf 991333) (lf 991333)) (node (lf 864774700399067160) (lf 10066591766) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 614411) (lf 100064618528822) (lf 12349390886) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1008892086894460956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 8456585274) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 16443228222) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 119856096591962) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8412670155297269645356) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901719) (lf 1080980467258097748) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 855780690384781320) (lf 3277083) (lf 3277083))) (node (node (lf 118757524684948) (lf 7084369463003828371480) (lf 118757524684948) (lf 118757524684948)) (node (lf 136902151184537) (lf 8265096207105371308084) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457315920) (lf 138002265882632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 122055186694156) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839618) (lf 100064014549046) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129856929895) (lf 1130522264061280282) (lf 62129856929895) (lf 62129856929895)) (node (lf 774704907143184412) (lf 1071957876451164182) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785695783780396) (lf 972862187813208090) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 9150395794262824747036) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 981890277923356730) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211025) (lf 1130507971080994852) (lf 7584211025) (lf 7584211025))) (node (node (lf 7527046286980775231620) (lf 126450682773515) (lf 7969849220534656024624) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 8043591158634331406380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 8412724209487914467392) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941725) (lf 1130517869235929162) (lf 1941725) (lf 1941725))) (node (node (lf 117108525703317) (lf 126452293746699) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 9150666019036560490540) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006204568) (lf 1035947769519194202) (lf 136354006204568) (lf 136354006204568)) (node (lf 3260721) (lf 14898937864) (lf 3260721) (lf 3260721))) (node (node (lf 981871590588432522) (lf 7822338305145354944536) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956087) (lf 8855446060660679245876) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 1130517865075179532) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 936830091722489876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 94567329153068) (lf 104465953177632) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 85769020981276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12248998395249496195084) (lf 116556688949306) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 1130522264866586662) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 105562445267008) (lf 972891881070067792) (lf 1695903)) (node (lf 12819243183) (lf 864785690750566444) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 1080969472141819968) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 936830091722391560) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 8855139800492854706200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 981883680853540916) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 9150666049822886068324) (lf 15101305051) (lf 15101305051)) (node (lf 3260747) (lf 7010456379322219577356) (lf 3260747) (lf 3260747))) (node (node (lf 1302559) (lf 1008889885857857560) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 1116991672091082804) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130857387704486) (lf 1130517865612050452) (lf 130857387704486) (lf 130857387704486)) (node (lf 3506559) (lf 111060607123476) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 1008905281906409524) (lf 13959299104) (lf 1105927)) (node (lf 12349391012) (lf 8486457122796149047324) (lf 12349391012) (lf 12349391012)) (node (lf 121509793800333) (lf 123153758814266) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 16845766704) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 125353654517846) (lf 8191327250706466537534) (lf 14027202705)) (node (lf 91882494649641645491191824) (lf 864785693569187884) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65427317907479) (lf 9150593983432754987092) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293455) (lf 111055640723464) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 7527082313574408159256) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 8855301945472603127860) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195679) (lf 137999044263944) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424599) (lf 7969759128750899150860) (lf 3424599) (lf 3424599))) (node (node (lf 14966841503) (lf 8855464059666025971736) (lf 14966841503) (lf 14966841503)) (node (lf 5167947843) (lf 8412580088802280210486) (lf 5167947843) (lf 5167947843)) (node (lf 1630363545429098570) (lf 1130534358420930582) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 83568655269899) (lf 6272631657866327261206) (lf 83568655269899) (lf 83568655269899)))) (node (node (node (lf 1663115) (lf 1035927979182309430) (lf 7969876236634862157862) (lf 1663115)) (node (lf 95668988559498) (lf 1026906485403975708) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 8265060184905422045248) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 1130522266477199422) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1117015860944044043) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 8486484153190006341676) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1080983764853276758) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 111063023042568) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 864774695634288664) (lf 1269787) (lf 1269787)) (node (lf 3959775259) (lf 8855392017465150701620) (lf 3959775259) (lf 3959775259)) (node (lf 123710025212121) (lf 138003608223752) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506533) (lf 828744804740546580) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 8412724203990356328502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574823) (lf 137999849668640) (lf 69826572574823) (lf 69826572574823)) (node (lf 85771235573788) (lf 8191210135125922136086) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 1335429) (lf 981879286095626284) (lf 12349292570) (lf 1335429)) (node (lf 12148056197) (lf 7527091322972686172188) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 105560230330426) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107217) (lf 1130517866685792292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187979) (lf 131950724382778) (lf 972881985465417790) (lf 1187979)) (node (lf 3288719403) (lf 8855247897879028072492) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 1008911878103760960) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1720444884563640414) (lf 1130534363252768862) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 99516339626117) (lf 1117024658043895920) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 7084369478396991160372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 1080983765792981082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408183) (lf 6272559594774731063308) (lf 3408183) (lf 3408183))) (node (node (lf 2214830107) (lf 8486421091800106762264) (lf 2214830107) (lf 2214830107)) (node (lf 96114251527134608856825886) (lf 1026919678201331764) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 125909316706469) (lf 1130488178797658132) (lf 125909316706469) (lf 125909316706469)) (node (lf 3449251) (lf 6494019607249497178132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 864790088797028363) (lf 122058139484192) (lf 2483101701)) (node (lf 15503515811) (lf 7822284264148849655836) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 136347495612474) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 138001058709546) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 1026932871938015243) (lf 1071975470918910040) (lf 1140957193)) (node (lf 16040452267) (lf 1008900880973905964) (lf 16040452267) (lf 16040452267)) (node (lf 12544182333624451366932) (lf 9150593979034708475980) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 792716001010696200) (lf 3227913) (lf 3227913))) (node (node (lf 100615985504407) (lf 774702702684110872) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 98963160514612) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1117019159479009382) (lf 15101305045) (lf 15101305045)) (node (lf 3457357) (lf 7969687071156861091852) (lf 3457357) (lf 3457357))) (node (node (lf 6375612447) (lf 8265123213309972791320) (lf 6375612447) (lf 6375612447)) (node (lf 12953567416) (lf 981884780365168694) (lf 12953567416) (lf 12953567416)) (node (lf 7584145509) (lf 137998775877654) (lf 7584145509) (lf 7584145509)) (node (lf 702645106632753163) (lf 7674755343157132083220) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 1237127) (lf 98963160465419) (lf 93469494558756) (lf 1237127)) (node (lf 32438747504683) (lf 1080949679992782876) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854107422429315212) (lf 1117018059967332410) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 138001461477438) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 136348770959446) (lf 122058944790596) (lf 1812111379)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1035944469642133588) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 765702099425329160) (lf 3211543) (lf 3211543))) (node (node (lf 48929945329673) (lf 8264952076524132401176) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 8043699249423435006004) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708908190) (lf 138000118136840) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473755) (lf 1071957875780075532) (lf 3473755) (lf 3473755))) (node (node (lf 53328528777241) (lf 8855473066865280729112) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 864791192469504054) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177957) (lf 1130496975293464602) (lf 16175177957) (lf 16175177957)) (node (lf 1026904286984699928) (lf 6494019608349008805910) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 81000833945388945089052676) (lf 100064887291958) (lf 8191327237512327004198) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1035913684658733084) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 8265096213702441074752) (lf 6510223439) (lf 6510223439)) (node (lf 2039929) (lf 16845930564) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 1080989262411497483) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1080989262411497558) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162407) (lf 882809985133166600) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 1026904284635545624) (lf 50031738707987) (lf 50031738707987)) (node (lf 483373) (lf 1008905279020646452) (lf 483373) (lf 483373)) (node (lf 1013431976714764496) (lf 1103472078054785036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3441003) (lf 6272586620770541846548) (lf 3441003) (lf 3441003))) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 729157) (lf 8855464076158700388406) (lf 729157) (lf 729157)) (node (lf 69826438324303) (lf 138001460477984) (lf 69826438324303) (lf 69826438324303)) (node (lf 981870486713761803) (lf 114359276273686) (lf 981870486713761803) (lf 981870486713761803)))))) (node (node (node (node (node (lf 286725) (lf 1035913683047514123) (lf 8191327228716233981974) (lf 286725)) (node (lf 1351717) (lf 7822230220953321111580) (lf 1351717) (lf 1351717)) (node (lf 663561) (lf 100064014712886) (lf 663561) (lf 663561)) (node (lf 131957436235982) (lf 138002668584992) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552868493) (lf 116557561364538) (lf 972878685991010346) (lf 112711552868493)) (node (lf 97318390292621) (lf 1116978477951549468) (lf 97318390292621) (lf 97318390292621)) (node (lf 7584096337) (lf 1026926274868330560) (lf 7584096337) (lf 7584096337)) (node (lf 1121531563521802424) (lf 16443375696) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516071190675) (lf 126450951569419) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 1035922479409578028) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 1117024657037197398) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 1071961172301299720) (lf 3326247) (lf 3326247))) (node (node (lf 87421711769747) (lf 83571339903000) (lf 87421711769747) (lf 87421711769747)) (node (lf 434221) (lf 98964502921268) (lf 434221) (lf 434221)) (node (lf 1859683) (lf 1103478675124649996) (lf 1859683) (lf 1859683)) (node (lf 3342703) (lf 7969687075554907602964) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 1035922481624170540) (lf 7969876230037792391194) (lf 1597575)) (node (lf 125906229436549) (lf 9150404801462079504412) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982089117834) (lf 1008918473160097850) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1085498367919390896) (lf 138001058676774) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302667) (lf 9329164346) (lf 13557497930) (lf 1302667)) (node (lf 4228243499) (lf 7527091331768779194412) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1035933474525855808) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 909804095508938760) (lf 3219847) (lf 3219847))) (node (node (lf 7822122132367603810436) (lf 702645108646051864) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437260579116744491030) (lf 8486322028001467220020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066907) (lf 1117015861346893920) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277119) (lf 7969660049559096819724) (lf 3277119) (lf 3277119))) (node (node (lf 121506572230797) (lf 8265096191712208519192) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565935550622) (lf 8855473082258443518004) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820014244) (lf 1130500273425743892) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3219847) (lf 999900282278887444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 954862086377865268) (lf 999903577189629984) (lf 4630683653)) (node (lf 11879637157) (lf 864776897476165660) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 1080983764853276730) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1130517867088445482) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 116557292945492) (lf 114361960628286) (lf 3288473609)) (node (lf 1450033) (lf 1116987273641410604) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1117004865827848268) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 972859988789870600) (lf 3244301) (lf 3244301))) (node (node (lf 819742003801809030) (lf 8486276976612030644248) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651826838) (lf 7822284277342989189172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 1117024657037197418) (lf 14832738461) (lf 14832738461)) (node (lf 3391829) (lf 9395503116) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 981868290106933272) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1080963973643714614) (lf 13624713411) (lf 13624713411)) (node (lf 991335) (lf 138001058545686) (lf 991335) (lf 991335)) (node (lf 819738704125280280) (lf 792716001010778134) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 106507) (lf 1116991672963498036) (lf 107763145932836) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8486511165991677591580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 126452293746746) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 138003206307928) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 119856096428122) (lf 130856782774366) (lf 14161191059)) (node (lf 12953460909) (lf 8855355984270085161004) (lf 12953460909) (lf 12953460909)) (node (lf 6510288983) (lf 1117009263874359380) (lf 6510288983) (lf 6510288983)) (node (lf 3162395) (lf 792726996127137800) (lf 3162395) (lf 3162395))) (node (node (lf 119309428007063) (lf 9150395792063801491480) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614280857) (lf 918833288486420532) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690018337) (lf 138001863180296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408225) (lf 7969876222341210996748) (lf 3408225) (lf 3408225))) (node (node (lf 87046201075363972919787536) (lf 1116976278928293912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 954863185017077814) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 16845586458) (lf 15906480301) (lf 15906480301)) (node (lf 1080947482513244184) (lf 936849887629803542) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 286739) (lf 810742500255236140) (lf 882790193923620890) (lf 286739)) (node (lf 12148056227) (lf 8486313007608072929308) (lf 12148056227) (lf 12148056227)) (node (lf 50032947060803) (lf 918839882200645690) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317645164718) (lf 1103475378200330276) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7526974222789667537028) (lf 119856096297018) (lf 7453367404769078444074) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 8412697187890150195264) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056413) (lf 16846143582) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283283) (lf 1080990363735162982) (lf 117110136283283) (lf 117110136283283)) (node (lf 819754100241744018) (lf 1080958476085968940) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136354476007636) (lf 9150593986731289870426) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178801) (lf 13556596744) (lf 3178801) (lf 3178801))) (node (node (lf 8043492070650799079562) (lf 8486367048604578218008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 981883683269722164) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 16442818572) (lf 15504023779) (lf 15504023779)) (node (lf 3391859) (lf 855765297221861396) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 1080958477897957420) (lf 11140382752) (lf 1335443)) (node (lf 10846928735012479320070) (lf 981870486714007580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1008922871206674490) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 16845684774) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1026926277485690944) (lf 15973417070) (lf 1433735)) (node (lf 7449600047) (lf 8855256905078282829868) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1116998268758081600) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 101165002031112) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309060) (lf 8264843990133075312664) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 864790088797077556) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1035953267077333092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375433) (lf 82472767504396) (lf 3375433) (lf 3375433))) (node (node (lf 120956816408716) (lf 8855392002071987912728) (lf 120956816408716) (lf 120956816408716)) (node (lf 1581121) (lf 1116991671688314932) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 16442884116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408255) (lf 7969849205141493235732) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 981883680853491723) (lf 999906875724562464) (lf 11074183301)) (node (lf 101166882275492) (lf 9150503880653881835548) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724033677) (lf 1035951066443415610) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 1117009264881107028) (lf 7969903271426765963326) (lf 5436219409)) (node (lf 62125695672337) (lf 8265006130714777223212) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 1026937269984608340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 96760244731912) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 6715425574329711493144) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 8412580087702768582708) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701911) (lf 137998104625160) (lf 69825498701911) (lf 69825498701911)) (node (lf 3539285) (lf 7969732107153134878732) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 1008889887871205400) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 864791189785149494) (lf 15235375299) (lf 15235375299)) (node (lf 991345) (lf 1130514567211335702) (lf 991345) (lf 991345)) (node (lf 918817895927611416) (lf 936831191234117654) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 1155211) (lf 1008906381149601846) (lf 972878685722574886) (lf 1155211)) (node (lf 783720904639398026) (lf 8486529180390187106332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 1117024657037197370) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 16845881406) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 1026943869403299936) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 9150539918246993887276) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401625) (lf 1117009264277127252) (lf 5973401625) (lf 5973401625)) (node (lf 3522845) (lf 11811553288) (lf 3522845) (lf 3522845))) (node (node (lf 972878684850667668) (lf 7822239225953552613400) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16711622809) (lf 8412670159695316156468) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457315872) (lf 138002668584968) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3539297) (lf 8191327223218675843084) (lf 3539297) (lf 3539297))) (node (node (lf 2885984291) (lf 7527046286976412385308) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 8265123229802647207990) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574827) (lf 1130525562596212762) (lf 69826572574827) (lf 69826572574827)) (node (lf 810733698323546123) (lf 104463671476246) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1106053) (lf 918828887084204043) (lf 7010501423015074758682) (lf 1106053)) (node (lf 12148121765) (lf 810733703289798684) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 1008911876090232890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210993) (lf 16443015204) (lf 7584210993) (lf 7584210993))) (node (node (lf 139271) (lf 7114014727) (lf 8191210149419573297200) (lf 139271)) (node (lf 1062944631225090188) (lf 8264952087519248678956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353681) (lf 8486511185782886891584) (lf 132506252353681) (lf 132506252353681)) (node (lf 137455329968348) (lf 1130525565817438282) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 99516071190661) (lf 126453166358630) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1080958477025542188) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354476007576) (lf 1080983764853407834) (lf 136354476007576) (lf 136354476007576)) (node (lf 3309873) (lf 15972810760) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 8043699234030272217112) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 9150593965840568942644) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 1130525561656688652) (lf 15504007331) (lf 15504007331)) (node (lf 3375481) (lf 972858889278324756) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 819754091852234763) (lf 107764488110112) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1080949679992553500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 119852807929914) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 1130534359494672422) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 1116998270033264704) (lf 999913478834339920) (lf 1695919)) (node (lf 16040468655) (lf 918828887084318764) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1116998269160849472) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 972858889278226440) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 9150287705672744402968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 1008905279020417076) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 1080989263351119972) (lf 14832853205) (lf 14832853205)) (node (lf 3375437) (lf 7231817308207136849932) (lf 3375437) (lf 3375437))) (node (node (lf 2214846491) (lf 1035911484024733720) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 864791188308705334) (lf 106115691389105) (lf 106115691389105)) (node (lf 135255434215590) (lf 1130525562193559572) (lf 135255434215590) (lf 135255434215590)) (node (lf 123154362793995) (lf 114359142055956) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 73735) (lf 1026919677798285323) (lf 14496235552) (lf 73735)) (node (lf 12349472934) (lf 954848890023739420) (lf 12349472934) (lf 12349472934)) (node (lf 130305886822541) (lf 1035953265466703930) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 1130514568956166192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 114361021636748) (lf 126450683002891) (lf 8781623061066245931070) (lf 114361021636748)) (node (lf 11216124835161333678096) (lf 8855301941074556616748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856315822162) (lf 8855464092651374805076) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195157) (lf 114354578259976) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 7822230218754297856024) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 9150449850652492824628) (lf 12416639129) (lf 12416639129)) (node (lf 123160269373646) (lf 16844587016) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490135) (lf 7010555458514021908492) (lf 3490135) (lf 3490135))) (node (node (lf 999903581552459926) (lf 9150611964845915668504) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5704884293) (lf 8486367065097252634678) (lf 5704884293) (lf 5704884293)) (node (lf 1630363545429098538) (lf 137999044313114) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 981868287690473483) (lf 6493992586751244533782) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 1155085) (lf 1080963975187660854) (lf 111061815083046) (lf 1155085)) (node (lf 1417261) (lf 1035913683316555804) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8412634137495366893632) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 1130525565012131902) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 1117015862219309152) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 981879283881033772) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 1117012562409111638) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277089) (lf 118759604551688) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 918817891968040984) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 9150539922645040398388) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212113) (lf 1130485979237498892) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309929) (lf 7674521155976508391444) (lf 3309929) (lf 3309929))) (node (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276964839556) (lf 9150593966940080570422) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856897103) (lf 138000118136864) (lf 62129856897103) (lf 62129856897103)) (node (lf 864776899690758172) (lf 107762206408726) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 1597573) (lf 1008900883859898412) (lf 972878684917268506) (lf 1597573)) (node (lf 15369412773) (lf 7822239228152575868956) (lf 15369412773) (lf 15369412773)) (node (lf 8043708269824413548682) (lf 1080969471201902650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 1130525563267301412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187975) (lf 136348502523962) (lf 999903583229689918) (lf 1187975)) (node (lf 3288719399) (lf 9150395803058917769260) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906966672) (lf 8486529200181396406336) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1720444884563640382) (lf 738667307118723080) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108525670533) (lf 1117024658312331376) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098977826827436180) (lf 7527091336166825705524) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 1117012562812010586) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424567) (lf 828743704692031500) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 8855355973274968883224) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 8855464075059188760628) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260036) (lf 137998641659924) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473785) (lf 7010555462912068419604) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 864790093830291508) (lf 130854232637472) (lf 4630585349)) (node (lf 12282355879) (lf 864776896133988380) (lf 12282355879) (lf 12282355879)) (node (lf 121510062301387) (lf 8456421434) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007251) (lf 1130507971483648042) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 1035940071326973963) (lf 107764890763326) (lf 2214731789)) (node (lf 12819226791) (lf 1026915279751823404) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 9150611993433217990732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 101165136265224) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 7527046284777389129752) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 1080962874132086836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 126452293779558) (lf 15101305037) (lf 15101305037)) (node (lf 3490125) (lf 765688905285763084) (lf 3490125) (lf 3490125))) (node (node (lf 2080595991) (lf 8412697165899917639704) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 1008906378532044854) (lf 12953567408) (lf 12953567408)) (node (lf 8121016421) (lf 1130493676490096662) (lf 8121016421) (lf 8121016421)) (node (lf 702645114081869848) (lf 7969903248337021779988) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1368199) (lf 98965375500340) (lf 7969759141945038684196) (lf 1368199)) (node (lf 58827026571307) (lf 1116978477548617756) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898083468) (lf 125352782102586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007221) (lf 2007224) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 9060728918) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 132503030849709) (lf 918828887755554860) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 8855473099850629562452) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 792723697592205320) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233353) (lf 8412526029114077249560) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288703129) (lf 8412634130898297126964) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160269275294) (lf 138000520839176) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490139) (lf 7231979437793722482700) (lf 3490139) (lf 3490139))) (node (node (lf 53330676293661) (lf 1035911485635477528) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 8412634131997808754742) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 1130500273828397082) (lf 16175177933) (lf 16175177933)) (node (lf 1026904287253135384) (lf 7010555464011580047382) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 81000834017446539126980612) (lf 105557411708939) (lf 96768432144426) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 1116978477548781596) (lf 3020251173) (lf 3020251173)) (node (lf 7583965263) (lf 8412670166292385923136) (lf 7583965263) (lf 7583965263)) (node (lf 206716307161176) (lf 1103500669115629636) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46732801187861) (lf 1080989264223535204) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1026915280154820652) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 1117018059967332438) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 12751192072) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1035911484024504344) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483357) (lf 1026919677798563892) (lf 483357) (lf 483357)) (node (lf 123709958095064) (lf 1130493675819008012) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457387) (lf 828747003763834900) (lf 3457387) (lf 3457387))) (node (node (lf 15235080355) (lf 6715425576528734748700) (lf 15235080355) (lf 15235080355)) (node (lf 5973254153) (lf 9150611981338590085174) (lf 5973254153) (lf 5973254153)) (node (lf 110620845065368920025317422) (lf 138001863180320) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 981870490002604060) (lf 118757322850326) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 548869) (lf 1035913685531148316) (lf 765696601867157530) (lf 548869)) (node (lf 55528894341157) (lf 810733700605444124) (lf 55528894341157) (lf 55528894341157)) (node (lf 729097) (lf 9150666024534118629430) (lf 729097) (lf 729097)) (node (lf 131957436235950) (lf 138003608223776) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293049477) (lf 5771837451) (lf 7231979454286396899370) (lf 95118293049477)) (node (lf 95119232770189) (lf 6715425585324827770924) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487312) (lf 1080969471202082880) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905573990584) (lf 16846028880) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117108257235091) (lf 126453166194790) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 8855473077860397006892) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493337) (lf 131949851967574) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195179) (lf 13153894408) (lf 3195179) (lf 3195179))) (node (node (lf 120407194837147) (lf 7822284261949826400280) (lf 120407194837147) (lf 120407194837147)) (node (lf 434205) (lf 8265123228703135580212) (lf 434205) (lf 434205)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3375473) (lf 765693303332274196) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 94565113888779) (lf 114359544709146) (lf 1204363)) (node (lf 8412526040113556504708) (lf 819740902544556060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 112157300195386) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 1130507971215212582) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433739) (lf 105562176667712) (lf 13960151120) (lf 1433739)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 8855473088855513284672) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 675621309442588680) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957885309074) (lf 7084252369413516525592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11437512784544503578646) (lf 8855256909476329340980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1035953265735155812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 8412670144302153367576) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565935485086) (lf 9150620987438333214772) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892455) (lf 138001058529300) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 104463537258516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 98965106901044) (lf 1071961172301299744) (lf 10000375941)) (node (lf 12416508069) (lf 9150449837458353291292) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 1117012562409111610) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 1130525563669954602) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 116554004594699) (lf 118760007204926) (lf 5435957257)) (node (lf 35737416622125) (lf 94566456180780) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 9150666036628746534988) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 999881586956746760) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 774702705905336344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 864790090273521716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 131949851967594) (lf 1826911) (lf 1826911)) (node (lf 3424597) (lf 909804095509102604) (lf 3424597) (lf 3424597))) (node (node (lf 6375858207) (lf 8486511163792654336024) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1116992771199549494) (lf 14161584323) (lf 14161584323)) (node (lf 8121098341) (lf 1130507970141470742) (lf 8121098341) (lf 8121098341)) (node (lf 83571943882776) (lf 101165136347158) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 221195) (lf 100064886734902) (lf 122056797306916) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8855446047466539712540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 131948912394298) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 138003608961118) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1117012563684425818) (lf 8191327257303536304202) (lf 10403111059)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 116556689129556) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 11408850952) (lf 3195163) (lf 3195163))) (node (node (lf 119309428007061) (lf 810731504266543128) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526425) (lf 954862082821095476) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 2007048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440993) (lf 111060070252556) (lf 3440993) (lf 3440993))) (node (node (lf 87046201075363972785569808) (lf 6641602571436743295004) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907840311429) (lf 1026920777310191670) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080994217999302828) (lf 1130514567479771162) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1116976279532273688) (lf 972878684648833046) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 548883) (lf 819749699509993516) (lf 10335027226) (lf 548883)) (node (lf 15369281699) (lf 810733701947621404) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 954868679756480570) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 1103478676735262756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046280383705464964) (lf 123154631229498) (lf 130853293113386) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 7822230229749414133804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 8855419045659984740416) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007277) (lf 16443621486) (lf 2007277) (lf 2007277))) (node (node (lf 86321931657349) (lf 1117019159478976523) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 1116987273641803820) (lf 1482805) (lf 1482805)) (node (lf 123159866671256) (lf 9150612001129799385178) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211569) (lf 13959299080) (lf 3211569) (lf 3211569))) (node (node (lf 981871590655615114) (lf 9150449835259330035736) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823350956091) (lf 8412724202890844700724) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 16845471756) (lf 15369789635) (lf 15369789635)) (node (lf 3424627) (lf 9932374036) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 855780690384781344) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1008892084880883740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1026937269984591930) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1035933474257109003) (lf 936859785516154954) (lf 1695879)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 105561572851776) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 9932275720) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 8486204919017992585240) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 954862082686664756) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 1080989262411546724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457353) (lf 6272586616372495335436) (lf 3457353) (lf 3457353))) (node (node (lf 990878240020267148) (lf 9150539907251877609496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592289) (lf 9150666023434607001652) (lf 4362592289) (lf 4362592289)) (node (lf 135255904018658) (lf 16845537300) (lf 135255904018658) (lf 135255904018658)) (node (lf 3441023) (lf 107762072190996) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 981883684142137396) (lf 1071964470836232224) (lf 13221666949)) (node (lf 101166882275492) (lf 918820094346887196) (lf 101166882275492) (lf 101166882275492)) (node (lf 121510062301325) (lf 123152416636986) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 1130511270421233712) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1117009265149542484) (lf 7969930293024530235454) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 1080980466318360660) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 12348293128) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 810731499703140376) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 8486367063997741006900) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451415) (lf 134700106678280) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359063) (lf 91268860657676) (lf 3359063) (lf 3359063))) (node (node (lf 12819095703) (lf 8486529178191163850776) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064244931) (lf 8043645207327418089526) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1621361844068073572) (lf 1130517865746268182) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 954846692946640920) (lf 972859988789952534) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1269899) (lf 1026920779927552054) (lf 8191210143922015158310) (lf 1269899)) (node (lf 95669055742090) (lf 8855464061865049227292) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966989007) (lf 131949851967546) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 1130514569895690302) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1035951066443415563) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 1080958476085805100) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882073) (lf 1008926169741606998) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178785) (lf 104465953177608) (lf 3178785) (lf 3178785))) (node (node (lf 118759605084310) (lf 8412535036313332006936) (lf 118759605084310) (lf 118759605084310)) (node (lf 9150449853405433594008) (lf 8486457135990288580660) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12986944728738332016672) (lf 134704670638088) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424613) (lf 675621310113693716) (lf 3424613) (lf 3424613))) (node (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 8486484158687564480566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929871) (lf 1130534358689366042) (lf 62129856929871) (lf 62129856929871)) (node (lf 810733704162213916) (lf 7674701301061115166742) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1138821) (lf 954857688331354156) (lf 7010528444612839030810) (lf 1138821)) (node (lf 11611185285) (lf 819740897981153308) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 1026926274868150330) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856716849) (lf 16845668388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 7114014731) (lf 7969876242132420296752) (lf 385041)) (node (lf 1062946280693858444) (lf 8412526040109193527340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670284) (lf 1008911876761583680) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826975096895) (lf 1130525566220091472) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117108257235077) (lf 131948912394251) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319140) (lf 1116987274044571692) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867454554264) (lf 119855224012890) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3522869) (lf 999913472794427400) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 8265060162915189489688) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 1008905281033994292) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069)) (node (lf 3408249) (lf 6272631656766815633428) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 98959939239947) (lf 1507360) (lf 872488965)) (node (lf 11745419427) (lf 1116978477548388380) (lf 11745419427) (lf 11745419427)) (node (lf 1495237412451287052) (lf 123151745466426) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 1103478677137915946) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 105561572507659) (lf 1071971072872398928) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 954857684640153644) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 9150539935839179931724) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 999880487445102600) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 702645113209454616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669463) (lf 1026919677798334516) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 1117018060370149476) (lf 14832853197) (lf 14832853197)) (node (lf 3391821) (lf 84671790792716) (lf 3391821) (lf 3391821))) (node (node (lf 2214846487) (lf 1116976278525362200) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 954863182198292534) (lf 106115624272048) (lf 106115624272048)) (node (lf 135255904018598) (lf 1130534358286712852) (lf 135255904018598) (lf 135255904018598)) (node (lf 126452897726475) (lf 118757188632596) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 188423) (lf 1026919680415924276) (lf 14898937888) (lf 188423)) (node (lf 12349472932) (lf 8855392004271011168284) (lf 12349472932) (lf 12349472932)) (node (lf 8707854109071898132676) (lf 125351439925306) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040053) (lf 1130517867491098672) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 126453166162006) (lf 114362363281476) (lf 1204243)) (node (lf 11216124835161333661712) (lf 9150449846254446313516) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151126) (lf 9150611997831264501844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 118753161641992) (lf 3227925) (lf 3227925))) (node (node (lf 18143619751945) (lf 810731501582188568) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 864790092957876276) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 137999715434504) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391835) (lf 96766418878476) (lf 3391835) (lf 3391835))) (node (node (lf 53328528793629) (lf 1026904286380720152) (lf 53328528793629) (lf 53328528793629)) (node (lf 6778626117) (lf 864791191127326774) (lf 6778626117) (lf 6778626117)) (node (lf 1630363545428901930) (lf 1130493676758532122) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1008889888475185176) (lf 91269531746326) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 42334217805837) (lf 1116992772475125814) (lf 118758396592166) (lf 42334217805837)) (node (lf 26941055131685) (lf 8855473069064303984668) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 918839885556187200) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 1130534361105285182) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 1035953265466703883) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 8412724198492798189612) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 1026943867054456918) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 122058139484168) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 981868287690752024) (lf 50031738724379) (lf 50031738724379)) (node (lf 532539) (lf 954862085505450036) (lf 532539) (lf 532539)) (node (lf 123710025179345) (lf 1130488178260787212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359083) (lf 7969669061156398088212) (lf 3359083) (lf 3359083))) (node (node (lf 15235063971) (lf 774704904928591900) (lf 15235063971) (lf 15235063971)) (node (lf 663621) (lf 1008906380545622070) (lf 663621) (lf 663621)) (node (lf 69826572574799) (lf 138000520839200) (lf 69826572574799) (lf 69826572574799)) (node (lf 954848888546885643) (lf 8781532967083465801750) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1138823) (lf 1026915279751708683) (lf 104463939911706) (lf 1138823)) (node (lf 15369281669) (lf 8264961085922410414108) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 1116998268757737530) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057660081) (lf 1130534359360454692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302673) (lf 136347495383051) (lf 1071961177267748926) (lf 1302673)) (node (lf 4228259887) (lf 810742499382820908) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 1026926275271098432) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563509310) (lf 765688905285599240) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117110136348821) (lf 136348771008632) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296204436) (lf 7822239241346715402292) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558297154224275482) (lf 8486529217773582450784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506487) (lf 7010429357724455305228) (lf 3506487) (lf 3506487))) (node (node (lf 18143888187405) (lf 9150503878454858579992) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 9150611980239078457396) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820260004) (lf 1130493676355878932) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506553) (lf 855785094202769428) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 918833285130780683) (lf 882809985133166624) (lf 1409392645)) (node (lf 15503581351) (lf 8265006121918684200988) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323595) (lf 1008926169741606970) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007219) (lf 16443064362) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1080976069815566412) (lf 7674728344649111994430) (lf 3288473613)) (node (lf 16040452263) (lf 1035922479140782124) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1026932873683042380) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 855766396733407240) (lf 3293449) (lf 3293449))) (node (node (lf 6715326495144419672198) (lf 774702704563159064) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 1116991671687921716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 9150666050922397696102) (lf 15101304989) (lf 15101304989)) (node (lf 3178833) (lf 101164465258508) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 8486484142194890063896) (lf 4228112411) (lf 4228112411)) (node (lf 12953518256) (lf 1026920777309962294) (lf 12953518256) (lf 12953518256)) (node (lf 843877) (lf 1130494776001740822) (lf 843877) (lf 843877)) (node (lf 774702708119928856) (lf 8191264177221939052564) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1677795333) (lf 1080962874132037643) (lf 96768029491236) (lf 1677795333)) (node (lf 58827831877675) (lf 9150566931048665137180) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 126450951569466) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 2056376) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 8456421387) (lf 130855440597066) (lf 10134659219)) (node (lf 12953460911) (lf 8265060173910305767468) (lf 12953460911) (lf 12953460911)) (node (lf 5973401685) (lf 9150621005030519259220) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 11006148616) (lf 3277079) (lf 3277079))) (node (node (lf 10330573015638421454868) (lf 8486313005409049673752) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184565) (lf 8486421107193269551156) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610177917086) (lf 16845832200) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277151) (lf 104463000387596) (lf 3277151) (lf 3277151))) (node (node (lf 53330676293657) (lf 1080947480969691160) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 8412670160794827784246) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 138001058578458) (lf 16175177901) (lf 16175177901)) (node (lf 1035911486239457304) (lf 855785094336987158) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 81000834017453136398098442) (lf 105562444922938) (lf 7969786166841337839658) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 85770363551772) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 9150539929242110165056) (lf 6510223437) (lf 6510223437)) (node (lf 136905775325369) (lf 1130525565414785092) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83417800140907063963435012) (lf 1117018060974129252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 8855464070661142249516) (lf 3959857203) (lf 3959857203)) (node (lf 6510288921) (lf 125352782102614) (lf 6510288921) (lf 6510288921)) (node (lf 3227943) (lf 936853181466918920) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 83569997725720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532533) (lf 1035926877187522612) (lf 532533) (lf 532533)) (node (lf 123709958095056) (lf 1130494775330652172) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506539) (lf 7010456383720266088468) (lf 3506539) (lf 3506539))) (node (node (lf 12013887651) (lf 810733698726395932) (lf 12013887651) (lf 12013887651)) (node (lf 565257) (lf 1026920779055136822) (lf 565257) (lf 565257)) (node (lf 110621361578709332299202606) (lf 2007072) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1008892087498440732) (lf 122055857782806) (lf 1008892087498440732) (lf 1008892087498440732)))))))
set_option maxRecDepth 524288 in
private def p28361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8416a870d0d421b2c37d8099046647028e2cd3918c2097c16851c380b238b28e0c1791bb146fe0f48272a37b07bc117518580da1a248c251bb84be31828dcc64d0c820d0c8dbc3bf074545d601682729cc716ac1174d8980de45d258ac6890abd002615e80090366466a57acb07162a2c32004ce9115ea00246c44825906620a42fc8824962b17e458a4d89857a398c1df83a3074e0cec0e98e4b054e01a46c4827b017e399c6e2846b00ae46d604c86cb0d421c3430a82d09cc70a9c03482bd048e0cc41d183ab075a074c0e791b5236e398c6bc8d751afa096c6a651b79bee38446ae825b1b85398e034827b017e398a8dac46b1d192bd6004918f22f60af47488e3b06622bd41d551b380c2000c09942d385a602628d8c079059e45b636187a50e1d3866039846d016d00260048247057a01b48d38e9122da06cc0e981cf03960efc1d183211b8a392c6cf8e18a323464404c51af8f261b728d6ccb3195617e465351ab8dba46763c986ce9c33357c02b82a1018a37e46ef8e1902a203748c8c6d1222e04ca8b6c2bd22c90b4e36982d30d5b1ab438a4e63854245cc02b8dca9b3f019c0348dda9adb03340628d6c80130af4004919c9a2b1e8c36c40098d160af403691a705223a4404f81b303a6073c0e58af500d20a9c0048e111b7a375c6f88e1d019211ac6cf8d1502a2355a6cfc06d032a065c04580471b3d002674882bd00da469c57a82a700d2073c0e981b3001237dc6e18e5908d6096c6ae4d1580ae464212dc0570076030c0a8809580c202648b686b680133a4415e806d234e002457a81ed0396073c0e981b301661a2c148805d0c92190413b8095066216bc12140959a2a01b434480950192033412d8e05230a380a68ac2a700d2345438686a10d9638666e28e6700ae11ac04c4d15854e01b434482d10c2e3714731805704b646147304af58396073c0e981b31c72376c6e08e471bea0a84033805708d6032404c86cb0d421c3471d82a106620e8c1d6861505a9096e15380690d1211a42e88af504ce1c1c35286cd013203246ea851b1c0d0026016918d0062006c34582bd00da469c1488e910d1208e411d83a322ce0eac1d6808f011602cc0d981d3039e109c0ca84250c46002412d8dc31b7a36e46e68dd104ee174428d8af484b7015c70c85d104b62c4458685f31609096e2e884690d12096c13b8dd71c3a146c30a8d1484b737dc6ee8d5d1cb20544061825a801300246e051a9813e459270cc2a700d2395470c8e031d2a09dc064846b22e500266fa8e391bb6391c72180c90542019c06e846b0a3600228d3c1f904e546961da91a386620e8a8d0c29d00b202648b986cf075a1a9c1d186ff064208b28cfc2bd233b0eac1d38331077d466e1d59187074d463e3458293052e1cce03882b90dd707cc13946a988e6157a004c17f0dce1bac35286a90d9a1ccc04c80090829096e06e805700d21a248c7809904b60974635817d18861b942a586a10dde078a8c7c0dd00ae463a8ccc3a7016e0eb422f81e1013245b437751978d12063e037818ea32b0eac15983bea2d31934320805b00ba0d0c8b451938d421adc030519181ba02648c7c6cb0d9a1b3c35086a50d4e1bbc37386dd03c605fc2a48134a31b072c8b0518b8dbe1e0438051898266018436c87a30d6d1b563d286d4a30f0d3c1df517b80e245ea8c2c4410841460e05a855ea3031b840f7822d0d5a1c0a8bfc7ad0ef31e9c3bc517d8e06026435686d2a2eb1a248ba517b857209ba8bcc1ef045945de2af8e9aa2eb039c0c95173859e45c604c916f8e1a45b63d186caa2d7011c0455169815602b41d55167813e02841d55165877e0e9a8b1c21d223d458634483a580de064a1d1c3a501620e8a8afc2c10c1e02cc1d347218d160e7417986b38c4618a4238860e83fb1acc39041fb83f607f432a515d8cae0da4341515b86fa27ca3d4c4b90e9619f4358c6b10f3d1ad635a87a8a2b3198434f51538cba454a35ac6b50f2a19f28abc6750cae0d4c34151558cda13528a9c3030631454605a855ca29f2b3c1bb8abca29b195c34146818cae1a028a5c6610cf945260fa8032a28f1d1c25c51458cd61a7a38cc7ab0e31450e2b591418e8a1e9c3b2513f822606aa89ec5370d2944ee0988326a273195c1b486848f1f1e3c31a47478f361d1a89bc0ed0ca91abe357871d064d44d631a87590f361e3a899c4d522631d0c3a7c7ab0e9d44be1de82e385ee0b8c05b40838a8a020c0d6512d8ce213a4895c13109ad44a615b826ca24f190c31d85050d011e1e3d487ab0f0d12863cc879b0ecd125e24b80a30941449626f9123894a12da890c019005e0fb288fc65d06b60c5a88ecf1108023c3a88dc2d122331bec3d1870ca22f1e0436f41f7815202bc01941f583ea07dc32a51158c4218a415a911388ee02da888c53d08b1443e2308486a21b14f422e510b8bca1a52343c6570d0d4426237849ea20f15d434a4d739ad6146c6b951058cba08742d2455980e60f1488245558ab202cc2aa5105887611b420e51038cca140433e51018a8a1a5287fc53d0d2943f634e90fb8f2a43e63d587a8a1ef198c277867ca1eb191431e83590a161a12879c6650cf943c625684af006517c62f785f1013143be0fc82b7048543b62a484a90a39320e27584fd190543ae64484e5193132ee24084851975) (q (ReplayFast.packedGroup 6 0x35846d4870923d605343c986bb00c1480e6c48c6b0c9a19041dc8341183647fe5e188998726396a387cddf1bba0dec8fe8de1113231ac13a868923fe028405880b50e1e375c13b82811bb635dc13882bb003637bc04786991bda156c9018c6705960ef460d52038d1647ce24786248e1f0dec8fe8de11bba47fc44c8275048e354c06291f31bb202d46f08ddd053e225c44a8c6b1bb60b0c0f7826b0e121c1c3c987a50dfe1c3c8bc91bd0726169c900c2d50c2218128ffc29f06f6225c44c889518d609d41378ddb04ee375c6a98247018a37640f7826b0e121c1c3c987a50dfe1c3c8bc91bd0726169c2d582d51bde184430351fda3d21c846ef86fb23a625fc6ea8e4b9b7205446a94721a3d2072c39091c11c9547ee334854d0d3d47e672d91f7848e092470982771c9947d68d68e6ea3db01bc8f651f383e609c28f8d1e923df072c1d551ed84e209bc01680b122c136260e48d88834701bc34481a2a3d701bc34480370072362c6d481a381c2068c0c851e98582479e15980cca3cb17cc7484721839636243268641058a033416091c107560e9c3908342a3c705440a68d9ca3c3113404751df9bb617446f34d739ae6354a8dbc483081e3a4a8b2c6290c150b5e16b82c5236e0b5c8d082c5019a0b0432686410686073c8b251dd8c9219048e351db88e202da8ecc29b053a38828ebc4770ab5468616280cd077e3542390c2410e42181a6a8c3a30482457a16bd17b058a1a2c06682c123a6470405981b30396074c307860b1b3e1844314847923aa090458583a3075a0b5c38887930d76475c6e08d511b76374414d8055234245c28ebcb0b1c02015c720829b22e23a348d0c4671ad2468474151d58c9219042da51d3839e0ccc1d5518d81c246328b5c09f014a45aa8e5c6490c82470405991c78b6a183a8dcc05b039e46e28e2c2c50199470e70181b71b9946e6199813e837b06f46dc81b51b7546d60d98df5036a06dc6ed8d891b8146868d68dcb006e0544030519d80e20ae4137827304ea07a48d04d5b8d1210848d68427006e01ea6a6c14d02652bd637986a78f261aea350c059233905e62e88e2e819b002471680cd001246e48da86a7019a3a4472980090d16192432086fb238a188c2d881791b9a35ac30a85ab13b6054470141798b5605e457a82150c2a31841bc8ba482f316ac8e18d4d054218546a0890b02f217ec6ad8dc10d4237d28e2c00904a1470e0398689057209cc0188425016647061d38d6d869e0eaa6a6c0c5017e35b48c28d4ca37702cc1d551b59ca6002474891b51c5946b634480730842363c2208e86961703240628d548d4f3a4435385d11616394c00491b49cc732948d685f3195d1bee1b3835507451a9e8dd8b0b1d2211a40358e53054247048bd86fb1bea356c350c059036e026436786a70dfe1b2c35086b702a201840028e628df745ec37d51c1a3762c2c02c8e9108d201ac72982a104ea47046ad8615018a45c40db8df4a383463c036827523762c2c748846900d6394c004868b0d12192432082b904e600b40f4918d037a46840648dd50c4616c430a85ab1a22472c69c840f011233020dec1b7037a37528ddcb0b1d2211a403580cd1ca600248dd8dc100e20ae4137827304ea00b40f48dbb231a03246dc81b5234146ee2e891b58d16192432086230b6218542d58d38961700245858e24a33b00e40304b0b801237cc74880091ca603345858e210ba236fc02b846900d60a8434580c9036e026436586a10e1a188c30a82d5075a0e8c1aa8d5902a2277a585cdbf00ae11a403582a100e20ae4137827304ea00b48c68dd9037a37cc06491b4819b033458546c38f4a1b0a8b8d17105a12c2e0048e2c819b03342d58e9095f30c848bc437386e6310a579c0d1104b012404546fb819237d2133c06900b207bc8de82670dfa1a963d2870684c7467437f41d780b246f2066ce53238e09e40664179a37634e2066c1d7238e01a400491c30c8219242dc81cf1b123a4472982a10d1605e46ec81ef237a1bec37e86a10d4a1c3438382670ba2379c8c286251bd2033430b91c482f31a2c8e3826303ae01a400491c30c8219242dc8e911ca620943128af302f2185403682a10d12472c69c8d1118c2350404485fb1ada108405a91c082f301a43448e93239238bc066861703de4684688817918c120968e381d70012470c32086490b723a4472982a1230a2bcc30a882495e717441b98c5e904b38bc6b591bd018a446a131c1d7238e01a400486410c9216e40e78d891ca63a44345868915e62afc5828b0b15ea098c2e885fb0c4a46147178de702f246840648e0283af471c03480092386190432485b9039e36247488e5305421a343458689231e06b48ea91d704f602fc5798abf160a474c57a89f504c602d43128177104a37646ea8af903ae46828ebc0691afe35dc6bc91bd019206d48be48258d1220945798abf160a2bd44fa85d1091e05dc2108de6a3ab1a2422f846508d647246c78e871d1a01cc210827b0ab6123c57acb05161617b457a51d385421a245798abf160a2c2c2f691c0a38f00248e38e40a3a31b2c3d186c0a38f01c415c826f238e463a8e7c0bf05020b428e6cc650bda317a8e5c6891a2231840bb8a76a30b11b48c251c988d23a0a8e3c06d039e0ae413783ab050e0ccc12651c1839e36241d383ab075a) (ReplayFast.packedGroup 6 0x2c09b86c981862c2c6fb41379c2207346c481b30166029402a8689026e0aa4131896102a2367470381a301c235e40c88065032a2f3c38187610d912f3e05880a522f208b48df8df484c7015443c87610e0608b400680052311002e70881cd036602c40528055026e0aa4131800b1c0e054443c87610e0645e411691bf1c8d21e602a86bf0dc246ca131c137055238440d980b100aa030c05d8d79034632946ce8df5029a03648bc918b0265002e09b82a91c2206cc05980b100aa098c3c086d10e0208b4119800b0b4e026430785f188d63a42131c137055238446c481cb0c9a1904114834702e6081c0d980b3016201545e791a11c9621e48c982e90c16302470485eb0be2098c1195193979247b4558825f1be9392e05980b10d323824305861d17e310147024bcf8dea1b7c09b8e111b12072c326864104520d1c05980b10d122fc48d38699179e392c179860b1c1104de7088d89039619343208229068e07340d980a500aa1a248f58dfb1cea030c0a880610d6e1aec35e87a30f261e0436c86f3234204cc09b8bf101ae15348c951a78d122fc41c78bbaa3431bd436f81b3014a01543448151026604dc06b8549232706440ca81e2a31f1e04392515f9bea0a0c6f84e4b8366029402a868902a204cc0f080d71c9538467088e5aa237464c3654e5b9b12372a708c3231c21392e0ca81909c23072c7364dc7856647ba375ce111c7201c43754db9856a183a6cccd991bdd0a0e0f982829b5302d424f4d9986ea39226a8c1f30525351e06f91b8994b01b4142826e993f474404c4c67856a188262fc071056d0a0e038828304e125860a6896098af2bd40f04c0586ea05f25ebc6a70d892f0e06e813296e30dd41324b118952152428f4b0d83962c1615983a695fb0ddc59d4aaba2c203840d84a559b1219343208169231a0d02364c6d30d92026423184671ab6380a4efc44d1d2d26ae02a80c3036e078409991af0de525fe8b080e11b12478c6cc896182ae36ea412c06d019e0a2441242b783f20adc139470b8e1625845b880f7141d1c2e38580f501f62952385c9ab01fa24c2355c70b00261d8435549478c3a182a358c6b10e9522661da83a28eaf1e9c3ab47998f361e623a2c6d301311a0e6c48dde85931d543b587b2858f1e9c3a24207840e0b1c34182c91bc9225630a8e7685930b2473648298d1602dc30580d10c511c3e1238e5a8d6709cc71e42c99b120b2444c870f0c9a19043458347068208f48d38247069e0a4441442c98e1e1934320868b075a20a43598347068208f48d382c88d670eb444a86b318d522661de872090532b04588838f15a51c8644a8c1a8e1f1a2c038806d052620a2341c2c7040e47a406687211bba1a0c6ec8059053a1c3c1d183a722be0c8405985a70c16375411986110192446a387c2c7040e1c846ee8683019a0efc8f491ca8d070b5c8c7806d23d21a2c8d391a10593091c14842c7840e193432082c723d20b243418d8923e2072c8e083a706860b941798241161a181c8f28b048d07081c163868307461c261da8dde8d07081c16482c723d218e4320870905ca0ed4179917b161a376c38782410d062c142e08b0e8e1f376415182670b4e1c3a384c207058e37548f486390c9a1924320868b074e073c6dc870906861bec12583571aa6167c0a889d1128e278417485c713bd1c268f483a703a637b40e78db9036602946ea82451aa2469c6eb8d531d22376c6cf846b054e096a164c2c723d218e432686490c821a2c58882e905ca351c1d183a7039e25fc5558342858f0b1c31c864d0c92190434582c91bc2226417482e5112a1c241c78d4712fe0cfc555c2450482167c69e85bb1a6125fe31c86490d16092c1ab859f1a92171c6984709858e0b246f0889905ca225416c82e90c9a19044bf82410e120cfa4bfc6071cc637ba44cc2c91bc20b1c31c864d0c9219043458b11071e0e5c5698aab05e60d3c586833f048a09042cf8b050b762bf244ac895071a0e5c6574895980a0e3c5eb42c985920b1c1bb87098c9218e4125868b0b3e1c24124864115a6327c1748cab0b7616d4652470985ca0da41798b0d15fa171c58742c99b120b1c326864106820b241728b110e122aaa164c64d0c820d0416382c917ae32bc384c3971cb50b26326864106820b1c72d838f071a3012163c64d0c8231ac56082e905ca0b646338c1b058e0b246c48709068247fa384cc670c721924320868b0492092c2cf8c570b7616d462f42c998d618e4324868b1bc20e4c5e18ddf04960d5c2cf8c690b8e315a163c3a703960b22103c64d0c820dec63582c7040e47a43848d8923e2072c8e083a706860bcc1208c6718be1c3e30391e48e13081c1bd82c99bbe37548f486fb23a6392c4bf4207858e0dec63586390c9a192434582c91bc2377c1258dd70b3e315c1038b3b223e0d2c60d86b387262f0a164cc6b0c9a19046c482c906822f0c1dd889918350b2631c86490d16092c2cf8c570702306c1b482f318d2171c63342c786f631ac31c864d0c92190434591fd0e1e362490182c71c9a0ef460d839317860d1c1a58247167638442cf820718ad0b1e90182c718360d6c1c28b3a858f480c6c48c6b0c9a190434582cb18ce0b1c1c98bc3068e090411e86b2858f0b24163827523da362444b88951b8e38f48fb827b1c4e362c0f781a304d6))) (q (q (ReplayFast.packedGroup 6 0x377a381c0c5018e37dc30e8e04800302cc05891dd00011bae8b782d48db30dd461f43af85d209ba000c001039e0ebc359c6b305560ab471346b39c6a0aa473b43af9d221c4c74688790002073c3448703077a0ebc44c87150d6637cc7138e2f1c461a6445b46b38db2073c1de80b1014a1a240f481eb0d6609cc37586991bea390c45bc3b10a36324236cc46b0366015403380990d9e1e4c37f81cf077a08b41908e6d0d3222dc36c8e030a3600f245bc6990db20ec445b803c8db3019c235868919221b6445bc51b1ca9226600081cf077a11ac00581b3016202946ec8de11baa37746ed8699076209cc45b81e90db10ebe00081cf0e060ef4235800b036601a41d78dd91bc237546ee81ef07621b62381c00b1bca11ac43c8001036602c405580a500aa019c04c86cb0d9e1e8c3c986b70dfe0ebc3818df31bea457c1398395005a2f3c0a4832102851c0e2358879036601540338099075e1c5436887810ebe1b2c3d186b70d8200040e780b1014a277c34c88990a36390c1378ca504ea1c0c6c849df80ce02c40528e3d04de329413a87031b15226643c81b30aa2390400580b10d1a1a246528283035a29840ed8199072a35f238ac0b3016202943448425006209cc72043af88d621e40d9805500ce026436887810e4a1b2c3d186c10002073c05980a5075e1c5423c91851c02363c0cc8d5a8e2b2fc438980010d1a15fc05280b3039e11ac0d9805500ce026436887810e4a0ebc36587a30d8239b434c83750736314c0ee85671ab50ebe0d986890f1a0ebc38a8e6e875f1a641ba83af07351e36344878d1bf521e600081cf0e26002c05886890186031405d80c71baa37ec7038e091bee35e47028ca5230a37d43c6ce0306ea174428d8c428e4745f411740018002372a38ac51b06e717441b94713800207446e546fb8ba238f236cc2ab00aa031404c86cb0d9e1e8c3c9870d0dfe0b5411786110bd6169c73145f5853a02cc058860f0c16169c308822f22320b52118c7a70f1a18d2000c0011c01066e0f7837504ea099201ec689234e0e341c98c48800338a40cd8e2d02a2030c02a8723007a1bcc37a87930f021aec37f86d10e26018472980050002030c0d980b30162015414e82d5013208bc30885f50c163a4201ec72303a6054406181b300aa07940f0819504621b6436f87a30f021adc38686d10e02018401a8001000a00dc01e87151cb2159c37d4715836602cc04f80b1014a0a7416782d5013208bc13a86110bea022c3058d968df7027c0528d871c9e474472b42318366030c0a881e1032a079444c823106420e8c39183bf03a6002c04f80a500aa366c03380dd033221e409a87110e2a1bec3c987611cb2365470e86bb0da60a74024808d00c2026401e847b13be39fa6cdcdd71bda159437d8deb026a035c06c8d9b009a0c540b38122913308c419083a30e460efc0a880c3001606cc05880a500aa0e5435b86bb0f461e4c36c86f30e2207940f088791bba0a74167827504ee09bc6ed4879832a074c0d980dd032e066409a86fb1cb236546da829d059e09d48b546fb8d1215242a686fb13891c8e11883211132397a1cac05510f1066e73681b303360e540a880c30552098a1cac19b025e002c0ea8e2902a2030c0d980b100aa376471380dd178647944d586dd1afe06540cb87931b421c8c8b591bf1c420a941ba8398833704bc00581d523963764713819b072946fe13a8055194a0a1c7118e0b053e00ec16780610d4e1c421cad1e51afe002c6ec8e2902a2030c0d980b1014a07848df86f5072a0dd43c08e210e2609bc6528275059e388a8f2c00b1bb2019c7148151018606cc05880a5033207848df86f506ea1e0471086c704de09d401b8078a37f03740338e3302f938a61d691bf06420e8c8e58e288d6702c405281e903de1aca8e8c44d0119472e1918e6c9c671a2437387a50de2078c2b085549c530eb48df832107460544061800b036601543468dd91c4e019c06e838d072638944c28e29032a06ac0be811302ce1ba43738c331c661e4c3d286dd0de204d426e81e29c53002c6ec809f014a1a3451c8197033207746d08d7f18a6011c0b3808d1c66160c22683fd1c5146fe1188e2c90f300ec0304703806e4792118c1510186002c0d991eb237e37741188dd70506472c6ed423182a2030c00581b3016602c402a81eb04c621e415587611bde1c0c11851bf836647ac8df8151018601545e186d90f461adc8e88d87006e01828f5c15101860a7413151d180aa05440d98bc30dbe1e0438086d90f461adc06180b30162474413180610556001401d91e3046308c42d3860ea3cb066403c51e39c920a0c70f51d182a206cc06191cb8546098a8dfc05502a206cc8df8bc30db21e8c35b86df0f021c040a880c3036602cc058805504c6018414e82a30556001401d86eb046232942d3860f1c9146fe0a880c3001606cc0588263053a0a8c6ee8ca51bb546ce62f8e40a343015404a4e4d854a0a6c726511b80aa446a4b0c2a51cd9002e0e68e8d12c2002c71641a3806e00e46bf81a31b41258605980a50d12258423384631d063a1c8c9c4210876462e1ff8e7aa3130ab47244e4b98be18447208e531c0239b415280c51c230ec416a496192c2072c7368c5f1c8201a472d81b3054a096c70049619c2e091c72f41379c3e091c734400b9cb6) (ReplayFast.packedGroup 6 0x1f203fc42704ea015404c86cb0f461b0432086490b721a2c03f8d8f194a0224312878d950629fc2f58a7a8e1f030c70146ab98d619243208c6f0bd616bc63242798d56182a09bce8d04f204dc05a80a70a361a248c98e828e07031405d8d8684f304dc15f82b5053202d4053851b0382019c344870304f210941e28e8707f239ea13cc0551d26395471780c708c607bc04c87230d96169c3d186050e1a184413c82d08e0704dc15d8e40826f146c000813708e2182c74185ef8d121c3a09bc0010d1a1a24345878d026e01cc2f741378f1a182c09b87030a3600043468e6f1d260e9c44a88290afe380c2b3888e912b1a2c314482985c60ed48b4478d8a3611d474147038a3604dc00086890f1a11c4305861d04d63904381870f80e6109401286aa8e070004238860b0c3a09ac381870f016e01748ee470f9caa1a2c387426b80e209cc011826a8f1b000434686890d160bdc03984750bdf108421280250bdd1c3e0368d91052609ec40847039caa390c1c5868b01a2380c1de8d91052609ec38746ab8d1201cc355842084d71a2c038826f04e602dc0f9826a8bdf02dc1e2878d08b90bde28d8e82826f04dc746417b8c220b5209bc13710521c0c23880010d12182c0bd807308421094249817d804a02da0bdc1370a360bdc0bd8177000205f42f78e6e8e0704dc3818829858239b2381c68b0e0601cc344847508421a3421283c508ba009400080b70f1b033c4144703826e146c17b817b02ee00040be8e6f058217be1d583a706420eb438a8e0285ef3a3402d81371cda0b0400083a723a6146c2f7807308ea02dc30582f7235117be73782c10bdd1aae24980b68bdf474c73041378a360dd472081371d0509ae0688296826f01c415d827300621a2423a84248017169c3914001816202cc0058137018a02ec06380011bba35dc6f49185128e17ba134c60b1ca6187474340979c8e360c722851b230a390a000c137018a030c0008df704d204dc06180bb1af2031c70291851c06000462f8df50e0638242e886891bf6025c1ba83c3188637f4206844d184d025e09b80c3017635e40638e05230a380c0008c5f1bea1c0c70485d1018a37dc04b800b1b3e37ec3c683751c0e07446dd80dd04d609146f8426b80aa00ec0f686ab04d51c0e09b80c3016602c4381860a826f002c09b8de48e43374c73b80dd06ea060a0eacc5f1c7505f66e8851b1b9904de0be813703a2074c005800118be367c0d98e011b9607540a88e328e2325848d941d59b96390473680dd180904de09b87111c0202cc0cc8e9108ca11a48d68e82826f05f40e881d3032a04dc005800118be367c0d98e011b9639047368199054a363c412825b1c2d05f60be81370002002c0ea8639a34a397a0bec001026e225462f8e410016367c0d98055039e39b41ba82a501321c8436687a50dce1c1c388817d001a099413a8e8d0016000462f8d9f0366015404c86d30ec21e0c36887810e4a04dc04f80b10c7219243458e910d320e6c1d682f9048a18442cf85ff0b7e317244ac0b3016222542f88e8c912b182c30e8e8d08c63a1a390c00118be39040e78e6d054a002c6cf81b300aa026436887810e4a1c447468e6d054a0dd4748869907363804346819703ba076462989850afa05940b18da68e2304dc05980b10bf7182c30e84051d0d17de02a8151026917be0008c5f0016104e10391df1bdd0b5e152918884d346946fc4137826e394a008c5d104d609a4006838902f9003e1528375001e00440c1841304d504de7008001016602c416b860b001217ec09b83b1112904de16b8001016602c43058009077a17ec09b8c5f10f23a44005800118be367c0d9805522e617bc2fb8cae826f02cc058860b112a0b2c05980b10c16000462f800b026e306c3908d990482398a09bc2cb016602c4305800118be1c4461085ed1c9209dc09b4711816602c4305800b0002317c30a8d988bf7000405980b105ae182c00483bd18be002c34485fb0e2232cc6478c1d1956097c7248ddb1c7a1a640bd8177072e391c0e88dc10e2b05444d5471198be0ec48fc8e3c8bf7000462f80b301620b5c305800910f20ef400581b300aa1a3434585fb07621c446f08075033206b414989f88bf7367c1698cb3183a32ac2fd8d991ced1c4605983b11cee1c44232846923e91c46005800118be367c0d9805522e10b5e34582d70c451bae0a88bc28d77472474842d78dd60b5c38a82770e221aec0e98e8c8e271b2c04c4711800222640e88e1d048e399a35dc2d70e2a09ec13a868b0c521c4c00086bb0f261c44725489982a236f41238dc48e27027c052805507fe018473d803523c2363a16bc00118be3904375800b1d1a074c6f2829b0d1600043148c5f05ae0a4c8c286110016367c0d980550d120ef473683b106ea0b4c6098c1b08223a0a16bc001016602c430782d7077a39b41d88ab315b20e5c1208aa28e1f0ec41ba8ab28dd71a2434586eb08ce18a4741855923151bae308800b0002317c6cf81b300aa1bac43c80990e261b2c3d1870d1c221c3a43cce4d053e38f2389c09922e21b2c3d1870d1c2238f413b8e128dd700040058c5f1b3e06cc02a871323460eb438a829b0dd6026238ad1b300011c4e00081cf18be0efc1d183210e260a6c71d47138016000462f8d9f0366015404c86cf0f261b746e581511786)) (q (ReplayFast.packedGroup 6 0x157c74642b780ce015400387110132154415b8e6c8aa30dc42fd8006856f1b443c0875f0a8e001c62f80110d120adc34c8c490aa20dd42b38df486e3001c31c83708def372c3758e008db3019c02a8e3b054e026436787930dba37145e181511bf1075600391a503a91aee3448c49187e153461a437186e239b21b9c3731cdd0dc60038c5f06e211e400886890d163a447208375188631242f6862118890dc60038c5f0022019c02a847706e239b47208375054a026436687a50dce1c1c0c08183001a1bda1b8c1bf038239d2003c007056600041b8446580020acc1d383b51bf110ae34480710df6239220bc2b5128d001e0038e6c875f1a2422f80010ab61aec74385590aee39ec1fe8e8a800f0ebc00388b708190ebe21583af000e066e2388e86800f001c736400f8f4a1cc2003c00708be119409b8e90800f003c0008689000e157a0bac0730841001e00784770d6638b403381bf00aa026436687a50e621c1c36587a30d8211cc05a80a900221c0c741819b082e10542e8800702e9003e0078e6c88c7118c746400f801e10ae0088001026e1a2432486411d1a3a442dc86991a26312468b88e90bd60dd468d8e41055e01c413782ef016d003e736801100aa003c1d7c0b50152004434486490c823a3474885b90d32312468b8d1306ea17ac72083af1a35003e0df845f016a02a403384751d0638b415480990d961b343d187a50d821b9c383873103361054003800f02eb39040ba826f1b1e09d403e419b8552028c0548067084e10a42158e7b1b1e05d40258e410336023a15bc4790d1a15fc00886891d36382415b85670db129fe7488a75858200048cd4a61813246ac09a407f8d160b048b2401180fe1a2400080110abd277e0b981b5037a37ec19d83aa91330acc44c49618d1217be03984248023004403f84771cda033400080b50bde004600880c31c0122de2378e869147017415880b68f1b37d40ba8d788e4b364c0ba8e4485ef0afc8b240118d1201fc00086a900210aae0398689084a0f1401284210d160ac404b80b7019e4432008c07f00021a24008845f0abd04de32486410555004609b82a5037e019c02a80990d9a1e94373870705ee004474145fb856217ea005c05500151c0e23b8e908def0e24132401186ea0a940df806700210aae15a91c6826f01fc09b868900021aa209bc07f05561aec09b440d80022c5209bc2f7055a06fc720813700fe06fc03382ad00aa0264000868923061032369c0710d9e1e4c37f86cb0f461c3435b82ad0002015472986d304ea09c401681e903e608b470b832106460e546e58149027d1b4e15682cf0d570ec4700440d80e209bc139827503d207cc36587a30e1a1bdc1568e531c2e00ec104837f059d04de038806700aa0264157828302ea09bc139827503d23a0c36687a50d461b2c3d186c100ce015470b8d8f007604da1cdc46f0abd0bde03f82ab1d210ade36787930dfe1b2c3d186b71c9201c415b8e3507161acc000805523c60abc0f5839504e608b40a48023005a0c84191813f1ba50b0e14f82a91c4509ae34582bb0c1609ac31442ab8d1200040bec4770abd05d61578ca480ff01fc7464137912a01e42068175002501fe03f813705ee05f415582c3001239b2161c13700fe0bdc0be82ab05621e32155c1c100ce0dd415582b10e060aac15882a504b217c402a868b01323a4436886d30d321e043b087250f061aac1cd88a3230a0a4c56382c3116e17fa161c68b18d617ac3118c6e85570aac063800100e6017405c80b708da3a1a155c2a504b217c400080550d16026436887810e4a0b0c748869907361aac451918505560a4c6378ac7116f0b2c72948a38d16189472b861518dd1aae34584790c4a31bc30b8e52858717c402a80990da61d843c180010d16025c748869918d60b0c2f5862118dd0b0e2ff86110d5505f609b807f02fa0b0c8f38e6c858709641c583750586190432485b91d221a646328c6b0bd60b846374899812e38120bec13702fa22640668e6c913305f43c6c0010bdf39b41b8c3a7076a397a04bc0730d12025a0bec13705ee01fc1ba8e910d3231ac32086490b7231942f58c6f0d160004155817d0c490aae23685ee82fb1a6463586410d1219242dc8c650bd631bc451807300021a34345817d0842109405b85ef05430f14067845c82fb1a6463586410c9216e463285eb18de1a2c2368620812f11b4069817d084901fe8d9807f1c82025c15c8e6c812f390409b8e9105ee000404b83710d660a8415583a71c460ed471243718d1201cc13980310846109c212846d04de09d432086490b7217c40e0806700aa026436587a30d821cfc44a8d8f088a3294044878d0a960dc42438e8686e317b42f991cd02ee29d203fd1b305ee01cc344807f016a10940188e41055e0dc41384703818a031c38191851cad0dc609b86410d120bdc32485b900e610941e284211d221a643c6837118d631942f58c6f091e314c2a48c3c8f1b1a34345845d0c4a02243c6817718d631942f58c6e80ff0bdc04b91b300fd025e03980010172031405d80c7012e09cc01180b708da395c6528d9280ff04dc1c586b30c821a2417b86490b7201cc2f881c100ce015434580990d961e8c3608e910d323904137827304ea00c4212842308da109c03f817718d631942f58c6f0c4a32946c78895806e) (ReplayFast.packedGroup 6 0x1cc21084250542228a11ac00d00060004344823500e610946f2802f032508d600886b3001a0004344864d0c8209a46c48137068e157c11a42ab80aa374c7248e3503860c8c8c0826a846b0abc344806f0002064c07080d71b12000c1038055000e0aac16a8e411d1a38bc6e68db103de1a64191814d179204cc12f86df15621e0416e8701181217ac11a42d58d1201bc000819301c2035c6c48003040e015403584690ba238846d18dc1029a0c8c09986df0f021b4404c80c31be90aae00180070d1201bc000819301c2035c6c480551c923a6c13580690be21b7c3c086d10132030c70441378d1a1a2409b422d8006104a0bdcdc10e2a37d204bc003040e00046f48def012e477a006c003001a02d4054820700021a242068de5032600b41398e410ba23a0c04b8e86801b02d405780a90022000434486490c8200341348d89032600b42d7817a801b000c006800700221acc155400d816a02a400182070e0611cc116800c8557031c22f80b50152000402a868904d236240c9802d01ae03841398e411c5a372c6d78069064605348c8426b80aa374c6db819b1c6909a60018de484cb070c6e98dcd03d317446e0419b864635320bdc64d0c82090c124834080230044736413780de465c0c9802101c205ec05b40118172060c008800300021a3434481371bca01bc8cb8193114603840bd41378172060c00881368307030c0638e048023000c23b800708be02a400882a500d2015404c86cb0f461adc001800100aa1a246f28d890326372c0708daf030300e40bcc14d00c1004615a801118be05e20bdc0cf036105e60018ddb00de003205cc471082d004609b82b50152003600180010d12379472091750325001e0e181c71ba236246f640038006030c0628df7000e000c0618464800f000c06280c31bee05e400080110006031405d80c7000e003434480b91b163a448c2837281731a240008003017200440bc8375111a222406382590c7202dc16c82df15720e046094179800603140618df7000602ec061878c801b1a2432486411cae39c474c872506ea17ec6218c491d2e17442fc8e93188211cc15585b8800f001c23884170d92000a003c003018e02ec06280b9002200043448e571ce2364c39282b506ea01b4444819b016d000e0038003019a118c001ce6d0856000c00380110d120dd41de86ab1825000e001840505ee0dc2005c45f04d5000e0038003019a001c53a800388561014003801100ce01542a8800318be21e404c86cd0f4a1b9c383800b02f239b431c88790aa2019c3448375188622340c1818102f6003406d819504ca09d413d8277235a07a4116c5d11d0507a66db8d971c3e01340f4417b8d123124621868b0c4a09a474c41798016101421580070006317c00880010d121a2c7248e3d0c72157c74686990c46185468d400b8aa2019c02a842b000e000c62f887901321b343d287070dce46cc73682bf00ba1014003801100ce00043448375111a060c0c0800d01b60654132827504f609dc0058471016e03446c7400b9b66364c70d82b7009a028c04540038aa210ac033805500161acc04c86cb0d9a1b3c3d187a50f261adc38686e70e0e1bfc0bd8e6d0022101412c86390d661544033868906ea310c0c1800d04ca09ec8d6800302f238d2001c55100ce00441ba81830006035c34488891892000402a9179237a0184190822d029204fc390417b9cda38b42a8806700aa002c3598099000e39040bd80ad0da63a42116c6890bf217cc16a8c4282f701c40bd842a83d30344045417b84e607a4137400b8aa2001c17b8e4d02f639b4033805501321b343d287070dce10140cd842b00221a241ba8c49111a060c0c0800d032a099413a827b04ee08b402a80990d9e1e4c37f86cb0f461c348bc800b072648020bdc4050aa2019c02a800705ee393404c86cf0f261bfc36587a30e1a066c21580111c6239c40f7917900160c84302803d02f50bde202819b000e0bdc7204551837e06d46fd422d9afe2bcc70541e983d209d41164463800e29d2215c0071ca50b561c782d4845b019c02a80990d9e1e4c37f801122e608b4190803c875f1a2430b86991a350bde000826a856f1a2c17b42698bda31120ead1d90546388a003c001058a001c15881d508be0adc13483718be20ebc74642ab8d123a5c74982ab0ab50ade22f868908c2118c2ad82ab1d05075600382b100020adc0ea80070562317c02e82c50022019c0b9800100aa1a343448371074e0eac1d68321067615441348e910d760a9c04c86cf0f261b7421580d3012e02dc03688e5035a17443fe8e030332364235dc0011c8a37d46e080d302a2037405b89ab00da06646c1455180ce0154720840d054e026436787930dba1bda215c0551c0a1bac6e7437183aa001c1588c5f00ba0b1400880010c7209a4215855106e21aea215ce711d22034c04b842b016d0dc634483708d771a247248e3d1c8a1a6406988eb016d18e645b8e41081a39b474685fb8d120dd434c8c48881b066c748437186ea31244468699016e034c74c41d5800e0ac400081d5056f06fc4ef41d5856e001c1b881d5234a103473341d5856e0754003800105620eac19d8321074e46941b8847918be004434686890a8e1b642bf8e910d76182c41482ed11ca097c40d42b786e20adc2a8442b885639ba2a8c0010d12)))) (q (q (q (ReplayFast.packedGroup 6 0x10963c086f480271e9400944238f4a1be2210c7910c690e663c5863480271a8c00941bf86ea06fc1528398834701540da80c502ae00e40cb81a2883f0ae4139441d8a8644fa20bd1e92381104e0389128881b01cc20e409380da024a047c06d011d0ebe32c859e8637197418d431d8cba0c721b9c073083d0dc6039842284870174121427380e209ca136c07104d909be038826e84e301c4138433b8cb6132a198c6890a550c7e344852c86331a2429743178d1214a209fc05b027d051e02d8146811b01b4046408b80da022a048c06d0121050602d814085ef19642ce42d78cb2169216ac6590b410b0e32c85a2856f196c26742ab8cb61322153c65b09990a8632e831884f3197418f426b8cba0c5a134c6570d090636037818c831701bc0c5419180de0642132c6890a6105860b08d4684c719cc340426180ba43ba12ec0011ae108d60008d64845f00046ac422d8002355a103c0011aa907a616091da83ab178434a41bd82c2066a0d1cc5700c1066e06f814380b6050a0c9c0c50d41051602d81448307060c0cc81971e45060e7a3819d1f21060634b867c82f71b043d186e482f300046af413780ae01646df40c7800235aa05cc059045d02661bd8a28812f00046ae40958da2026203fc0011aa500f6069846f016d004664f807c801b285c1c98a2880130b7c05b400785c202da002c0011ad1000e6b08001800200140048007057a0e9c1d583ad06420cec0018011037a0034239813680230044001c007000a000c000919e800709a4002800700020af41d5833b06420e9c1d68c5f026e000c381800c800f09a40038005007a0332001c0090006081c8da85d1238500f600280010d120b041d383ab075a0c840be800d8d1201bc000819301ae465c0ca8d890012003438a81c51c0d00366dd81bb1ba100260028001001a00f403f8097001101fe002800d012a00f400082bd07560cec19083a7075a317c039868900fe465c0c98179026e065406b847502f60a9c748407f8002001403f803c812b001400080c3018e2264364403d801a001c008c005007a0332006c0050006081c0008689001a317c15e83a707560eb4190833b012a060c387801100de465c0c986c9032a035c05c817b0ba23a4204ac005001a000415e83ab06760cc41d38c5f012a0efc344826900de00040c980d7232e0654002918d07560c841d383ad0006081c346813712fe29540bd81b1054e098412e8e9112ee24ec05c847701120bb42bf8975130246dc4bc4095800a003400082bd07560cc41d38095077e05e6344806f0002064c06b9197032a00148c682bd07560cec19083a7075a317c02e8055026e25fc0bd80a308be01a48cc80991b3a00e488d4095800a0034000807f857a0eac19880031bbd0036002864d0c8200340088d890d922c346e383b50685004606180031ba9003600280010d121934320800d05320e9c1d583ad064200440378d89232e064c1a18195005a035c1da827303aa05ea008c00500020a641d380031bb20a743848ddc801b001c00280cd0022117c344800d00de00040c98021232e00148c68007058202dc150807e8023001400691e90d1201bc000819301ae00b48cb81951b12001402a83a7075609cc1d6832112fe05ec03480990d961b3c3d187930dde1b740f081331b7500360038005000637746f38dd9001a11a453f400d8006379c03580050002015404c919d0d9e08b46ed879305821bfc57c83aa800f001400180010c9a190415983a707560ed43418342800b39b4006800300021a24002809518be004404b80070d1201cc001800100aa1a2c7488e531bca3904062819300d200bc212842308be11b4239842701323a1c3128e8d0d96185c1d786990f46341c39f8549090d025e02e8475057e09e415b40958d1200140018001046a001e3548006807b000c000847512c200bc8b08de4800b000c1038095000a317c1168d8904ca02540028c5f045a1a2403780010326038400686c91b120b5c02a803d1b9a36c47218039029a01a488d809908be17c42af8e94807b02540028c5f045a1a2403780010326038400686c91b120b5c02a806b007a026422f846708d245da01ec003040e317c04b80550d961e8c35b803d0ba206046d1403d8d961e8c35b8055030236da002c2691b1200140e18dca800b003404a86b304d21a240378001032603843648d8904c60254359800d04d236243268641068e07a400284691d2100168f6806b0d1201bc000819301c2035c3648d8900aa026436586cf0f461e4c35b86dd04d6066c00281a31b7e05e46d0400580d6015404c86cf0f261bfc36587a30e1a1b0413a8003040e0b448b985eb007a1c8c119840f000a07ac191807d1b7a0a1c6ba419b80aa370c6d2819b1c4507a6344806f0002064c07080d71b120b54155409783d2374a04ac00d000600043448095012e017415b82bf1bca01bc8cb8193016e03841504097812a025c11ace2d001a09a40378d8900021b24344819301c20b0c6e582351b5d0a8634680d10361098e7178dcd1b6208d6191814d04c5025e00180010d12157c0034095801a000c00080550d1202a405a845f08e211dc0c1800704d236240c9802d01c209cc0088e831b9636bc0358039029a0252008ce4d10f238e2006ce6d0022000434686890d16003411a8c5f056204dc04b822d08f2) (ReplayFast.packedGroup 6 0x1e3421b43eb87d600741fa443388661e3439e4445888a0fd24d5c6490d291e16068808e8eeb1a0432183ae8947128c465876b0342243c32b806700d61dd439d88e30d121e1434a47998ca20b0a3c2c4a3119601ac0328769117a0f543bec799086d1dd625188cb0c631d6c26681a1121e1dd41e883d911ee277c31847758efa1d623b5c76b11de1e1429e8759117a1d1c1ea87748ed7019c03580650ed61cec4718537117a11fc1ea84330f331ce43bec7470eeb449446a476b80d601943ad84cb0ed6238c29b88bd08fe0f54219476b8eb21d1c27886930342243c25384b707a20f6447b863185ee190c34044a39226019c03580650bb2238c25185410a7622f4477843588fe14843ad84cb0869128e2ec88e3122601ac03282b70676128c3cc88d50eb214b43ab86690a9e17ec3d987650ed6135c34f863111de15542b590e71eda11fc22288bc8c6319140d0890f04d2068448786310fc204c41ab88708c630684487891321ea0dac31888708ed7244c33486450342243c27284ed11de1f8487a826910e20dac45783930d3d176629a84ab067506860d087970ee906860d088f70ef21daa0d0c1a10eea1e5c3ab85d911de1e144d588bd0efa1de44ef87818cb21a523bec06700d61a243c088e307c61df24d5c7750f2e1de44d589df922601ac03485db1052242a4d5c7750f2e1d5c2ec88ef0f0a168c32c81a100d6019421b83d10f021a524bac22106391e06033806b0c961a2415387808bb31dd43cb87570b4606844ba88cb0bb226ac1ea88bc935701ac3ba87970eae019c0d085a312ea232c39d88e30a6e1d7c411877712ff02240d8497786ba09e22ecc06b0eea1e5c3ab81a10b4625d446584f30ef20b1c03485d9096d25d6489806700d601943cc852111c614d415383d107c622f423f8432928f0bcc31148eb85e60eda474c21d04f11dd648986610eea19f244cc64f075e0bdc02883c707d91dd627588d48edf0c0c18d41a18eee1dd40d088e301e6047c08888cb0fc213ec44a41a180d601940d0876f12161d2e2ed874b0bba177c47b877f117a208c26788988343068447788930a661a241bc8859116f197434a476f8b8e1dba44cc43707120e141ed880510b2047c46547a989c21ea2414c9050baf17b42eb4631872622ba0d0c0f30342232c279806b00d220a431887969053244c0d088cb09e6452a3c6c4690e691db6163854d0aa31d942b541a18342226440281db0f19068641480f31226198403380650aa2068440281130fc214042b884a1894219f22a8c5510eda22dc2b84829905222de27388d49133047c3ba4829922620a444c48a38b2200ca44cc4791226198433e87970f2a1de487c869b0bd2184c485874b0c411e361c3878c8a43152c290479980ce01ac25184ab0f312256033806b0e76129c444d1470eb118c616387790972176631885d9120921e617983be9053153446a47fd8cb207523d5c1df0ae11e9e08e82a68f4b16442c780328f4712ac18b479b8ed623da3ccc52311c51e4e247857e8ee31dc434a4791823e0c723c4c77f099e1e223c7c21d04d51e363f0811910b11e2e03580650f13120421a478580ce01ac299853b0f011e0e1b383be8f03238c3bec73b11951dde402837d11251dd642c837911251dc62ef87608eab01ac03287548edf23dc2f187608ed7241439ec06b00d21cf23b4c5e50ec3208c3afc37b11251d7617283b88eab120c21a47538f3219f23a5c06b00d2176c47b89050e7b16242ec473b894e148a15cc2b923dd020e2a28083016e1cde03681ac8e6314dc18c472f80960232395c53f03611c9e3938ed301763d1a393c0c3017a3a92392c5330a7a063400c808c8e47179422d46ef80f21bbc0f1472181da062a0e1c1c3064604ca38ec1cf02811c5e2bc86948e2b11bc2ae47138a82196c34a47118a861a52387c6b307d906fe8c781be8e1b0c0c13547098c3e1a52383c0bb006e0182381c0b509311bfe2ee86948df7177c14a403d8566074c01e46ed83a61bb237cc125025a038c13546f781be051a0f4c1cf00b607a237ac1e300f61bbe36186f08ddb0b0488946eb8b421b12373caf503c51aee2d091af0d7510be217807a8dcb150419d46e380620fba36fc6570d291b76084820d00650cce19986d9839e051236bc28d0d291b4e2a0869483eb07d411346d18cba195c1b746cf81be04fa366c2c107511b2e01680e90542089a0f0c52b0841037606e81b50d8a1b1c8d784250266078419083ad07411b2635380608d830344226808e8d77040426f81348d670f241e386548d5714bc2b546a982521a8e2a181ac868b02fc02082810d410cf619e864706891a8603291b080230194008469780b21c8a2fac0590be9096e0db825a8d0b01a45b84683990643aa2fbc1b70bed18e6032889484cf0a8c1334635800235ca030c05500c101f6032807c82ff019c0bf407980ca01e2119c059046504d602b81348267015c099441580d6105203dc06500f5185e3cd878e8bf71e6c3a945f18f361c722d2c79b0edd168e3d387368b431e4c36b459f8f461c4a2cec72b0e2d154639586ec8a631cac371452f8ed61da2296c76b0eb914ae3b587548a531dac3a544cf8ed61cf2266c7890ef9132e3c4873a89931e2439744878f121dc21ccc7ab073111a63d5877688cb1c9c3c244638ec21e0a215c7610ee9)) (q (ReplayFast.packedGroup 6 0x35a602d8ec71db2052c75b4d6580b63b1c1918f029ac33bdc7f4814d1f49357e1b181289abb41e42d590e48f831f046adc36d1ab302ac057855d21551f1e355869e8f83136c05780ab0fae1fa43e087cb0f8a15743e3838b1ab11f1e84e83970f8d35668a286ab8d561eca3e5c67522991f0633f836322ba1f2c1bf87c09aaf05440ab8f749aab17743694d5388921a52382c7df0e0a1f6a6a6c5390d29351e26b9131096d1e6602d8fe31de2054481b474f8bc608843cc826a8e0b0174217c58d0b69078633681e122a9070625291550ad61d3c3b1417b81f61f82060c0c10382067428d842f02f61c1268dc0a30142183a382c0db033a05fa292c525074917f61e6865488cb027404d83c5009e00ca166c04f07dd099e0758146817301ac2e881ef0d2e02e41338705059a11942fe4d178cba442a689c475079a0dca683c34f077532ce02d816a995714fc2bf4ca5869a454a023c1ad0356011c0474c9f860e043418e4c918a961472647c06d00e2178c1108294990701b403882e5042a0a3a637c21504f131ae284826886230bcc18883be98af17e47f54c4381ee30225e7c3ab07712f0e18880a7014a0eac1dd4a758ce64532132c0a9014a01cc03786450aba099252ac53d14a910862108529096d20662ed86948f433e2c7be81991e3917fe098881886230da453a85ff06221e841ad8379101929562ee8c428f431d142e6835b06f221822cec219051d0c462ff881106d229d443383110b3a1fca3a2c06d00e20bb45e1459d86b62952188caf3179e223c102874501e60c5441c82fd062216743d0910306ce1f223a2c06d00de06a22ffc37b06b60e1441c44638bfe118c3a24c4380e601b4247845896e301c45b88c43033206747c34c4396e201b40388f1b032e3cf2620c651063930d625384b897e301cc037853517e1309e338913a9813129427184b894eb29d44504c0586f620ba354c06d004e005c03786a9035129d61ad8a7497e312ac18c4bcf80da01c4037829517931a4c0d64bc38bbe0a4a5b8c06d00e201bc7979007033e3dea586cb0d10f60e3c4344b0d871a0e5c45c4af9842a0a52515c06d00de285e5158a171f1a06747a046af8d5e1eba515ca2b201507f619381fd0f412bd624f845895e701b4037853f035929fe1bb88b494eb0de44324a61804e02940a34a55870e20e2515cf7f033e3cca50bc19703323c7a4efc19d1e9125fe2a5888c8403012c04741ff83fe080432a49138aca15a478b490f822a09e2485c6670d3918be64e838115f50cae2c48598864b0c94317832a920b013409448f78d921b1202bc05714c11d6e8b682d08c57072407381468a5b14b43d9875b099a17b42e9862b0d3523be14588e3819e023a46ac54512fd232e15983aa90470eec41183be917b371c0d548af8fc215343a190f90d35224e1bf8b4090e32d041c28ac68f6f0dac3db485986d620a628486868f3714ec3cd4823807a160a402ca2b0706303a3f0c4a509ba12e23dbc50b0d0d1dc625287708f1b15348fd878b8ada1dde29787b28ee313748fd84b90ed71d1c3d747698a7e15f23b0c2e5077d1d7e1b486868eab0444150474b842a09aa39ac11106c20a82318c11906ba0a82251c53b0d2911a629d82aa825b03840c54127825a006409341a18bda1a72031c7770342018a1fac64f05ed06861fa88e30342243c489806700d6128c457863111de152c29087590a5a17ec3d984691196142446a87e1095247ec896838b10e20d4c1dd44699226152c03580670a421d642fd84a711aa136c23489128c63068448783f511c6128c45784db1226019c035850b0a0a1f8446a88cb0cd2153c39d88950a5a03ec3d988590d3e0d7c1c583ba89470684487891300ce01ac25188ef0a0a235446586690a9e1cec29687b30d3e0e3c44944a39226136c0d0890f00ce01ac2a585210eb21d5c2fd87650ada077c3f085091196235425384698cd213521fac1a1121e195c34485390d2a0fd4485891300d601a43b085e5120a22f42eb84338efe133c3c543f5886614e434483f4886714e434481a1121e195c2198771121510ce29c86890342243c32b8695086611a447787550ed222f2234c4330342243c0358065086a232c3b488bd0ebe10dc41183db0bc623da21ac5050bb110ce489806b00d21cd4234882887eb0684487865700d601943a5869480c7244c033806b00ca018c47783f50ed6232c2a08535117a10d447143f587ea128c0d0890f0866232c155878d0c8a44e4457443380c623bc3af882307ea068448786570c6213c447186890d2a17942f185df117a125c47b890b07ae120486e40638342243c3db806313be10cc4118381070a22bc42c835f0f37160c2be83bf007a0eea219c9df07ea06844878657086623dc2f186950f36192c15588ca8867277c0d0890f0cae01ac03288050d2a17942ef88bd121624141eb843293bf14ec3b588ca900b0684402890e87eb0fd450b88cb0946131c3af88230bca277a50bc3f50ebe208c2f2879b8ed6068448786570c62238c34486948c63019c03586310e751df62ed86288867120421943f5917a1df41e8806b00ca10dc39a846907ea0f843cd43f587a222f4251877d098e013c1f783f513bf068448786570d2a201632086808f1b0e0c1bf8805023e21623bec8bd07a201ac032877d11950fd6035806513be) (ReplayFast.packedGroup 6 0x40da1b2c0af013a009400a857b098e0d9442388a708920fb429d8498914f3bc41fe90a0908f42a41b2c57b004a008400a88470a7a14fc29d83ed06ca3edc0958361024921ae331867c86cb008400a886b025604941b288cd118a13dc46c486b9d5e0ff47d7484780b6211c7db816b0f89211e2bd868d0d26131c057809d09321a446b48d9f089e15142a08427004200546d2812b02920d94423886b119a2312423cf1120aa3da481480c311ed131e2bd83150a8e009401080151b9a373c2c088ed108e438482a83f91ab6159c86c87d7098e0fb42a28dc2908f016c43583fd0806435c7fd84c709a223122bdc315108e36c42a3805b1e1e3c44760856309a215ec46848479ba6016c42384071ff9211e6e9884702aa3562423cdd3062a36fc6e284d10fa20d9c1b088a706fe211a6e2c0011b8936fe6df8dd39e2235ac6db8d6b0b6e374600286949b9f3abc7db84031f69373677890a90806429a58ac3ff080e4362489ce8907fa39e2476c54700b63b4478889131d82134446846979b6244722abc1ef0d2d0c5618a88ed1b62155c18a88ed162a00042ba8dcd1b8b3a241ff8dc521b1075e15181d69b9b101c4764dc58d2a36de057809d0896369c24d48cd89d6137c4664b15880e438a476c315223a155c18a8f1311da02bc04e8b1509363c441fd8d671e0e369c8834daf802a1e146b8c5df0d292c5618a8f11162a35ae1fd8f069aa70e8477e4b158aae3c4c476844b0b6e441a476c0af01562c522dbc025002a196c32c83f0862b155c18a85b70aee3c4a3cccdb70d2916de18a8d71004a00540028f0f1de2059c1fb8d531e0d0c561ff80010aae35c42db8025002a23b42bb8573062a059c283879907e236dc3c043158aae16dc6b888ed0aee00040128015062a354c3cccd6b21450c566b885570b6e23b42bb8daf0ae61e6418a84c51193101486b43158186000402d8021002a04a4092865d062a065434a8db71fea41940db88c89b6f009400a83f10bc20fb26d7c001004a00548248da3206d23b60008025002a23b48268daf1aa713141f88d5307d936be0b3903a9b4713141f883ed02ce354e2f08da491db1e6402d8021002a030c86d90ab1ffe13140b381b70252049418a81951192419a3fec025002a0fc43fe83ec91931b9c1ca479980020094010801502921e6426283f107da0494428c6590bc244023ccc05b1b6e3fd22abc5b70f8223c43cc8557119213dc6d787ff9e220ffc86c45578f3235c42ab84051aa636f22abcd710aae1f046d18ef08aaf155c3ff8f108aaf1e6405780ab013a1ffc87190d907f2438424c85410aae0aaa3ccc5b70f8223c442888c909ee14343cc48518b6e35c43e088f11b8a0f8c2e588ec8fff16dc3e088f11ae2140c3eb811302321ffc1c388509b8b02bc04e8025002a12641f684c51b8a10046d88f0e9b8b02bc04e8499004a00541f684c51e2236c6202840721c135c67578d71080a3ed26cdc2c7097935c67578fb9015e02ac2038fb70aee157247bc19911ed16de2b085b71b3635c475b4d9b9b6215846cd87c10b6e35947878ef11ae637147884db18ac236c26e5c58d075d37160b385170cb6130a6d2c021002a04a40928d7d8cba44023ccc0af0156157487145b78b6e1e646b28d539b3602bc04e840707fe35f474490d921c212646b98d529afb366c3e08da502ce39e486b8d7d0a2d370e1b0812a8b6f35946cd80af013a3ed46d684991ae60ffc6a98fae8b6716dc32185b28f331e647d04db18f8236c26dfc40721511e663cc8dbe9b833f840a890349b7f1f0402d8dbf02de1f9c27e90a89b7f1f0428684c51b7b0ffc85048f7806e23dc03d46eb833e1baa6ddcdbb201e06747a24dbb833e065c79b4db782a2412245fc6590d2a17842ed88be9b6b016c7e5814d1f1d36ce330869a9b6313f427288d888bb1794044845c8aaf12ac2ab4daf8f8214326d3c025002a17742ed83ee9b4b059c26285169b47059c28a4da1815e00946cb4d9f81560084880818c9b3b14d434a4d9b815e02ac344855b1d193666297856c8dd701ec37581009b2f17741b94d959ad63bc26c9c3570f951f063e08d659ae235926c8c5db05ed363e25291549b170bb41df4d899d5e0fe47d74d6b87f242826b2c4051e25356e02d8ffd1ab3054482a422b872a1adc115859e91bb0db4343486b89e2137c46847c19ae21f023e2c7c509da13fc46847c58fae13943e847c19ab20da43e0805d10d641ec02d90051e26356405680ab1ab641640a883570f8a0c8c1d490d290d735ac4358f1302aa356c27287d690d71f046ac80ad015623446c488dd1e32362c4538d8f0fa20d641d48d6510d5363e0ef8ed89b17016c763836b0fa2054c76c48dd9ab20da402d88dd11a2356405680ab114e362c6c787d106b20ea443583931fe5363e02d81df1fa1362e3e088a71ab223441b687d103be055482c4d8980b6237405680ab00ba41ec7718fd902aa1f441b58359114e0ea4435839320dd361e77a81531d791f066b887c09b07052c75e4d7f9afe05440ab8f729aff3e2c0a68fc69af33b0c0a58eb29ae302bc055855c9ad31a24057809d093235cc89e47c18f8235c474686571af23c5c6b48d7d9ae6130e26186949af335ac6bbc15120ad1b4e24c8d730da535d60a8903a9ae702bc04e849f0bba12626b8c7c10292143a6b5c05b1ffd))) (q (q (ReplayFast.packedGroup 6 0x2540c59026812b10140084045836e030c3734023808a06dc02d81bb1ffe3724008800102ae00140798095220e15dc2ba802302d623140d887b8812b016c0ab80c3007202bc04e8499084e0ffc7fa8061089a1ae479686c303010116008800102ae030c01c80af015602740108045093235cc2138095017203046e885450a6e11240c68dbb07fe02b2065c0390d9102b605680ab00b63d8c7fa90230302036406e86c5217a46bc0e140c181e6016c32c86910b6e372473c8d8d036203640cf86eb07b2200205cc0af013a35cc24c844d089e374432d86571cf20ff42868e88812b02bc04e84990022000402e80951e9e11341ff9070812b016c02e8fd701b238ac057809d0932109c6b98157018600e4002819f03021bac36286c7096a46bc35d84250bee41dc0f1850d0f82152434a8d690a8a1fe2022c0110002055c061803900ae0112021c5790085015e36486f2808b1584008800102ae030c0f180238156065401080010022008c6dd818d0a66067c0228db707fe3d8a022cd8d1ba1008e0cb8195000a02ac04e8021002a023429e844d004606340228e790085011604e8015011a110429e800507fa011431e8e890aee0c5a022c09d002a023429e8042804700146f1804280230014000805b1ace3b0406c801101823c44768814b036e04d48d786f300460114787857900ae02f405c40578af2158402d8ec1036e052c6b3800503c6067c05c40458ac2016c76081b701b2052c09a91af0de6359c00280ab013a005406581e3032a067c0cb8ea31d96023404587252215008e02d8ec10002004476881b701b2052c09a91af0de61b8435686db00463c3c065805703c606540cf80451d45015e2b38d64808b032c02d8ec1036e03640a581350dc21ab488b805d1dc2027402980150116011477381d5050a121423e8eed0f6a0a7404a40458196016c76081b701b2052c09a91af0de6017477080ab004201a4151805708f6078c0c581971d95008e76880af013a126424f861100460b4401f80451d46113478342d1884e1b0c02d8ec101b20174770805303023a8c2268f07088207547868ee707860c8a0eac09d002a022c13a805d1dc20a14776829d01920b420c0c19f0301008e21386c300b63b0476880d900ba3b8407980ad00a6008c0ca88d503aa3a8c22684411e0e3c3402283c3064609b4773432380d207bc00941d5807e060605e807a8183016c760814f09b603cc0b587d080230604787801108023c42008c00100b63b04008814b1da1004606081810022075429d850503023c3c6b380050d2a0c8c3e684810fca369c6d08f0708523c32191c7e70bba17343f241d59ace0014204853d0f320c52060c1811e1e004400080af015602740128021002a141c28581d50ae614cc29e853f1e2606341f6840d011a3b2c7838f0d1d46011406041d59de200440c0842d00ba3b8402d8ec10156009400a831507da07542e285cd12120d541b385b310ea1b34191442d9ace001421684c98a7a1bfa261c19f0de910b6012801507da0c520c0c0110ac2016c7608d67000a000407980af004a0054768814b036e130c2bb85791e26134c0c085070a16132424783ed1b5e3c1c7518045033e02f40f186f106e61b0c786842d00f5132600280af013a126c21381d50b96173445f88f883ab359c002891b0b92075447f41818aee3c4c26d84791de206043f3867f0a0a102424787e50b86172438244098f9e009400a87cd07da0f54783418180ba1f6c2e283d10fbe10242d9872d099217a43f490f90f3a060434e44c380b63b04788816b09a213ac26f8f130fce1f3c2ba86810c8a0cea221c03f017a1baa1b2c2f70c9e0a9a008c0011de2016c76083651e22110c057809d093235cc008850d0a82359c6e8401186da0042221cf0f0002004476884430ace0174770805b1d823bc405680ab06aa0d9c1d4886d06470c8c77e4443815e02ac2ae8f1286cb134427284eb0f8223c2008c05b1d821f1478885150f8200447878ed10296159c3eb40118f8a3c442878d67000a02bc04e86d2800302bc04e83650002004422184991ae6187c4238eaf02ce0014261461f80023bc2221c44300020c5618a8f06802300040088ed0862b0fdc787401180023bc43fe800108860d9418a8847114e3c1c00283f71e1e004405ccea30087231434a401187ee3c3c00281bb017a010c34a80ad0046004430f85df0c363684776826d1e2a3c3414e8ee708d616ac05c4011815e02b404e80530046126c21385e5087e09b47868ee708ce0a8c008827b04fe3bb41258ede918b02bc04e84511b5e126a453c021002a15e429d853f114e059c09248a79b123aca423c021002a197432d8d4f02ce04a23fec00100ba3b82000c3ff00011b9e0a886e700c101f6140807c8003110c464844321420d947d78001015e02743fe84991ae6059c73c84c3898636923fec44321420d947d7816700b63fd40108015209205443ed87e70a0a357a3edc5c50b9a172c3ef87e50fb615ee2ed858d05ed131e16384ba8887131c2218fb5080a3aba221c00508860d9401280151b45131e1b2857b0af20014263457b800a02bc04e84990892131e6db84c688870d9422184c51f41110e22181790ff9131e2db8694888705e42db8365062a009400a869309820fb429e84490a6e110c6cf90a7214a406c28d88e10ace) (ReplayFast.packedGroup 6 0xabc13648198cb220626a7c3c506e53506123914c99ef15242a890ec99c7044c0d84cdf8c8a12fc3404cdb8a9e36ca296c4a90a9e14b428e452382e6148a661c6690d3932961e682f6992304c41b48fe898d70f141b84c678bf61d62624c5dd0dbd2dee2f4862296070dfc64a4afd86fe3272547c39323f5283e30185b30562188a478c8f116a927d633b85950ca927be2a7854b19f123464688a9893db11fc2b549df870a2b42200c40107f6435a48dc4eb19ed245e1688a1292170e144fa42cd8a6a12ac15585d9078a0b32484c591041e0eba481c051115f013415348978bf2225c8bf890a914f176c31047b98bb61ee41b8487d90fa0dfc1c388ae90fb21f445348ff969e0e0454c48f786fe23da47dc5f90cce1a6a47cc385160523de1c28ad691e30e0454e48ed91da0dfc1c28ad891db2a7c1c08b5691d30dfc6494847919a211a3b9ca8f0712281225ec4bd0ee523861c389ec91b3153434d48d1871228321ccc2fd0cde0e62451c2d7075e0f9c45148cd98ce18a2464cdb90c5123162958669094a153426a48c18cee0d0a45fc58d10db19dc436474d870a2b3a298c381152d057e098874d0a62057a45dc48f0c41001e17a8006915f0e144f548a793ce0e0450045fd870a27ea1e5c3cb0bf9225e2c585f90ba521f61c1887c91130e144f7487d87122a2a43ac049011921b612085b48a530ba441f44bd8a5212f2373c46d0dcd217e236837290b70ba4314485587b6448a423c4750c1d20fe10c82908fe30e1c1bc87f090631fb41be88368fef0e1c3fb482b81fa2252413c46d093d1e7617282508f331e743cc481f81660ea23d3c54107ca1e9a3a9c6610ea520561a7833c901735042df8d34900b00b40178273016a17ba3dac0b101661ed2400c1cb074d15463ab85508dc30de437047fd805e007409447f986ee2cca3f4c37716691b6e59a837716951b5636a83790db51f9e1bc8c128fcb0de462447df82e606b23edc37f19451f5e17482968fa319ac1c9869c8f9f153c5bd47cd8f661a6a3e2c37d14111f0629487728f730f341e282f68f6b09cc01885ee8f530724073818c8f3b0e1c1bf8a468f33284c1c18b548f13153c52e44f38dea129c27988888eff163439646a185ca1a8239ec6670be61a6a394c72919c51cb633985ae8e5317cc66d472586d60eea382c5ed0bf2337237fc5ed0bf22e9237ac4a719211bc607e80fb124d1bbe02883f08dd7153c84e46cd894a1b32373c4750c491b861bf8c1e87a70f4c0b746dd95fa2d4236dc37f181d1b56597837716891b4e2f58ce08d5b0f64892463d8d5a18f2366c0fd0cc61ea2118c58904611b2e26687b10d39088e1f3822305851b261c38a2e8d8f0f6419546a184320a5a31cc6a10c711b1615d86228d87077465842e785ce0a5a35dc3870d6b0de451746ad870e0de451946a186fe0e1c1bc8a288c7318e4342c38306ee27fa31ecb3b06fa283a31cca0106fa2cb205ec0bd0ddd187e0e881468c0f086c36e460581be1b2a2fbc0bf0d4100fe05e803e8baf19a4457407d808201f2152c2a50d0911762a2845c8b6f0dac635457987264512292c35b11d1134e05d8638899f019c6f240ef839a03ba224c111194910ce0248226885b10cc2148385099e1124035806509a620ac2ed842d103d134e224806b00ca178c2ef842d11f5133e48b85df104d130e1bf837910f910ce214843306f2225a23ec44108f71ac487b443388920e1423d85e3086601ac034873d0bae240a219c433089111ee035806500d220c43c485d6889f0b941de44498892178c2f0844e8893112445d85e5070a207a224c5c9089211ec2ee8385105511ee224844f870a2052224c5df0bca2302220c0fb181110a603580650852217c2ee85db10b620fc42a842d8e7a1dfc26783d7086d10a62e488550bc6202c1bd8836882719cc8ae44098ca216d21e9c1450dee05c21e1c37906ee25421cac80506ee0df451d432387b60caa168c38707122a72012c02513be404a167c53b06750a16069858083e317242e185cd1a550756067828905f1070e2c685ae8327337c1ed8cc281df03bc292418189560cc209ac595006504ce0fc84128203039c8dc40dd8a7e35c2065c1cf075103060f882428173181405a8606815b012c045409d89c613a42778cd2812b15140d8407b8a820a9a02ec4a7096d016e320869480a71ad434d403f807e130a021c1b7018600e43734025833e065c79d40238a5e1ca200ac1c50265004e1ff88c88023092c1d74001802200040119037012a40c400980ad1bfe0014057809d080e101482a905300861262009c05b1f96036402e902d01e636d401c8053004a00547a28065017602e406086c500f6109c125902b072a07ac35c80130daa0f4c0809049096a0fb2060cf45017603cc6da80ca817306546dd80210156062a04ac001004600440558021012a065405c818b1b7502e60008011004602540ca80f31b6a017481681930d7e1ab414e80c5013a0054045827507060b3a056c40507fe414c2269048812b016c7e580d901e636d402e902d03261ae436a86c3018a00e408084b5080a414c04a83ff20910256012801507da109c226807b1e89008e04a80ad0046004400090a700b63fec0db80d902ae030c01c869700c21b9c35c85610daa040425a850f06da1432056c023000202ac0108195032e)) (q (ReplayFast.packedGroup 6 0x378c72b83a70a1a334c85d906d1b7242c484285ab0ba234f273ac2f504023a1c6cfc61d0d37143434b410f8bb635b429c868d0cb2043c3118d1b0bd2372c10f8cd30d3623b2087c5db1ada14e434691210cb2043c1f680310b1e0c341d7870f048a31ec476869b0bd2367a34dd12107da00c4186870f0cbe0f44478869b2295367e2d98678821f0bd410082e10bb635b429c801b043e372c121825306de3a1c30780b3021d35b61798e5f0142027c1df8d6d077931ee6cf837f18f5327e1f48c9e9c9b12ac25783a49b9f150c6ad81130d5108462c88211075d343632886431c9924160d881ad01c2241267ac04f02512d164f78cf51a19189e73a8cb485070a0c13980a1016a0aec24c8626815701bc1d280ab00651d1e5a28379182a304c2a58dce85bb0a5414b82dd04e51bd63a386f49d6f06c40d681091d6d3ab61bb8a889b0735fc7678d831d593af68a5879521f23af41c7837922b22a542a58a929d7b0dfc5444eb780de00ca752cea50b1e0eba748c0731d213ad675a907f1eb209fc8304eb59d6a09dc1408f529d6b3d3413d905c9d670e4c1c78aa09d4b0ebc16b86511baa0fb274dc38d16553a6632285b49c77062471d426f855e09ba555c695155606b274bc55d063d378e04f8de29a37397c68d8622839307240a04e4580a20bda087c019021e39120f9c1f304e13a560e480e7027d3a4e0e583a49d230f14019437186e2163c1e282c29d170e141bc8aba953f0dec1bc8a9e9d0f151429c85db075e0b5c31086230b1e4484069849907da02cc0278e449cff39fc7ca8eb502a23dda741c2ed052d39fe73d8ec502ae3f3a73dc14b029a3b5a0d1d04b1e12425c7d881a320491c761a1871d067d124604f84909cef06140d54e7598e20e3460546e78a721b9a6dcd09b21721a6485d46e7896606241b98db906310dce29c8e4306620dcc0c481f6830f061c19841758dce05d272fc6291cbe188a0fec66103fa452a610c37b07023082729c6771cb21952723ce471ca539c6628854d1875187e30f81688acb13f42b24e6f880a3bc2736c3af0ca209aa733c3af0ca2163c2c8831d1cc704240194e61860a0c1c0194c9f87c2327a72cc3091cb11b0602586c09cbf11c424c4e59861600ca72bc46f093139560028e309bcb19846f2469b8f2e1e5416390f90d361a745a28bcb06f2017460940538cc2014a64fc11f193d394e60f839717b133d62a68cf49c9b0cfc72683429c9f30841bc8b569c9b073c1d34c9f993e0c7418280329c9731a42fc8c629777047c13c4103830a040c0d4469b8d3a2eec34d4e498a8643c4019810b06752eee3e8838f177a152c5dd4c7f822209e25dcc38f07262ee263dcc7b18fe13c464c4c7b89ee31ea4c2c38d130937be6f789bb0a9e26ca6ebc4f11bad27164e289b98a9226e25e5cc0f072e2f2a723c393071e2f1a072c53f0dbd038e07180e50ca9387e3308e1e8e4715143914e45874a06a2721c539062d0bfe17f82fd1779373e6098c0d1b9e303a71ecdfd0dbe14e42064b4b81c206b25a2cb4b16922d0c5a2854b1b9d38ee25983309c732c6c1cb8b2c9c6b11fc5b04e3384320a52718c53f0d2931e663c84f909be262263ccc7909da261a633ce3109f2319a4d0c4f70a06268221fc43f0d2938c666884ed135d319e26f89b68a3b19c4254840f0a9e388c633851c9c5f18ac0d543a98142027c1d44e2d8b922eba714c5bf1a7d388e2a78e229c4f0d6c43c4e2586fe2a32711c4a9225538863348e0b0d35387e334866b17d138761af83ba9c370da41df44918146157a244c491091202da703c54306752a9e7038aa69c2f0b8c1df41358b2604d26dac5951b69384e1ee82a69c2319a409885791c170b2426b4753a3f61d4c3d74e09841a086c019443780ea10da25ec36710f10c8e1ed84bd0645381e1c28b229c0b0dfc5914e038bce1a52700c7ad058e302230bc2fd0ce2185a3c5c78b0d3d37f62a28c489bf70e145834df986b245326fbc11f054137d60ef84f50ad937ce334866b164137c60898509067537be2a5854d13611b2e36585890ba91d3600d802d025110c620784308a631d341bf85308e9b1d345a6494383be250a6f6c5490ad937ae17e8de98cda12942104de79ae60c626f2d0fd0cf9378e05984989bc303ac0a14ddf98ce43b2239c47302e9377610e82d49bb711b40ba4dd989be13e44d94dd789ca13fc4d04dd58236089418e4dd389e21db63b691249b9f0f5423f84f11b9b450c02e47478eb21d1c02e4dc986d221e26e2c4a90a9244b26e1c647229936fe051855c9b7311cc1b94db787aa44926dac23b0b6936ce2c682d49b63176c6e54daf8bb60b5a6d3c36702e13696253840f09e20f5423f84b70862132c3a44da3803600c41f64da1843e0b5a47bc3df058523c647b88f098f713f463d4d9f9b3e2e542788b749b3f13f427b8b6a95eb01b4039809b01522bd2669ccd309e213f46cf409d99a613c427e89af013a3342669ccd309ee3682669cccb09d6334a6d0c4df19f1367e2728cd09b13164410782c28aa32c442a485509ae711cc2ae4d698b6a16bc11f860a9acb13fc272895696f32de45c6854917092de62a6854b16f114b6207852c8ad317345d545658a0613ac4d945638ac643442b490448ac715942b190409abf410c867856721a5356e037806d035d33de2078cf69ab3) (ReplayFast.packedGroup 6 0x23a45c74f17889a1cba788c6570cb6334a52cca5901f6284a581cb03172137be3018622938b37bc4e289cc9e1f0d6c475475d86d21d72388c65b0e213b8e17883be8dc7006c3714e0b8432178c1d743b18a820f8c155434587620a7c1a24d9d8cb61a246ce469f8cd2382c34f4ed7894a19a48fd854d09ba382a761c0490f09353e89184a522652ba623b8ae685530aa45748d4e9d57178416b4e258a860a9a386c34b0e190aa60cf8d4e84670aa411945f1995230641cb8bd485770aec13943278be217ec193863309b1386e28286809b0f41d42d590de833b361c0ce81971e85361e79a819f2019357e6af8f2083333c947c281991f29357e7c781991f01353e79f81971e612ba60ce900895cf0b043054ae59b0e05740a88fe680af196c2514037806e015a56ec43b15b9079e02b81e695c714ec2bb81d1067612bc0a04ae18a32063256fc09f0166126a56ec46d1a9d292e00c8a4a95b70de45614aa5839a062a546c1d10289080e76182031d55298e1d583bc949700bc1f74a3d806200bc18686b293130d9c283816c928f299449781df148524f62e48a768ac7256c4ab854d12cd07262b18d5e81cf039c0e449378a9a24dc0ef81dd125524de4c481db147923864708c9b1322076c52448e191c229ac0ec89cc91c3077c0ee89368f9b176c4a345a98bbe0a42220c2c70881078608c8278815f07845738a6303c22b9c5258a8d0b962b8405788e0898f014411341e183c20da45648a4b1c4907865258a8d15d245343438675154a2b7417e81e115b61424282893d15be04c475d8397156907868a68add0ce62b8c33a8aa50d0e136c32f864314962a3425281e115be142c49e813101f6170c2df8ae515c213642ed82f70ea20f4426341e1a29a2b742528a4b151a19d455282fd0ce62b8c34384db0cbe2ba42a681e1118a16a43e64a4b94962b9c5338ae106c6453433985bf15c5299e1b1821d1b8609aa525ca4b0b8a2b8a51fc361147d292e5338a4a8ea7139c3a94a699cc200cc08282a094cf08746d88a638b9a2b92525c5cb15c128fe2ed821d121244141d7831b0792013c08280329417047c8a949f18d1214e436f45bd947e3b5c77185bd14d237245338a6513e2292c2f08f1093e3109c70d82e513e218441b485e7229a191c8b18a0a8b7b3b8c5328ed70b7a170453345bd8bb616f45314ee39dae28fc7718a3f14ce104c2e68a689dc7177c4f88e2714153b1e10e8ec69daf28fc76b8ee314ce3c3c53485c10b8e29946e58a629e1f104c1b4914d14ca190c1d78f109dc73b5c76c8a630b7e172c532841314d13b661798db10c52188c238860f057e094276bced713e23b645328ee314ce372453485bd1e1d3b8e76c8a651dae27c47718f118b76298a76cced713e23b64787ca631dc70874505c38514153b662098ed89daf0b9476b8a631c363b662e58a689daf0b9410c82911da629a41d7858d0b8a2992769c41306d2455c130824e86930d248a94ec786921c32762c2ed07791abe33586af228905fe06d81b502fd3b0e0ab81511ee1060629a81809d7b19ec28a4ebb8cd21abc8fd4d759fd235d477b4ea5894a1352743c36702dd39d632886430685399e2ef82ed0c4539660468296868f36e432883469c7707fc139472381121c8a6f8c5431be136862ed8da084471794111468586fe1a1203ec0bf00f9373e29c8e3a8423178c1084d898cea0d646c4422b80b208aa6cfc2e9042a095a6c4c50b04d135b602783ec9a7b0c1c1504d1b8bb60eba686c507059d338e283857c9193232431042db852e0a5416d827298f7152c8a24aab8096013c0d449ab8142028c3054969816202cc30544998bb6126410e83af0ca2375418e811f1d4a151439b88ed8002399a44cc00100651f66036807308b51ee609c83428e6f01bc39b4499893202ba3a3c6450c8e03c233cc5db07ce368224cc545083b176c32c8dd0815f176c32c80af04320ba46e58747075d09be2c783e105ed043e16b83af0b1e0fb2057c5db0cb2395408786590bb602bc2a187b88407055c0a58eba83ef13f428187d8815f176c0578dcb049605e408785430f0102be2ed82f305c210740fb88ed015d07de16b82f7048a092c68640af883a09bc17a810f015e126433c84c50d2d02be1f483e105c20bcc2ed80a9015e02cc72c83a7040602bc1f083e9015207dc724851506aa04e419e8245075e0d063288643068119e61f482f50a8619e2101c591041e08e4101441d9132083c10f810f0a86176c000841d05ee193c2c782a70216044c3548032883b2264000824b041e087c17a810f07c210744b484db0d5239224b4c5430cf213148544679811e06c220ec659021e226410f820f049605e400083e10b3619e46e7841d006643c489b489985c20bd4179810f0bb60b5c1d782010b22090c1b9836f04a50dce2a18ce2821f176c087857b06e6196417b87478c9238c468d43738bb6043c6d082f305ee163c3248d89113219647188c7b00021d1c373837303ee00cc052855c821f043c2ed88ed8cb23952141c38f12d1043e2ed8283021e19643dcce5f0c52027c0688aaa85070bcc141824b18f61434854474791da23c43a383811d790a0e08785db0cb226ac1d7410f8bb6043c14188bf1a350a0e2ed8d6d0a720bd41708e75041e0a0c122824b0f72367c69e4db98cee16d269ec6210b66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c600f837d0df9009600f87eb0d49007e053801f0332060c1bb8810803f029c00f8e27070222ca00fc025002e01b4014801f0056029c75b854500de06a408f887b01e604fc057807106f602bc01280a7027e0664036806f035203cc43d811f002e00a400f802b1d6e15141bb80708333060c4034071802e00ac1f9807300e222143e4888d1102224427d83db0646103c846820504fa1bec40840af804a005c0368029003e00ac0538eb70a8a14fc03781a9023e21ec079813f015e2214446888f1102103c27988a4815f009400b806d0052007c01580a71d6e1514647853f00de06a408f887b01e604fc1bd881b015e207440b840f09e620ca053c6a9004b1fac01281990fde029c41e874507122032053cbf1108a1f0c41c81d9075a21ec0538b708333009443d834903ee066428083758696454a053c87b014e0294036806f01ee3de41ba83a7142d140643d80a7014a0e8451586eb114a21ec05380a507422c345154199804a21ec0cc81f786921fd40fb8b7086930d245e141f790fe060c403825f1165009601285010306201c0fb837b0fe5201e71388128a0300940fb819986ee1fca0c1c06d00e2177c57c412380da01c457c4025804a1fac01380170246213c3f7884110ba103c0c140258fd604fc33d806d004e005c0378a550bba06643e187ef0246214c2808025100e215c4698516900f172c09f41f787060e241be887f190620420ccc13f14aa07dc33d85c50b960664401837d112106662ee8a5500da009c00b806f11a6049428b8025116a201a012c025033122d610e8db08fd70e1c3f5418380e601b4037818311b640440cf8f388d4701b403786a28fd722d4036806f117206a43f548b9861e009c00b88b88fd70dfc1c287f50e8a1faa46dc07300da01bc0c18f82916b04fc2e688b491a715041f187d891731aa409148b5861e0e1c35488088d43178c35048b1916220341bd883891630de41c288108df701b403886fa91570dec44d48a9827e20b42e3882090f72fc400f806d0056009c00b8029024a04a429c8eb690ef0ba4113486981520294039806f1d2d219e13f827b1f311dfe17486228c1343e466141d78bca440209fc13f1b26075a09fc13f014e02945e183a10c12228443f8363114a1bac84c4609827e2f0c4338377116a22c405380a5074200a412180a900e601c4037836304a62c3410a901f229a09942af860f1b0e1824864851b0efe206a433c13f03ae21961b18a7490970924147482f8c8e19442d741d7827e22840eb8c8314fd075e60288a0827f075c09f886506f22282407d03302a23f7a3eec14d1f3d1bae1c7839310cd04fe3ee813f06da203c6c988b910fe029c05283a7015221a48a6839704ca157c45486eb1155203e05380a5027e1f741b683a70152203c1bf8839071e4534132855f10961bac427480f827e0db43ee80a7014a0e9c6c988a510f60e3484c413f8d5204fa3eed157178504fe00b8027024601b40378873002e009c09187bd0fde04fc1bf87f4827f0294013915706d204fc6bf45ff8e2e18a20ebc5ff1b26075a3bfc88d04be2392304d08f0b5641a20ebc1d70c1216740388919105e228412f8ee68c131dfc2ff80a9014e01c43ee915705e60b9448c89111142182448e882f04be17ac77447dd8bfe075c6c989190fba0ba441788a104be01c477347dd814e026c0368071101e0be23bfc5ff117e075a2ffc1d70bfe234c5e1858d014e02941d08e0b014e026c17c8db104961dfc43b88b50fba247a469c1d70152029c30788d31e35235e2f1806d00e238ca407c5e31c6517fe40785fe90e736ec6af42a5854a21cc74e82771d4121ce13d827f1db917fe43985ff114121ce5e188730bfe21fa439c1d70152029c3bf860f11a621cc2ed862291a7029c054860f0052235a439c0a70152183c486891510e6241c2f683931e091dfe05480a70efe21bc2ed860a8bff01c40378ee70bfe3b2a437c58d0ce616d46a08dca8b3b01b4038859c901f029c0528bc307411026323840884cb01cc037864504ca14cc18c47e3814e02941d347bf8cee1efa3eec3931ddd1efe12085b50ca20cfa37ec8910b92226a352c8570b922182152ce9f1db60a0477241d78fba075c15289188bff0dd477e42a580e23b9c0398f0d0ba23c5448080a9014e236c3058a5511863c7c1eb8f0683af19cc8a680711dce01b4209836d06c60d5c0eb8249048e17fc776828f1dbe09dc3df41d78b4e01bc76580711dce029c052801700523b840f781d70dfa1a943f18edf044e09d415247e380e23b9c0f7806f1d9601b475180a7014a09fc152c2a51aa517fe052802706ae0db409f8ec100e23b9c0368249048e3bb41478edf04ee17fc40747dd8fc63c8c2df8f1d014a009c1b683570fba04fc4378ec10262234a791c5bf12013c7e015801711860fcc2078bf111cd236e48f80a9014a23d42ae8f130a9a236a78ed14d0152029c01486750c1e235e1218f150b563b823f1c911014a009c6c988731de20db43f1813f1d8204c446b4f1b80e23b9c0398f0d1e2a174448c877f120d228e2f088a2954b191c135430d806200bc186477b8bc20bda398c5df0dbd185e254840f0c2e1dec2e944b1805e12c43988aa5062d3c6608988d48f03178c3c04bd7819e02324b6c2150521134e5eb84d2924725344b680fd12452cbe0bb8b2e91d3) (ReplayFast.packedGroup 6 0x247a05dc0c301763d12056c53d091e18a422c80cf01592f0632984ad095e38243c8445789a23fb2056c459015a115a5d6c3d9084101f603e916d239d2eae238849e96eb08641748daf0efa27d414b415382a63a9a52cc5cb191900364d1800c944f082c10b80329347289c4d18a488257448409549a3872e2862416c82d134603f44ac49af935e296407b80f516e926be4d7893501fa25925d1c39317370e3c58c4b419d362d025c6c5cb1c59289e1c7838d144d2e2624786288f8732841bb8c588d87348c3618a808ed71dac3e14b71982e0e0c5184b698c8e18fc32686531c752d46074829e8b631944323864d0ca607fc62f82bb0b6122b6456831896770de45c54af98cca19845f5423184621d42572c65b1aa92b6670f86711815045e5a28d1c820f041c08b8032918b137c46248d98cd22362258c41b09612b5e2ed8ed88dcf00b43734ac78c9e3a623d0c2750f412ade2a08e128b530bb42d4417f832e05fa558c5df1d051e8e29a87a29547190432485b5017127d60688f1685bb177c16e49119b2e38f23cdc5070f351b9e00c86e6901319a47114605803218120a7c14f1cf51d6e4888c668a53178c29446eb861227d234cc6eb04a9118e0269148817f11b44044079817e1d6c03c41c7838e1a642314a7f9b2a429a52bc11d021604d2529c6891a991f1e2a687c694a3177c3884a098262282251dc54b0f8d28ae3398dcb048e10ba504c39706023aea4f5c86b118a1e7a411c301184d1bde0a08d89028d099e13386f70675205629f88228dbb14fc2c145698482205223dc47b0dba15a23c3cec312091b764f586dc8c331a743c3861893d711ec5d585c308262e8a2b4c5691759269628588dc934314ec2bf447b96760ddc23d8b508c7b14143af447b88f637245d6447b8c7a19ec24c85cb1735009607b847b004921861078860930b14ec67147938a7a1e4a4b8c53d091e160a41fc5e305ca20fa053c051014e089a4b6c3eb07e2012c888496b92d634fc2fc8d4492d717b42f98d3a923f350c6a585eb1a91203e4078eee923b40f47f581511df116562ca8272922b0d8c448491189d62682486cdd71bb226942768cca8ffb150415546a5898a1ff203ac0750d4a3ca2483c3550696049a194c131065104a602784c5224204a2480c26b0c8e09a247ec5050d0d23961bc8ac491b70e5c56248d7902616c245cc4e710d50e9e00088b9074e074c16083ab069e3b8a469cbaf06f231b21d3c2c103a60e9a45cc1d30dda01bc0d68af30a72475a459c0f501f628ea04cc09913d60ddc4f4409987020262458c38906fa2b12456c18b0322073418b47fd809e1ff41f8407580ea1a947e982811fb522ae00d802d024922a601680311b46228c1f844f389e622a407b80fd12bd22a64d480f516dd226e1ae826a9127177c6ce48919b860a82446c8e1207122165dc8bcc91032d1469241f183e222042e585c51a5122060f88d330b2e07c4714487f86c231fa2ebc66911b238842eb87b302963662430c7a505a921762a08c488faf177c10b87d690af177c176862890a7398418e484f98820b52422c3e500f50d36181834d022a0c6a420c2150e1920f62f28296907314ec2c14833906603dc07d8a109067295c07a8b72905b20b452880f516d120b607b80fb14111f96622837917111aa63f28b8c8aaf097c84042a38546155a277cae50d5107f61cb8301026213bc0fe405b8c6e016a410c37b1669207671781689037074c2ae4817806643c41ee8e2490271944321833e9023178c10c8dca8df705240938d8285070a0c37d8393072e25ca406c04b1d21201e24d88072215202621d849a900f126c29e849e856b034c15a91da90071a4c314459f8a760a9a14fc1cf028d06e60dc829f0b3d155e03485568feb044c09647f39c9e0ddc44947ef95ae0ddc56247eb8bbe0ba44b647a18b3a0dec1c08b2c85530aa43d045f18be231941c68c028f872ffc651838d18b91dae3b58bd3072e305a3b5c393071e2efa3a2c5f107260e3c5e046fd8dfa2a8c559839715b11bf67598ab1071a2b1a37dc283130a2642375c0c104ad0a0e14189708d5340e476781551f8d189e723862682bb2f441cb8c1482b705540ad815d1edd1a96352827f04ee3caa352cf2704f63f522e3c377156d061e29c81868b3b0dfc1c2837915650f0e1e1897306fe253a0c9c1931a55111602586590cb61112095c04f0255140671585ab1d1d13ee2028d6689e724bc52980fb14190a0e141896a89c30e3c1c98bbc89ab0e5c3e343f397ca30cc1c68c80869330f45f5838d19150c4625484d4833319d46fc413f8ed60172091c3f721c102be00d80a780620fc200fc123014e176c00f80af043a0d8473640af8246029c09f867b09320664057887c8333029c1888123014e1d1476388b0824704fc2e581228307047c0cc41238246215c0c1837f1159060e0918857014e1d141c2882082472244053818306f62082053c0a7024509f6120825483ef0f443bd40a7814e235c455882c8333150c6ad4123827e172c2e688fc815f0ba42ce4025894a138425c401f804a007c09f85cd11350096012801f0fd6029c4308c8f06f620b2053c5cd027d01c62f088d2804b007c09f86fd00e2171c012837d1011009600f80250dfa01b403780a680e3007c01286fd00da01bc0388803014f2f24091837b1151)) (q (ReplayFast.packedGroup 6 0xd362e58b4c868f235c3f4802100a627ac12085b30bd237941c781138b962cda029c2410cee1e9a010c8d70fd20dfc43684eb11ae1fa41bf891b004209041a68053068e17a40894347a2961e5487c886d0cee379466d838b14b23514299833101ce0d1a029c2410a8e1bac029434d91ae1fa41bf886d1236008412083551a9229642d986030c021efc1aa8241003e14cc563834d0aa636521a6c8010661044e12085b2804b275c66c802514e5008612086770cf6044c1a685150aca008427387a786060d2c58244e78aca289c3d38c8c804327ac0108812869b044c1208355069a27ac51384e7191b172c5c74a278b962df24f5c5cb1741262e1c18a0690270d2c44641138482044c1bf85651236204c3d3886d8b963212409c5cb19251e9e8a5879521f22364375c5e90b651a0e2e58cd882f7172c4eb411386fe246c2e5867b0d06235c3df838b06aa090433b87b902f6007c6498c8518fa35242a691fb0cb621b464687b30d1214d429786eb13da31d4089881305d2093c2588a268227044c3d3491b8b96328a409ca4107122b3a27ec4fd0b96246a0bdc8d702f61fa61a7887882f713dc0bd88130696172c4f5417b8fd235fc2e5817b13151fa66bf837f10260d2c3f449eb97422e3c4f58b7c9027090433b881306062c1619f8343039e2c1412a48138b96204a3f4c4f70fe61fa48a5879f0a5e0ddc1e18d53166135fe46b83551afe09f6179827c9aff172c6bf47bf86aa1efa6cac00704f935fe1a68355048235fa1a6c355048219dc3dc801f069905ee649817b190935fe6bf837f10272e845c7881316f935fe6498c851026328a1a6c34d026a36e26a4c6771a9219446dc4d5f84be421246bc5cb11ad35561c38a76902719dc6dc865110260d0c1c5812f1dad354e2a68df49a9b35341bf83771679353660e837916a534ae1bf8b80821b043444c48d78b9a316446b8d2a9a93153c254833f06860e2c097869e9a8b193c6dc47b986161ee246bc67b03e2173401088d69a830dfc5be44b386fe262a0c4c1890965008633b84490606007c010834b04821c7246bcd4117391d4e1cf814089cf19dc3a984e70bd20e2c46b4d4387122bea1a6c21b0699139e2a684e700a535061bc8c589a7f2e6469dc38714d934ae1be8a6e9a3b0d9c0ff4d17842a078a30fc3070c3d2e262ee8b888c3f14fc39580dd09923b0c30f857e99c7060c5e04ccb8bba35f2661c1311d7520565e0833a849b0b94126453d8a7a345a0ffcaf3102a1da20d7c545035d00ee01d8044823307fc138400194960002019c119006532ce0788845113130ce51e83ee8f4f1e9c40b48b99d2a06aa436c64f10d90a2e14582508b43072c2d08cab08a22f22358c2f1001105ee0bd86b1117100060008c3288c700042314bc180022f02513c001144d041e000810694af000452b481580022052003c001000d214e0008852915300044544135800204d264fc001225d322e0008e18901b000440648178002205a641c0011ca51e9600087a4801300040044a3f800228fa534c00114d132060008e9098cf00047244c6580023982614c001193d122600084889787000470b48a38002228a041c00101051bb600086ec807b000401e42e380020b8a391c001222902de00080b68dd3000487842b5800232ac15a83be8b432b7c65545238bca1b7a0d7c0890e4606bc205852281ff1ba42d080fe96f3179404482949463177c3bf49f385ca0d6c1df4861800221823fec3dd0ff925de000811b1cc525ae11085e31cd922de1ae83ba913b196438b483d8bc214f445b4791823e1e443298e248f37138c8914739823e3892318c2a51d6a055403a46079c36141432282ce8b6f023c0d444d1823e0dd21d9c4d11fe5078e044883c8047008c1d941bb8376078a0cec11f1c4a194c150409389a23fc203dc5c91a4500ce1b38c6f18ca024c284803300f60d9c6378c6500660dec1be85cb13e5024e08c835d02e101ee1be896a806704641ae9153178600cc3cd8507196500ce31886470b6e0c1c329811912ee0d7401982a71c4a01ec29a819118de087410d80930c0e316c6158a37158a0f5c03b819d1e41181e08c8977043a0d7463786310ca600cc71285cb0871169623f8485185100ce1ae811918de04644bb805106ba454c5e18631060e181c019889907c2319421ccabd071228c2019c11912ee01441e88b7906ba454c5e186310c8e16dc10283070ca6181c2e58ac5113a00cc55b8c65185628dc23f807708721ce42d2832b18d1319608c835d22a62e1e2a1881c96f30d7408c9153178618c432385b712ee0c1c303800118a22de4028803307c22e1a5bcc35d0c62191c2db8c5116f21d3c5c3c5cb18952de608c86310ca6389451783891575181e182863086cb17841f1854106c90dd62a182b6804300bc01083750c0e1c325aecb6d07aa2d723e7cb790f9e2e1a622c0771e4130f62f08dca80cb01940358f388f132a143c48a5e95f3198c57c4c33a1e20a9a268d0c909a2431a5cbc53f03551cbe229872e8d0b1a145004a3986fa0de450947dd8fba3bba259c4b301e11c860e587209347027c059849e801b00344d18a388f9f1f3c5cb4c05a1e643ec3e84bf1a29a144a5f5c131140d2f96419893301fa258a5e6c8b1146e25ae1bd89fa90cf219c790491f8072030c0ab806088b3034c24f40cf92d6) (ReplayFast.packedGroup 6 0x5bc3d241ef843a21fa012c113004a07bc00f83370a4a458c18ac3e1060a04320f7c5cd02de0cf20bdc21d03c1044e0b785cd0b96044c3e1816f0b9a172c62c816f0b9a172c0bd4113822605be0b7831503dd13f62038efc862b0094171c53b0bbe196c6e841ef82de20440f7429381a20a4a009c0130629085e73790a683df05bc0f785cb09fa00843b58a310bd2379431741ef82de362c01285a9048e07bc8ea8a5083df05bc6c58e670c06091c42b860105da00941d685df0416085c139829301a202341718ae51c8208bc04b81ef161617d22d4c5a918be1e720b7c0250c3e05bc2ed800500ad193e1c4893882df187c6d8821d0c3e19ec327816e8abb07342ae464f8c3e36c4012858d01d6176c341860300420bcc3be8de314c5187e3c28e270b96193c2e58678804b0094408869b0c3e1e962e686cd8d9a0ddc1c08ac28d9b2b541bd8c1c8d371e9436680250d36087433d835b18fe144c0ff47a5804a187c3668021043a447c1ad83071b66163413c8aa5009e049445b83bf0b5e0b7c3bfc96907551a6e366861f004a08746e585e1092e19ec34d4735843a30f2366c61f0b9a0cf2341c623048a16ca30fc025102200946d8867b0932087423ec47d06f60df41bc89e688fb11f4544838713d111f61c4838513fd0d3658c8385154105ee4f983791739009601285cb0b9a33ec66a817b0f860b944f98b9d08fa1e0c4e9417b804a044e2e685cb15fe172c2e686cc804b00942e584eb09ee3332012c5cb0226177c0108735004a2f7c341861f0699009608985cb00421dfc67f8bff05d243cc3cb82c71b6e32fc3d2817b1a2e00923d2c7db100227aa3bfc5cb02261cd42ef87a50efe1efc30f82e921e61e5c3cf82c7118a36dc42347bf8bbe187c642477f80422f9c4b782e90efe43da3d2c1130b961cd43d288010bbe008457c82e90cfa1e5c3cf82c70f7e23146db87cd108f324c5c48c748f7f32141bf8a268f4b00845f382e910d61dfe3cb879f058e23146db8bf317122f7239ac7bf097a27cc0bd461f980a17a43bf41138b96044c38641fd86c2197439a811110fe193430f4113822600843d28f0e8227172c29885cb097a00840bd8aa70cf2044c513417b99fe1a0c4f5847d02f5044e08981fd12b9200632e821506c21fac2d8826a8fb7172c2e68d35097a1f6a3e6cb7b18091c36386914e8f4b389c1d147858b96453c2e5870d870221b2375caff0d9b0dec62c464f8c9e2a5a33cc379070a2af2327c37b02250fd60b383ba87cf171463043b1810e043a1a8c78517910c6e1ef877a847b012402681b0827b0f8418d40eb87c61dea010c23d01d6008409e88bf069717341a54337843a0cda11ec5cd06a1042e2a185e106ca3aac085823c86a3171455d80eb06f231821a5c5c517490d1e54c837b16710d061c28379157d0cf619e8a9b06f62cf219ec38515b5093e374824e866f007c16a884f0b1e1644086431b8b1a0fa4375430b93562eaa127c1071a1908f61378659003e0bdc32786490c860d1a075c67b004212642ed8b7501d505be24c887c81d700842ed80eb0cf6126445f8847047a1fa443e413d843a1c3209dc351073e04ec19e40eb8042176c075816f047a159409e423d9212007c1a58303043a44141d7831b0b1e04346b6413d8cf6008424c816f157603ac11e85c5027a3af482a81dd928e07640ee89c6847b176c00f834f05e61f343148de308e22f0a0b7c021097a19ec24c816f06aa21f42ed82e904320a4462f824e82df007c1818a3e827b171445d413990ea0a4a078c01f05ae0ebc1f487a481d72aec33d80210932176c32c813902de15941d889090cf208f418580f10696241c1a0825d1cfe04f40758335066e19541f382510b361ffa1f3c01f05c2124c34b40f1957600842ed89090cf208f433d8499027205bc1d8856501e2037c1fa821d07cd0fd601085db121219e411e80df07620fd41f3c76f068103c601085db0cf6126409c8abb02de0ec4078821d024e360c1a0c5c5125e26a44af86cd136908f600f88a281e300842ed8e6d0042176c1d783410272094c11e86510c9e0f9c33d849902de0ec43f48127100203c23b7cef51f46055c81c43f587ce037c3b743b187c60fd41d848a391321e941ef8d9087cf007c16b83df114505be75e813980422b441f383df003e176c484889902720d5433d8ac70a1a05ba568c67b0042176c563850d003e0bdc6d083550f4a04e40b74ac7803e09bc1f1836505ee164408344938926122c05b4abb917e00824ecc5df1ca9266e4cd832313b1211e23185dd091e211c0564ab386fe23fa52ccad106f6306245dc8bb148529061be8a4090db0dec60b47c18ee23b5c079812f02d100862e280208c5f31741bb8ca28043172c010886d15fa2e64420862e8b331f042cc491b86ee0e0455f48d786fe2ea245dc387169d22b6299869490db1fa446b48138a0e20e2401c4ab0a6a22b4070831885c7007c1718def016d1efe73385e91bca0e2c76247a7873e0eea3cac09f1b7d1bae32d86e91905026604c838307120df4559457587022aea090c6930aea1882086c12102190cee2a086eb06760aac1ee81068dd7150425686e9020e0f9415b44e78aba073418c44638bba22ea142c285092a200c2be434d8b9631f21a3c463054d014e02882508043235c3f4802100a6289c1a684eb068d))) (q (q (ReplayFast.packedGroup 6 0x2f5c65c8f5b044201dc578452599da1f9c2f68e69107912e61ae83bf116e073c16d82fb05660bac73290bb0bda206c54242fb8a4a182426f874e85b722dc1ae83bf039e2a046828ce91a9604b425284df0cd203cc73284b90e92121c17d82db1a650bae57484eb0b0100de0cc82eb09b6073c45b838b06ba0efc16280370c12211c52e8a850bda19a430c84810e6a2932423c1cf06ba0efc0bc881b844222c23f3ccd119da32dc2f6866909021862304c5250c1217245384609871604b407987e70b9212e467e8d370e8617b430447e7894a1d3e2e48cfc8a4b172466b403786ba0efc2b080cf017239a481e81f1107a14940a4811502c62f5c77c80371fd50e2612f8aec865729c41be8c5a85d7073c1fa42db86ba0efc110822396260dec636422186ba1d3c2f1822104460bac16d878085f70f6440d832b05f6081444d41cf9b12142c0e7419986ba06643f383890a1a334c4238d250bda172485d8d21061642cc39a8cba908f0e242868cd3090a42cc24b830b217617b439a85c91a6d0e262868cd31a96348c5408d0519d2153433490b90f2a4424859847f198e2114699822307122c4a422c3d91a9d20ce23f8cc6903716245d647e786ba1434669857487eb2a041be8c6c83330d74343819907e900de06181b71eb600dc0f243f586ba0fd41ae87db077e116410b47db816a46ea1fac3f5112117be0e9881b016a0eaa16dcda30e5e0b6a2bac0cf0fb504b613c812d104a0aa2173c57505cd171e1af86868aeb27cc2e344638b86273a157c1e316f20abc71d42ef86f211ea16ec2ef011a0b721efcbd306ee2efa1edc3db1639088e1118c8f04421d3c135811507bd06be61a805d01e606ba111c2210bca0c74111865111ed088e1108c8f063a214c3288222869b0d341bb8574815b1f9c5a4400794aa0d042ed831b015a118c5c48475000e17bc2a9879287bf0f7c632434d869a2b32350c6a10541208e1c0837f12711bc637888b3130d20560a18d8285df177c05082ef16d20a42400cbe5106626b23edc0b92175042e085837707022ad23e6cc8f0bc60ebc32887cc85630ac412147d78bb644123e6cdd511d916de0a2862b0336027c2db47c38cba38c239ccce30e711efe1bf8bd4842708741094791870e11ea350c6530d4111262838d1c83fb11240fe46638cc62b622d8c63f0b6106e601481b884271e440c18212896314dc25846e7805e1b9a18dc58f06350196033806486730ce45a847a5895a2ada3a9c36d02d9079e06181e6864f19c419341b9803622a2064c0c903710d0e4b08910867f066c45c417b95be0512019c35b02f600ca06fc2410686454c06f8753067d1be61ad858d043a3774292804f0df11e860cd8d3d0285171e2e3838906f628ca2e3cac106fa27da137c26f0702171a3cbc79707060ddc492479d8d46047c5e08e068f2f249c1be89728f23060c614477d8efa2b4c1bd8c1a8efb0e041bb8ac085cf306c1be8a44810b179404282e6852b0a5c3be82948f0b2de40f1877d85b209ca3a2c3d907ae264a085c10b15910fce1f98bcb07260ddc5db47218ca62adc35043b183060ec2350c305021a2114632469b872e208a341c53f16961caa33ecab313be23fa0d7c3d1035d10e621c837b22b519963328b708cf319e451a837b13f119e61be8389158519961bb8a408c3f17b446c460186ce2072109c11f0f2238941128212847b08f41e9c28911c50b3e0a1819b095e0b3a0e7c361116e0f4c0e78e868be30b943c145c58bda34b22d4c01f0c8a168e6da86e882ab3f7c0aa8eee8a0734ac64344f796fa0dfc64244eb88e2182a235c0870fad082e00d820b1cb110de3a285f088432d1c1bb8b3087cf246c52c43b985e6095c12a80c1057a0ee2096c721039604b415043b1823e20521a6c37b18290d2e54f8870868f0d341bd8379150d0cf61a3821b041a0cf21a3c26b04f2046c632433d92ee319415043378142027c05183ab193d0b5e2ce87a11d5a2a2a137c26f1595071e23581c684df0dec607410b86f63032078c38711110096012810b0cf607c40788021003e17342e28c0104de178c108896b1c1644141b086510b1e0f444ed89750a0643cc079810d0f2e366c66e426f821600942e685c5160e0dec1f3410b804a03c4137801f02160b5c2ed821d11da346c3288dd485af172c01285c501e209bc57d837b18a909be01082618fd60854174826104a1042e012810b01e2087468d865122c60262085c5c50b96350c53640f1804a19ec2e585c501e20d2c5cc84990b9617145cc83410b8a2342078c5c50b9a172c19b802500420cf46948c011a7219941a3810b198210841d885e3043209bc16b80f107a21b9c688840f0cfa0dfc3cb8ca70b4610dc350442189d634021d8c5cd0b8a00946fd410b87c6042a1a3c0250b8a17346aa833d804a0cf42e285cb0cf612641a3433d867a00941d8413982720a4219bc33d004a172c2e685c5066e34a45d28cdd0bc6086470584f705ae16141e8802118020bf43328cdd0842129468043b18bbe2dd42e285cb1a750cde19e85df0b8a172c01283370b522e64174821903c60ec414b45a98cf612642e285cb004a0d1e1bc8c54866f009419b833d0683177c5ba433d804a17141a08346866f17142e58d3e85270a4c72f421384261ba20b7c5e50e25044e577838914b500960898811004a) (ReplayFast.packedGroup 6 0x1fac0198025078a06741d18627069207bc277855707b242f21a4c0270066048c039833d004a0f140ce8627064617741d18517013a39cc6be4323804e01cc19e841b005e11d43058969057e0c8c5518d7c86470e942238bc8824700cc013812314ce1a1c8a684db0c8e1d2c13582a1040a03cc08f810a85bb14e4721831908ee1572104c76b07e610dc04c84a50b0e166425d41e198a6326c1c68bf68247009c0f081230eaa1944329811103de08241e7801f06790b66375869484df125c1d8803684132e1c1f541e1804e14540f0879d093207b61f5818283c314542924123804e048c0f08111122907860138123022205c40138073067a0f140ce850c82171c34137877d0646042a04cc0990691048e0138073067a048c1e281828247009c039833d078a06742874099910a0e5c5dc8c10808333ac3698ce6806f1004091402781321d2c3288e0b01321d2c323914d0132009c3a5864d0a7a026401b821503c200cc1d183eb0aea00942b2874b060a08542588149061e095c831827505b22f5c1398f5d210e01040f6820908461ae43838efa822f0094313402781321d2c16e8033006e12c41828027042a07841d18575004a14346698555022e434a2bac76b0b96189a16ec037013208540f0874b060a00cc1d184b1004a0b7431383eb092e15d42b2c5650d42335a2bad0bf19761b0c81f4557804a0d6a258c21b121d0ac612b82b104a5009e2ba84b1004e29a20e7d0c12116155c2b281cf0d430f541ec8cbc8acb0f5c1ec8cb689df1594576415582aa426a239c09d2135066e6748d231a0a1dc46a5410d821a1a8201bc033074600dc2398099042a31bc480819b09de1d6c84d44ef89de0a0a2e8c02517991686866908b0ba243522b2c37b1861156e86083ff1e0111ce01b80990e96191c5f844598b7e266c4d444198d1222b2167c627019e427a086c5cd0b96274a01bc033006e043416784ef0f2d043604c810d006d0b364c7837713050436019850518de066c1d180250c4e203c3cb40a58b4215fc23983ce806f00cc01b87e3021a21ec53080a9014a156c166880f1aea2c34447897f11490b363e4837d0f790436530806d00de360c1418a170f7900de019802501321d2c3238037021a09a422c410d8a1e00de04c874b042a194c3238d9f060a31bc0868419006e1ff416682690ca61ff424b8564859b0b344014419813231bc3a58305021a131453f874b042a194c6cf86510832095a22cc09d0746426c723888c862b19cc28a40378ca2194c18a80368833125c20c84588b8f18140a14565805e050c173851509de1ff42b245c583ba263204cc033013116866ed83ce8aeb12c429b8869113113462f585c48873379c198441988320f3a08bcb451102045c2a48d0886bf318c1bd8b0886b72c041bd8c5a86731f747ef42c39602172458942c1877a025c16091c480ff06d40db8e5b00fd09e62c1857d01a61c24237849a83071ffc58a8d6a8237125c1f58122806f0aac34982c2806700cc8ab80371c4e1344019811b06720d7c0c1850f07760efc159914d0c820eac072823d83a616820c1c1830872067208dc03700660d7c1ad811b077e14fc13c823d0e55046e0199157006e046c019835b06be0eec1df82b30a7e15d41e991ef035915d61af83bb077e09ac32680e511de371c5e4435b806e00cc19c835f09a2143c363819c8067134401b835b006614fc1df83bb0672144c08f8a0b117900ce28680330a2913462e384d1006e1be41ad857503fe0b9c12e8697089635f237cc0371c4e0d6c0ff852487631bac1d883ea8aeb04446d344d1806e134419c875b0ffd048e09185748dd7150c2a283ea8673044419c45658aaa15944e290e88acb15944e48481132d1b1e8a686870c8e131415046a193c617244ea40379c4e009401b456588fe12144ce42e78aca0c0a01bc3ad006e0b9a2d5d06b0b5642b2304cef107fe37022bad0dd080a3c221aec04f07e10ce61ae83390775155e67283d51989149624b8696824b00bc00e812489d71c5c24485e6890f260c1bd894885830b043bf433985420ce40b441e58186079203bc46f0af900de01b807706b6121c10b44b98972172467e8d0f0a9e34da25ccd051a32153c6a54487877e0b7c27590ad019e20bc2d9824504d510e626283dd0d410c0e18184ff09ca26da181c9cb09da33e217dd0b7215e174484142db87c6125a12fc7ff0d2e044e24b844b0e2501de03b84130172455c209835f00661e8412f407793e6044c70e89f306be455c8bd80330f4201dc499837d1301088632883ce80ef01dc06fc1311fc501de5e28557155900de01b807709b6171c3ad407786b6088403b85130aea1be416d83030cee037a16dc7a11fce172467e89d502622ff2110c0770a260d6c67489e3150203dc7d188ab13e62c4c63682711abd01de110807684bf42b47f185eb0bda340c4ee81311805088653389f30b9210e20e7cc2f04be2baa03bc0770826299c0cccd010b7e33ea03bd15706be1e840cc8077144604c42098a830172315c53b4077a2ae01dc0cc8c430e92121c1af8a67229a27cc323826b040a1b1c37541998826299c096c9db0b7e274a03bcccf19d626b41af87a117c604c420980b90e0a3faa01bc199006e22dc1ae83bf05660bac0e7838b058a0b6c17d84b90a4a137c6848a5d0bda04b47348115107a)) (q (ReplayFast.packedGroup 6 0x5aa023c53f008d080e001847c83fb196420c41f383a206020f7c00305ad033617280cc83c30dec59941cf86f22ae20cec821152903c6078877283370e1c527419389a61c1a08ac54115ea1ba2082c105022a2262024c04907a5042636c8ec4804f06c401381aa800704241b187cb0005042601280330212000a0c4c75109b10426420810882bb355c6bc412384063e24766814d1f89045e4338f9682230914311408780560fc43ec40278096048a001c033004e0d8c01281090006021c45a82608007009c1b18033022e021c08880330746009c1b0865d03120ba42ef82e302ba0e54332879700060f6427c84c907d617fc86041898066009c1b1811e82bb000c3e14111810e009c1b18033004a189c08881090fd6096462f815d06ee2f1c62d8c710cd61b2c2f485b303350576019802706c600941b082cd0c4e2f6465a8c1f19320c046618c88821b0784270815c810f009c1b18033004a0c8c0198087043a009c1b1810d0f9a047a086c033004e0d8c0c9810d0b860622086c0250219064e043802706c620442e84189804a0e0c53c411f804a0422086c10d183d046e4a2838113190446656837718d104361be8a46814b067c0224087804e0d8c0f8802706c600cc32e8111021a029410a811f063a0e8c329864d0c8e19441828307004a0abc31383eb0b62021c640882f1ad211dc86487a30971021e043884b0b69029605281110a7e009c1b083630066197408f8d5b032600941d1862700060674106821b048e0c4c7018d5b102e39dc0a28189023605f42d9419d8006197418e87211c05064e019802706c6009431383a306c2144c3ad90c6823f0444013836106c600cc08f85130eb600941d18627218d04360888033004a1ce4013836106c60e8c313810c8223009401383630221055611d8250824b01d40a682a4823712e48644119946e0ddc5234111865617241fa410d8a261d6c2ad410b9a1227940988c0a814b009c1b183610a2a00cc013836106c60e8c05280250c4e000c173825e814b009c1b1803306c2197404e85170236097405281d7004a0d6c2e48222814b027428b810d074615d42ad8f01208602940ab8fac821305543f740ab92120ac2052c12506b900be413845a804f009c017865d022207f405284c90c8219348a682a1023e144c4b840a5805e009c32e81110232087410a81fd0b8e07cc10d820500660e8c0e7819d0d0e453447e81930c8a1904323864307d638c415080f302160294132833d079e03cc26d853f035a149c2bf861b101e432c22c89cf13a217e44eb40a5806600bc013853f0cba044408c821d042a07f4102821b03e6171c0e7819d11fa453432382a101e6042c08486411c620fac3218645041a0e8c05280ab06a20d32052c3eb014906761d180250339073e08c821d042a00bc013811103fa171c0f9803307460094432819d8c4e067408f8339090d048e09181b0823300cc1d18027005e14fc32e8111004a07f41358bbb0ca6193432380dd099220648a681190c4e06761f585130eb6073a088c111033a299c01983a321321dac2df8436833b044405c8033004a0e8c167410b87e61dac1ec810a83270f4c0c9808e8247023c04f83a4822300cc4328027004a189c088826b0e960a8408f878f0eaa171c091415586f60e0460f41238746144c0aa810c822300bc013853f0246044440e412390ca0c1c0a18033004a189c1d1880f059900de05a881e805f009c017833d0e6e00942a285390d46082448c88e7118623d46d288ce805f00dc017874b0fd616c4130402f8066009c01b81ef0932048c012862700620e8c138819d078a0f24017835b0b7e0d7a017c02f105e16bc3aa83150606050c0aa85a113c107be8a682090c8e37da0cec03104e200cc01283a3033a1f5c104862706b6334c28690c103de422a104c687229a082428741ef87b209a20cdce4b18e100de0918037004e00c4110819b042600cc1d181ef213d09a667283891861010602087050e51084e0198027006e00943138a67006208840cd8212844308543c242138ed610dc2dd86cc8337048c0138033004a0e8c43286270b6620bc135875505420914181851501e6047c84990d50c2a066a104c6470ea907be366877d0bd60f9a085c3f301320a0c2718208806f00cc1d18005004e00940918037021608841098a6703de189c06782dc8443009c00280370cba0d220c9c0a10d31042e32e882f0f1e1d2c2f382d8806f00dc091802700660674110874b04d60a84102821d01e609bc0c9810b04d2191432183ce8217136c085426f8b261cb4137419380660094067862707460884861874b0326088c2dd835a86931bac1f5811f18de380a110c65304410b7628b809d21a900de09183cd05ba1cb45338027078a067401880330cba00dc10a82b0806f125c1d185e7069a00dc20584db14a60d221a6d0bd07ee43121a4c76b07e61bf41ec837b070230841a686f518250b761e282dd004d0c8e658837718d90b760ce84970a1a00da137c50d04dd048e0138123000a332c16e886501710b7601983a30646001401381230a8a35f401289690c4e0d2422a802702460c8c2a28737067a06b401783c705ba0e921a4c02706921d5408886530ca2356c1e7833c8693009c0ce851108e50c8e091802706460d246fe864122990d260138073067a00c415d81230646) (ReplayFast.packedGroup 6 0x5c02b8cab004a15fc29d89af024e02a2082c5db06e231ac12640a99f7610147584091893200940488007003b000c00e80a90f22103c1c38b6281530e1c5c540918bb6001c1a680250006005c05489af0eb60242054c5db000e0d3406386590945024609385131f79007653e8a5f081e293200bc01d002e19042ed86430022024200bc01d002e024400285db0023196400885fe8123001432c801d0bb6014638b8216802f007432480070cb2194428380170e1e00742ed865900571c5c00940179b4219242ed86591c62014456b801d0a16001c012804b0b1e141c6b6801702d21ea41548118802f001c012804b0b1e00742838d6d003216142ed850b005618842f4801706aa0244046c19110e500ae00e86490bb6227200ec5db0056023432186810bb600ac0468057003a16342be8019003614ec29f8581091a001c05480251b5e0dd44fa8d6d02d605c41b383550f52051c14f80b10c1e090c3138d5d142e1e22054c21f0055023672283ae802f007400b801b044a041462083ae8057176c05482f7000e015c2be853b07da00ac142853f011a16041a6800311ba12f4095816b02e21ea400883550c4600940f48627142e13f453e8a5f149a103c86640a980ae15f4003853b0bb6043c2cd8182812329f452e8a1314be293430b8a2480af0f3c2ed80a900ae1264343877504c6092c1e640578bb602a41e78057012102a61d380a90abd02462ed80070cb20a940028623024209e202bc491000e0d042ed890907a60f3c0018db10af6098c45f8025003e0e9c0e88005040a015c095816d0eb61dbc0484205843e000c1b782ab04090f4e1e780030ebe2b5c24c821908f90f3e2b9841c879b0a94311417d82fa0e6c31243a789220e6c39140078f26123c2ed8007114e0e9c46684771456183a003c499000d0f2e3a9814f12420dfc49343c984da356436243c780062c821dbc0f701ea2c7a113c58d082625447058822843b229c4ae41af894e06ba018c031003a089a088c003043a2daa060c0c1057e04421d9c14912190ec62738554874f176c453847714ea23221cfc02506e9033620980d90eba02e4066439d8ce6144a14ac6590bc60e3410c8eab04221a54229829483bb07742e2420789be363a0adc38d02b501fe03f8206872b02242f1821104320a521c6c6491c150e263da916086eb318c1bc8374827f04fc63d437d869e1d821bac003174d0d9621d8559017e125c37183eb1496119421a424d88ea344c2068d910062007443b4093849a024a1b1c4ed22a90d862a686ab11b10c162628cf485e3138c26e895a85bf17242e18b98824b2d3c4af81df1721045e0928305022d020e82984051da100f61b382f305be0bc410b83bb03a600f4579808280db1bb403683a686bf14642aa408380de02a4041849c85a30b4448b435b8a7e241206cc3691b15005606c801486a3236c557434d90be2b7465241dd8292251c0ee81db19290bae1bb8ac2804f150c2ec8e0706ea12bc01342d99de63bdc28d8ec8854741241ff8ed084fb14c42df867c837f13742a684a50bad056e32c81be82a710f421f414f9cfe056c0a9814f02b23ae20a9c15b02a63aa2126c457076508e68178fdd02a23baa119c0a10e0506fe2f090fe829b3e4c76a814d1f990506567894315ed041e01282d880430084061834f049a041a061cd07069e06fc33b80c30ec209f4120839f073a455c8c386b10282230473a863f046608e417585b88473144c27589a0846711dc2dc41419a0e0e7c0a081bf04820d3c3b0860504a506fe8ab834f046506d60168019044d030e8ab834f0a2a0b9c0df839f0fd207c42d38677048208e41a79039036a41b477a83bf01860b946ac86b1210a117c15141b5836e06d47f380e7203906fe1a781bf11d607c2119c87903e106fe1a7824120da19dc11c85a7075a0c8484d8569076e08cc07382e51ab21c0480e81bf21090d2624281c0867b152c8a18c3486070c0c3708b3e849b086441f8c5f04990aae29d8507049e1ba41f082aa812302444a441079b260b62048c99f024e26bc0488c45126903ae083859101d50c6e333878a820f0c6c0838364867309fc83e432b8a960c72191c54d063b15ac3bb873c8627151c6e787ce861b089c26388ae860f29cc1838ba0861317cc698430781fa3362168c2d10bf900be0178496860b3c8443382811f350c0e1bb837916a90c0614e85f6855f27ec07a894883e7039c0f982ae856f0f645ac426584ca319c1f2811d056d0b7651c8b3f070e28da16cc2d9153a0dec59f42d9870a2392167c4f10cce0b362a68d4e857332c41bf8bae85130a2412942af8a6a0aba15accbb1066348a157c4ab0871065e0cb8b10809b013411342ad839a1c52043c017010d0a9605880b30c1d08e6016830904721c72146c0890a8a235414681ac854346541dd428d81c233d20f0c1e1152505863718a4b101904060b0810103550a2e28986dc84e308a42d9426f87061a12135c99907aa269a105c20b05750676745819c8053006c014426986da20a2132c4ad0ff909863d28cb284bf0a3414541f5800607d20e3c2ad038d07761d681dc84bb2bcc15a402980522182122c6690f8d088e0ca882c844306b40d880e11d2508761bc8c2c84370ae45e4421592420df44a74213861a0f2a106c53f0f0108260a68fca80ef01dc2c142058256)))) (q (q (q (ReplayFast.packedGroup 6 0x1f920f0cc4700062cea0e7c1cf03c102b600180ac839f0e140e7420780061aa20d8c4971fc9064613d828120b50486090827f050238da090ce0d04f6383a082c65b0cae144a075c43b1ad900460b286d1002103960b28e9480d718cc34f402b80560642034c0030039019e22a8bc9036203841824057804a015a031c0070241015e02b8003098620ec1bb883680af015c111803300ce01ac03480630d12133c72080c7100a03aa033c05704461d7c019850b09b6019c00280e50852005c3f686df01ee14cc44a884c81cb1d7c019850b09b6195c216841901ca1eec41587d481cb03ec44a83870ff5019e02b82230ebe141401987f71085018e21680e480af041410f822300061d7c26d8067040e089c02b87d30952152458887590bf64554112405780ae01ac033806321da148446f40638eb217ec1bc841300c6221c254854906c5015e033806b002e212425485491622015c3ac88350bf60d4c1b1822a840f081c113c84d06f2222a103c75f0a120dac10383790495081e11387590bf6212410388428497089c3ac85fb1106221c103c549040e08ae53a8062844f019c035873b21da231a082c8f30006046408242258826018a111c0030445087e001821f0447218c1bc889e843f000c32b821f0852294c418421f800610b432b8a530fe10876608837900062d1a10dc0030da90856548837b166105762ee91f2829b05740a642119aa20a5a104cb5b06f2308a102c2af153907fe70f86631a1107f6255839a83ef2a342be40119bc2004432a40a1814236a2084c143021200642db401d802e0de400e41f392460edc50e80fb13f907a614b821b051d07962258496838f29ec07e8ce0838b13a412241c18232043a0ddc003021d06de7fb8f0b02a2413a0cec5df10b5065e1bf810e817b121427280648077065c6f6401d800600744bd8191007602f41e1401d803a16fc4be401d800600740c8c025130506361bc897a830f0ba45c44171890a0c8a075c689071103a62a18264802303a4008407180e203aa014c02d005105b60128bae822b0454372409b81360cda0b5c36b0a1607fa095c21114620aec29441218422178c14a80c1083e3b1208cc3790151043e08280251729041636d8105172603640ce4105833a17245c78105172a20442e08b90820b06742e48b8f0db602f6172883f04323b4a05dc673085d02a605d8d930176000c59a810506d21d7c05e80a90a1d041660a800306fe2cd205dc02518a102a64bc80a901750306176829310ad02f661b8509022200cc59a836b22ae29d48a68bbd189a190c05e87430d5a36dc8928c4b03ee309205ecc37022212941cc858b189d02ee05e8bbd186e04c40a48a8d017502f661b8bbd026205243648c53186e150c05e8c3f0a9e0cfc7f440bd83e602ee7ef83bb021902a617f8979177a30dc098838b0db2309c38d8441070e044451785ef1fd2314c1d1854f187e12ac0c382a0814b029449e8a6c814b16fc2e18a6e80eb2b1403a8c3b130604c45e3408d86d2144a032c5ed06c1015e6ef8dc480570de4015405186f225f201dc017070a24ea015c003002f005c4b1802b0b9a2592015c01712c600ac2e4895c8057089c4af80170b86258a00bc01712ce00ec015895c8077001c01d4017802e01444a94017842a015c2b185dd002e21744f885551d19015e2a0848f004a2594282858280a301444ad802512ca14143af83c280a3259c23f802b12ba3594028849912ae253c122838f072e015c4a840518056257423f805112ca255c113836112be17e423d40518cc21284490864f13da152c0284057a2ae2532028c89312b100ee01d895512ae0bc42b1895b0a1e23143cf805122962592028c8c50f6623642f4826312be0b3c0e083d908f2087201dc95512ae0bc42b1895b12c600ec4ae84850b9a0c744b2822712bd00ee2e48962805700ac2df895e805700944b2801d88260f0a00bc02512c9001e2ed81fd000d00566c980c080230cbc0a14007803a00ac00b8057000e00ec3039121000600442be82850d0214fc3978675028602343af83ca8023176c0028051002a0042028c0050bb6007432c80510d0d00ee015801700ae001c00181290afa14fc29d8126802b001c015801d002e449c89080151b26050a00ac02b003a449c00386590c92190c340858f1ada176c00a8eaf080a1c5c7da40158ac2176c0038057002e00742c8858d0056166c321858f224e35b432c86490ca21c3c01a804b00ca000c890867b0b2e005401d80919da201860a58ec08077055c1044015802a3a8c7688ec11dbe067c0db80bd04ea09fc1e48ee6802b01ac30880bb00c20244052803b032a067c111870b1ed6104400a40a5814a3d2a00ac1b7123e00ec12d86b70d7a0654439819f1a2a10940c681cb1ebe00541c881e481233cb40cf891f0d4e3ffc37981ba80c302ec82b8fcb00d6119c0e2902b2342018414c86b70d7e345421580150b9e0c8411582432059019600e8643229a000c0159127000e196432486510e1e012c01a91210b1e35b42c68c6b002e015c30885610122012c39386f701ce46e40a18aab00ca0cd41528d8709e63efc7588fa91f8201540e340919e1a02448288fb3033e3d9a048d051008a3fe2015c01d0bb6196417b86490c8600ac340401d800e009402b80911956007400380030bb602443108629020a) (ReplayFast.packedGroup 6 0xa2e0128d04850f00945f44285804a30ea140c025170509e60128a8084bf00944fd425b804a2cfa125c025165108d60128b12845f009458b422d804a2fd2115c02518e108860128d0883d7009469241e9804a30aa0f1c0251589074e0128c6c8383009461841b7804a22820c0c025176505d60128c0682d700945424137804a2a72080c0251425031e0128c6900060bba062c00305e603141728385004a2c4c58785ed162d03160128bb3018a05b205bc025056a0a1204bcdcf00ad02161498294805f179404481e308ba0214174802e810312ac02b407f80162942036c31700ad019e0c0805680b31d7c2ee86930d162bcc0b5806707760efc11e801305661222005c06d0d160b941488c5f04ea0eb404b822d045e016414e81eb00fe0ef458591c5045617d4005406d8be205e4227868d0d121a2c13a83ad04420ed4123810100fe02040448287012e04dc8ec91c5161601b474680b70c2205d41258467018d02de09b83ad15ce117c115408784f20df417283bd0fb60df417283bd22ce070417283bd06fa1d8404380b701ba224c2ef817523e2105c02b81d30c6902de3b0836906fa009413f853f010e000c17283bd15e6096c1eb82c115ce126c0d88cab047a02dc2af82bd036e097c39541b7810e1b9c00185f10dba0c143b08369004a09fc034853f05ca0ef408081b705320de45c641c18ec217c429f82e5077a0da41be8003010e00941f58565046a087c0e081e901020a0424d828a850314fc1b4851300ed057e07b8c4309c6057a000c02d000109fe62d837900062e7a0e0c1c11209084e02b868903ad003e00782128447003c6194153801e054a10fc00f1ae1082600785fe840f003c4ec40dd801e03720fdc00f1c7507d6007880683db003c51e41d7801e075a071c00f01c507860078e3083a3003c0fd41cf801e1c220e0c00f0dad06ce00786b28363003c34a419f801e19520c9c6710651059e7f9904502a23c0a090c32d0811044600181c0820b2e0c07a8a5c81ab14dc02b40cd8932080a056c00f120607d2033c00f00ce38c2053c98503a22622043c00f000a075a02bc05701aa02b202bc057020a04440a480a70ebe059c2878543067e03340438bed19de04c409084811b92342a090c167019a109c05383691b9206c2043c20702ce15540668427014e11fc09080870a9a0da46e484972169021e05380870826170c0644121814e04842098dc9019216ec6794121814e081c0b38555020a15342df812108262fba090c057020a04440a480a70ebe059c2878543067e3242088c167019a029c3af84db0326048442c8725022233241c5847f048a081a090c0cd02ce109c053875f09b6104c4df85bf137a0484103419382ce029c3af84b50a1e029c1b580cd02ce109c0c986110902125c8534193814e372410f4167814e37240538057020a14fc1b483bb054208f402dc05b22b903360b38057014e15140c980cd0a45064e01981ce82fb2144320915c82cf00cc1044121814e00544dd89b1138626542418065138104166c980a681ab0dfc11140c58bda11ea053c02503c1021e678801519e5015e001805706f21f1202bca2d070e2cca02ac003174100fe0128564801f015c0078d6707fa100c01f8055091e3a1202bcf11001f003c0b38d6e801f196432d800f0241015632c865b07d639e2007c1050cae196c00789131cf20fe474285770a19003e213810504fe196432b865b0cba3a24728800f0aee113428b8d8d0292064c13a8281014e3852007c65b0cae143401f827f0d1e189432d86590d22021c0828dff001e3a041e2844506ba1bbc06a8d8d1b5a3854376819f0555003e0828dff0ac23a1401f827f0d1e394406286590cb6109c02a861108161184887896d0e821cfc1e0800f00ae1054735851903a605f2082c03f0cb2195c32d829f020a059c48983eb091e334c74441058d22195c32d810502cf0a7c32b865b0a1a00fc32c865b091e04861f582a4820b35bc2be8cd2807f359c01f84051d0900fe01f82a904fe094409081b302ce113408241b387f60ffc6b741679ac6101c73e41218cb200fc32d81ec820b1a3c13f82970cb2195c0128133020900fe01f82a4820b0484161403f8cb2196c1f5844d084e0aa413f865704ae09440f8823f003e04140a481671b1a14342b08489036636b401f8dfe824309fc0908d851af609dc6c042ab84fe39447358dff068a3632154ce5d048e18dc31d85b50cae00941ba80b90a0109fe6b382a50cb2196c1f5842704fe195c20284071d123a14289844d0292064c6c6427f8cb2196c32e827504fe00c437782a484ff09d413f829f1b1a1b04152429f89f63a1213fc27f04ea0a7c152ce7907fe359a14fc65b0372356213fce1504fe38fa14ccc7118da17b46344293852617e42f58d34852b349c2688d2885270c24697402180060082142c497216d030e78c80c284f30e3410642658a920d2212dcb6306f230aa01ec03d0f0504ae7898d771ffd005600a82f3025507be0a48305102900562ed886f002a0da4095401584aa005412b412b825607ba105c499068104e610581388193000c0648b7e80c30534041840500c23aba126c2d7072a18e2064c3791871015e02b80c88497015c169422b80ae45ca0b4cd8302d200aa0aec7930dda0572113c4851c6908961eb82b68447000c3fc421f8006)) (q (ReplayFast.packedGroup 6 0x386c0898027000e19cc70d868119be130456e804b04f60ab4029404b800e007c025804f15c2011c525404f800e009c33980051c36013a036c2391eaa40bc2218f9c8097009c00386731c360d7c56e86350096013e42e8de28097009c00386731c360d7c56e863514ea000c00c801f008e0fbc11181210365011e2258a0f092500660138d93004e001c3398e1b07ca125c66f8de3009e1c5456e80530d02142426d80030096006423c8413008e08a403682ab155501b6570887300da24c4495892d19ee24a2036c06d1406281c50a89fd0a3a11ea036c22100da287c50d8cf7144101b617e81930e3e14ac1c38dc5101229aa013c02700da01d41f4804f0096009400185c902da1cac13c4075800601ec00388bf00f6001c40886c107c201b400f807501a601fc44c8683054901fe107815480eb009c03d83e315be001400388110d820f84036801f017e126c23784710b5216cc0e18053047604cc44c824f027a00ac341818f0e8e131415b8249048e01d43188379026d01ee01285c9004e000c0b68235004e01b4001816d04fa0aa2036c06d004e125c22683e508760b6c012807b0b92001c23c828b0b52139403f828b0a8203343ef8550819b000c13c816c80ff09bc1d8805280db001c23885b3048202cc01382db004a01b4015807f098a1b3c2e4817505820a2a03fc00708e216cc03f8027000e079424b823b07ca045203fc51500db01b400384710b66009c262807e80db11bc01382db004a01b4097862b00ce000c06684db0b9201ec0ba828b02da0bf433885490952031c11884d6819b001c23885b3004e01fa036c00708e216cc013806d00ff007c24b823b067501b60038471105e16cc237846d004e0b6c012801f097e13042e4807b092e01b40ba828b000608ec13086710a9212a40b680c702e6147c17e85892269009e0138003024a0a92029c26f00d9011e2d9861d00a5009e023802708d6047a013c46b009604741f284bd0e5614540134047803e069c2a18003000e033411f824104761ba40cc85ad02060f141ee80c700fe1b04186826d052a0bcc25e81090056026c0238de3062a0b9c1d586310b420abc1174047808e47bc1de4199800e033411d8241047e000c00f810302f700140f64103834e0fbc44c8c67091e113424981030a2903362a180070b6611c4301861b23ba06c201bc4cb0861001e01b800702f60b6c10580cd02f504960608290823713941b0409389d2049201bc037002a0b3c190800708f2000c13482d30126046c25980168237046c5a68ba1021e35945be812587262a3c09883270f5d046e27b862f11d204c417e83210ed63aea049c5bf0192001404982bd1951024e58184e50a9a024c0ee856f0ec643e42bc82bb070e290a049c54d0642294421b91fb0f6614bc2b7812505fa330c08d4037800e125c2a081e500b6001c24b854113460b6c167832105860b4416e803705c61c54133809303310b8e16782c3000e0b6c405866b092e15041b289a308f2136c25f85090e2a066403684a90a9e28ec70889c885bb0b0c00382db05a20b3c1c9880a85a3329c2df8ca0806f0ea401b849e859f0b0c00382d11b260b6c1678bfa85a3364c16882d386d20ee2168c01507be0b3e2df82c31b2630040018b251b921efa161c2c30c22001c2e185c9092e0f8c6c98bf88587184400383210b8617244d1849707c60b0c2628509139e051469680031732032417e8d1f0a9a330c38a8d6107260da464e42c38b92170c0018b990ebe2bf215ec00311ad0aee0018b4e84fb021c13cc38704f1001e15d89a50576386c320863d000614ec15e80070e6209f215ec2bb0c7a23f400186071c3619d40de8505224e0af406482c3059e0dfc00b42cf819213b47fe8131180217245fc8e0b07022aa2161c98d17aa0b0627681311ff90af615d863d0006170c6a642bb873e170c15cc00302dd08d61c2823482f70e7c2df8024827b001c1f1813d02f50ade85484071de10a4e289839d229908861bf821c83d70a4c0f5854904410ace05e82a4831f14640c742ab8a320e9202bc33100ad0a3e18f805684f70c6402b42778aa6015a13ac53900ad09be29a805684b714cc02b42518d12015a0fcc37f04dd03ae1e280ea808f021c023416f82de0aca0d3c0150931036606c803e80eb0a3c03a40bd817a05bc0b640bd83020a7c1558087021e02f406341a589ba0d820c8c37b04b503a628a80e8817b02f4140409d813a06447a882771ead06460c883388347424480c851b212905be1558139807e041a04ed05b1e9609ec82f406380060aaa01fc5df007e021c17688571cce2e2424a8138807f03041768063075a177c0b7802b0a2e02740fc81950016075c0d8803f07d609440d381a503450946176909710f20eb413a8ab11eca091c784907300be0c020fcc03302de030404e8517052e049c7db40c185c603020b7c3671b15030676280c102de0bb412881f9083d05be76287330183177c060800502dd09fe1bc822a80ff01fc155424587260912012c02504fd0a660128298820b009408242b5804a39c2102c025040907fe01281fe856700944694075804a01d2157c02506a10aae01283028553009415c42a5804a0b4214fc02505b90a7601282b482170094085407b804a01ea14bc025135d033e01280ce852b00944784293804a27ba148c0250f31) (ReplayFast.packedGroup 6 0x1d7c26d8003002a0e340ad8b8114222e945d88523021e19b42a680d506221d442fd82c70eae1d9c01d87e08103002c101805b000600cc5028b6716da00541c6815b16e6148c08780d5090a2cbc03a407980164574321877a800f001c005407780062ec42e18ba880b7002c6e4805a80e7002c00cc03300321d7a003c7b7000d016e005800300b6005c1b580718016000c2df85c914ea2e9202dc00b00661d7c0a480198032143a019c00b06d21d8402d803308f901be09685c908c501ae01681b50561019e645805280c706f46f082a680b7002c1b4805a80bf10141fb8f0680b7016c53f800b0a8605e48ab863d00be31240e782331bc62f3a02fc00b22ae18f44d182a080b7002c2a1805b00160da4005863d22ae29d41dc81e5042d01665c08b531762024c593404794ea002a010c02113722732010c54f004100fe85e8efd07fa431a01ac3ff1de1009e02f8026804b121419540218a9626ca00fc18300021a5a005c06300b2000c01080470042000c00583790301002e010801f03d6002c0ff806f00060de4087824b00ee139426a402180de074c054828504561214010401f8006041c0378003017a0a7c1bc801f01520a1411585a500430a6408d401f806a09bc2f28af5011201ac17282108017000c00f80bd007e002c00f868b0be20082005c06f00160a741a7800b004a19dc037803500e209441378081092e019c0298079076211dc06381fb05f5019e01a802500160d3c03880870cee01cc047824102761ee404a8d7300cd0256040826f0fea062c153816106e5023e0388251004101c61a7806f0016125c0384087917e0092038c1eb06be42d2005c025117e00d4037854115ea007c001829f0016030a037c003027100960018035004a030408340258006041c06780b900e20164063839f006a00942a381eb00ce094403780210b1600d40f5854700a6102c2e984cd0f62019c0738087112e0ad41cb8175045a187c143408782164002012c003017a09fc00180cf073e031c2c588fb0f5a1de42ea8259107e00942dd816e80e3021c0f880710069021e02c80cf01720d9c05b40538102014a03cc0b122a100d6001810700f20c3c14f82b900c600d40438379015208ac0e08095072a2044047839f0be606941424095804a172415c409187aa448a047c0a9090607a2046c4f1027d01fe8a09122806f00dc3a4407d87aa13c402e407ba156406c28d90a480af096c13b805680f3000c05e404b8be2012a03bc10f090a05b203ac4e50aa101b613a81b080d73c640744059803217c400f404f9bc2015a025c003000e021c14f40198006001c00c800700060a7a023c379050100fe1bc81b6806b0e141bc81e280571d1413540079b920da4003853f15e60efc1dd81790362008411e88ca804f40dc0228fe2800f18f41b48003000e00260938fa0800f0024003802706d2104c3db800309e621e42e18800804f001c0048003052e17c4152401180d61aba004c00501e61cac29f80090afe03440438af3032a0eb42b081e108a2023c01a8011069e1e9c01083bf04ba05246c480c5207a079c77c401181e614fc00481ab000e180400881cb232a02343b440118a7e03cc30080090ed2001c04683ba801303cc003803d004e00441dd83bd06d2144c0044027807a2bcc0028020802303cc29f81ab23e2004200fc003020d004607981e10022000c00cc087020d004600180870e560da43af8ee300b215dc100801280131cac36e853f0356073403b80d115e60022003c0f30a7618f4008803f003e001c39581ab003215fc360859f0c9639340e781cb0779006600880f3003e001c31e80190a7606ac579872b007e03bc15382f3069e0ef404d815d0401007e00f8984800f004431e8006802303cc00880190c7a000c0158985004d00ae079863d0022006400f8003004f0acc1c287610409007e4098d0d014e07f200cc63d0a7611240d580e702d10046001863d01e614ec1b380190afe0d3c00880e71bc2051403382a7013e02cc02781f5020d004600c863d01e60d9c0158003003e167c0408027002204aa013c59f0a7615fc325872b0e2206ac2288adf1c99007e29d80190afe18f40134011820a153c008401986ce00641a78a8c803303cc1b3863d005600642bb814d080a024200cc53b0b0615f4571814e800f00ac019801901ea001a00cc63d007e064409b4007806618f4080863d007e001a008c18101ea05aa003c38504bd000600380270ce6386c000801505b500060138d93004e012c00c80750a86001c339801f002202d405180b308e21cb4324813514ae00042098427089a122c2ca88d505f2011a008c04b0032150c003801f002204d452b8001089a0252023cdf1028a150c06b8e1b07420c2c25a80ad013a1bf4036804705d62b52023c5c90c2a05048234011804e012c00c80751be2150c00386731c3611e400f85af0b6a17a415f807b0006104c03f914d02f61844340861d048e226456e827307620fbc26d84c511aa00140298427089a011c008818500f202744a0894b06c224fa03cc3a3022e1bf40d18fa700fa43240ca831301f2146c8448f61053601e203ed015202e3ccc14d807c80ff02fc002807f033d02fe1ee849680ff150c44c80ed01c6000422681a880f700140e84075800e009c339801f0b45013e56e86348097001401380070ce6))) (q (q (ReplayFast.packedGroup 6 0x3a92026c275043d010e0218018808b2f8407d8b248087000c15b807b0086005c0c68003056e01ec0218017008e16fc028404380060adc03d8d830d4a1822017c02f06fe010c00185bf1741010e0178047057900be01780c6807b0de4036402f808e0adc26d8003005e021c03f80ad010a02ec17e858700f600641ec8de88073129415b84db0006161c1ec85bb224602dc1cc8742805f037c043402b81a602f2013c0f901e90056044828d120a00ba004c2b701c601e400180090ac23f8c00a80171de200e481b804501fa006200ac003056e01e400a86fa8013000c15b807901c6002400ac04100560adc0718027002a3e840ca856102063bbc7ef80432065005615b80e3000604a400a86a4804f0adc01582170aee065403c85610006360c0f780eb01c2025c01382d88057047c15b80050a7e01e40718003012a29fc321803d00de00ac6c1874d009a0ac2037c77b0f0e0b52015c2b701c6428453f807900de123c015406f856e038c037403d856e14fc03c80e3043e08340eb90a100560adc03c80b9007a247208fc2b700f2038c149409f813e1214067411d821e12145d2406580ca2d040564029841e00a202cc0030225001e00380588237001c15d4015800e0932005c01500150436003810c8133001c04c4117800e1bc208ac0070c71044e00382d68217001c281400d800e0032084cd930015041e003876a820b001c21b4103800e0a0a080c0070b3903fe00387f281f3001c49b40f5800e2382078c343001503be0038c788197001c06540ed800e0752074c2630015038e285800a81b71a0400540d98cfe002a06bc673001503560038c7681a3001c50c40cf800e3252066c0071491031e003821c818b001c63940c3800e2d0a060c007194102fe0038c92817b001c17c40bb800e264205bc00716a502d60038b4c815b001c5ab40a9800e325a053c0071319028e0038c9c813f001c653409d800e2c6a04dc00717a502568a6800a811f001c5e84087800e2f6a042c007194502060038cae80ff001c654407b8a12002a03cc505001501de0038a2880eb001c5da4073800e2cb2036c007182d019e00582490175016e1b6800a80af001c02b80030032019c6f9805b00da087202dc0031be6015c02d801900ce0e4c590806d8a9a15ac3b385fb1d49019e00590a709ea01b202dc00b00e6019c02d8003214e3eac7f7806d02964102039c073032a019c02d800300ae158403a8065214e3eac82090d100ee433c0ac8eff007218ac810835f01b603fc0bf407782ca2a3203ad0a70a8e152c13a8065009e0722039c00b214e0db400380030032016c02b801700e628040ed80f71f2501ce003800303f1019e1c5800300ae019c00b81c500e3001c21040678016001c85383590745016e005800700b6015c03884ff0016429c1ab800300e2052409380f300ae429c039827500ca433c027806680e70cf400c40718016000c853806d86da005a02bc00300ae043a032c007174638e202bc00700160194853835700ae2e6c58d40658016001c853805707260d5c71c405780ca015a027c00b06ae0db40728a8d009d015e00590a706da005c00c84f906ae049c02b90cf1f860ccc036900280af002c853836d024e005c02b8333029901b600b80f717d607ca02bc00b214e0db40938017003213e41ab8fab01ee07cc50381311fde004407281451bc2153c02b40658016429c1b6801706ae01946558a8d00cf3fbc82081511dfd0196005800700b7429c1ab83a28083001c1d1403d810a0f64020403b8f96002a019c0b3014602d42378066804b002c28288388033086c003c00b06d2002c00c88790ec2001c01e8678800f016c01983d907aa0f440038761007612140128049077e0eec162838b0c321f042f980c8804b009447c803d004a01e40cd40338ec200cc001803d01e1016e0198761000600f4078800b000e1d8443c803d0ebe136c8a6865f00b6019452d82cd1505019601d803d004a170c485405b870e0092003c03d000e1aec01240498cce19a4064403d80ca0efc01e805b009201b424b821680db002c00180330f6e0d6a02dc00b0066104c02d9157056200a60dc802880b7019401e8007092e00cc1f58a7e807b002c00c803d0776016c0e58545035a01c42a2825100da111c14740718a8a0eec02d81cb035a01c42238005036101c61dd805b039600f403d405b8542455c00540258016000c2098065004a03242e18b80804b002c001802500ca104c02d8b610b862d7a032cdc90015016e005800300e61edc087805b082600cc3af84db00ca2dcc5d2866d1a9e15345d84065801601cc3db8003021e11fc032800b082601da032c00b000601cc3db810f00b6104c019875f09b61534191856b00fe2dba02dc00b0826000c03987b7021e00cc012875f09b6016c00a822708f601941ea8b6f16e60c8c5bb40658016000c08780250ebe136c5b0806516c9016e01280030066012e1128b5c804b002c0018025009605f420982de8097002c039836b0006009425e817d00e22e7201dc41300150096005841300161d7c26d80030406020401d804b071a056c291810f01aa016c5c280250191016e00584850ebe136c001826500ea28340bb8b388097002c01d820300b61d7c26d800316fa2e645d081710096043a01dc20300b6000c01d80d9173900ee00580810406) (ReplayFast.packedGroup 6 0x400d80170212003400c800b16562e1450a81d902bd002e006898b000204246f98007030e00640058025146217a400d80170f361d0c87c80650d390046000800d0036005c08781df021237cc00883c716ce0e4c27a878b0a96094403740118002003400d8017021e04240498b1f037e0e042f48a31150d003608980070002006400d80170022043c27a800d146202b42f48361018d00762a58dcc80230004084809d0036005c00c80ad000e061c06380ef018602443a187190d3601ca007c00b000d003623c819d000d0026128804c800f006c03480030002001c006801c800f009c07f800f001204c4003802102920c8400e80110a9e096c00f80411f92055c75f40098002001c0a4801d01e62e045b380f7140e170c00480e7172d002606480c70b922df4408800902460b2c5484021800213e42768b66800f00041d9810f003a001c0ef8019015a00a4063400780020ecc087800f000e12142e485710ec643e401085c302362ea401187d08043043c24285710ec643e4010802f00a9008633581a108f5001e1908006801f00740108109001d00a676b814b0f19003e000810f01e605245938b2b013a07cc58f81df09ea0e04543800f0f1615b418d862d0eca01141638811096e23541ed8b22801f0004087854b04ea1214007805680430084015802902122c82015c109165500a6000802902122c7a014c47b0cd200a40d08109164d00a6271801d01ee05243d682c7005200ac0848b27163a14b442a8251041a2c8a015c091140500a600087ad005204240f940298eae0b1c0d78212803b000400e8109000611ec03280ff1be600a45938b1f164238040d04029800200640018109003a11ec03280ff1be600a40988c090e8643e438c869d064a17a413886fe8053000c00e8070804f042403240238c2a184c01140258002012a00ec37f003a04241bc8074804304241a3401f805a07da00ec00106fe006406381310ce21294271801388820622007c001002a125a006c0fb00310006084801300020074009801f00f600a402082a3001a040c86480250ac200840078026801b007c00982a3003a01ec01480250ac201040ef81db018e00340158543001e00c42a48166805701dc0668a0901a10036006801d013200942b0801f0052004c007854900f6150c018812b0205003e00182510066014c00780f100850076012856100260d7c128879522122b9472b4013803e00ac03d8a8d0006004c2628061003900ae001802b0a860452015c01f00f6009401a81030106004c0ed84c5001a018401581aa806b00940208083218a159c8644025806a0434012807901b619140008468806b00d4088800100f2010401f4035804a06ec01281188047077c01187aa8013019c004403180c60022016c04f001100ae072800880530364004401b80b6002601d80290b7e00a400d8009056e00ac0b180471f4201ec0018ba919c2071c1ec802d214100a600d802900120adc01581631f4201ec0058003060e00b46de8ef0803700a415b802b01c60024005812f09b600c400d805100722f9c5f9803500910146018801b0052025432f82b70056038c00584db018e01fc05f4039856e00ac0718003032e0e4c018801b001200a4005812f00063b5c6a04031856e00ac03d8018805b002415b802b02c618ac0d4802900f6011c0058003015e0fac15888d50865006e1ec8009056e00ac315816301c6000c028810f0062006c12a8253104a21cc35a401b806200a415b80090056058c07180470016000c016862b05d20bd417082430b7e006c532808b10e500c60148009056e00ac315816301c601ec023800b035200c401c82e10486032c057805e8063002415b802b02c618ac0d4802901c601ec005800304aa094c02c82e10062032c377805f821a42f2028c3d900120adc023812f09b601242df80c8807300a4023800b00061a6412b8237057e28c4219402d8d32095c05882bf028e28c40da402b8052011c0058009000605140a1806b01620ba434c402980520adc02880e3042e028424b802d0bc2095401c802a805b002415b805101c6085c4d18147092e0284023802902c618ac001825504a601ac07688d510e60292014c047056e002402880e30052051c01682430142085a014c2b701c601ec05889a30486429c01480af00bd0166144825480a300240a1802d028a02cc05886d9012a035c121860d0b56041484c40498cd212942a68d468073086401c404382a6125a01cc0470155002600480390432016201cc00900720ebc32180948073002400185e3022500be408834a8013000c0238051001203242e1810a8013002401780510086011c02480030072065c01c82b709b6153403681711a9e3a941ec852b17f61ecc547406d856e136c0368d2917f21214122406d856e136c00183d90eda0dfc08e4039856e136c01c806d013e028c1ec876c80db15340b88845018100e606780bf0072023a028c043008e00bc15b80490012136c02880c700da01fc06780bf011e161c1ec8dea80ff153416683d91d4a14ac3d9810723f501b615b84db0006043c05a854d1089014604a86410086011c01780490012000c02883d906fe043c03683c707260234037c2150706087c13a8a0680db0adc26d82cc80a3000c7028043008e00bc15b80490012136c001837f021e2df42a68a8f0592)) (q (ReplayFast.packedGroup 3 0x1423e80010bbe002c00d82e9022e049c7d88dab04110016005800501ba0402006c0010032003426d84f901d2006c0534009800e002423c819d02250026000801100320f64006800b0026033c06280e909b602a408983870b7a002401b805c80270004008801907b2004c0008019002e0352009c0110226002c1c3800100320f640098009019a005e6e980c68027000400c84f100fa1d242658431003a0202008c03d001500362df8001001e004400684f909da3332008c00b001e006c0c6400d80020064005800d06fe031c33784a50262004a006c109001e16fc04d837f001703fc0058011000d002e0898007040e) (ReplayFast.packedGroup 1 0x3001e002c1bf8115000e00140898001003615140c38014800b0024003800107d6004400c83d9001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28361 : (runProg 6 (evenMask 217) (s28361,get4 s28361 0) p28361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h35 h36 h52 h64 h68 h80 h84 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s28361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4098,(R (R Z7277 u35 35) u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z4939,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5500,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2857,(R (R (R Z6324 u35 35) u80 80) u99 99),Z2857,Z2857⟩⟩,⟨⟨Z287,(R Z4380 u93 93),(R (R (R Z7645 u28 28) u35 35) u99 99),Z287⟩,⟨Z1088,Z5054,Z1088,Z1088⟩,⟨(R u36 Z2042 36),(R Z5616 u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6630 u35 35) u99 99),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z462,Z4688,Z462,Z462⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,(R Z5808 u107 107),Z2261,Z2261⟩,⟨Z3503,(R Z6852 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z623,(R Z4823 u93 93),Z623,Z623⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5387 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6054,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3823,(R (R Z7061 u35 35) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4232,Z7365,(R u65 Z25 65)⟩,⟨Z908,(R Z4962 u117 117),Z908,Z908⟩,⟨(R Z1921 u117 117),(R (R Z5520 u93 93) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6404,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4416 u93 93),(R (R (R Z7741 u28 28) u35 35) u99 99),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5208 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u100 100),Z5640,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3318,(R Z6720 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z486,Z4735,Z486,Z486⟩,⟨Z1341,(R Z5318 u107 107),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z5841,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3579,(R (R Z6894 u35 35) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R Z674 u46 46),(R Z4859 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1600 u93 93),(R Z5407 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2610 u116 116),Z6120,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3864,(R (R (R Z7130 u28 28) u35 35) u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4272,(R Z7456 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z4985,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,(R Z5561 u93 93),Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R (R Z6468 u35 35) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4543,Z7772,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z5744,Z2173,Z2173⟩,⟨Z3372,(R (R (R Z6757 u35 35) u68 68) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z541 u107 107),Z4777,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1390,(R (R Z5339 u93 93) u127 127),Z1390,Z1390⟩,⟨(R u126 Z2391 126),(R Z5867 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3690,(R Z6937 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z720 7),(R Z4879 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5426 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2671 52),Z6188,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3986,Z7162,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4304,Z7518,(R Z162 u20 20)⟩,⟨Z1038,(R Z5035 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z5578 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z6548 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4622,(R (R Z7823 u35 35) u99 99),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),Z5262,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2245,(R Z5782 u127 127),Z2245,Z2245⟩,⟨Z3428,(R (R (R Z6811 u35 35) u68 68) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z575,(R Z4795 u117 117),Z575,Z575⟩,⟨(R u84 Z1434 84),Z5370,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2454,(R Z5996 u68 68),Z2454,Z2454⟩,⟨Z3756,Z7003,Z3756,Z3756⟩⟩,⟨⟨Z779,(R Z4899 u117 117),Z779,Z779⟩,⟨Z1746,Z5468,Z1746,Z1746⟩,⟨(R u126 Z2815 126),Z6260,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4031,(R Z7249 u28 28),Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4112,(R (R Z7297 u28 28) u80 80),(R u1 Z11 1)⟩,⟨(R Z885 u20 20),Z4944,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 (R Z1840 u35 35) 36),(R Z5507 u127 127),(R u36 (R Z1840 u35 35) 36),(R u36 (R Z1840 u35 35) 36)⟩,⟨(R Z2874 u117 117),(R Z6348 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z293,(R Z4390 u93 93),Z7654,Z293⟩,⟨Z1114,(R Z5194 u93 93),Z1114,Z1114⟩,⟨Z2058,(R Z5623 u107 107),Z2058,Z2058⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6638 u35 35) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z472,Z4698,Z472,Z472⟩,⟨(R u121 Z1276 121),Z5305,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2284,(R (R Z5816 u107 107) u127 127),Z2284,Z2284⟩,⟨Z3521,(R Z6859 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z632,(R Z4829 u107 107),Z632,Z632⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5394,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3830,(R Z7071 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4240 u117 117),(R (R Z7379 u35 35) u99 99),(R u65 Z29 65)⟩,⟨Z917,(R Z4966 u93 93),Z917,Z917⟩,⟨Z1925,(R Z5539 u93 93),Z1925,Z1925⟩,⟨(R (R Z2930 u116 116) u128 128),Z6420,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4436 u107 107),(R (R (R Z7750 u28 28) u35 35) u99 99),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5217,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z5646 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R (R Z6733 u68 68) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z490,Z4740,Z490,Z490⟩,⟨(R Z1365 u28 28),Z5325,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨Z3618,Z6905,Z3618,Z3618⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4863,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1604 u127 127),(R Z5411 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u52 Z2614 52),Z6136,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3880,Z7139,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4279 u107 107),(R (R (R Z7461 u35 35) u80 80) u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R Z4990 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1961,(R (R Z5565 u93 93) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4562,(R (R Z7779 u35 35) u99 99),(R u7 Z342 7)⟩,⟨Z1196,Z5236,Z1196,Z1196⟩,⟨Z2183,(R Z5753 u107 107),Z2183,Z2183⟩,⟨Z3378,(R (R Z6769 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z546,Z4782,Z546,Z546⟩,⟨Z1421,Z5344,Z1421,Z1421⟩,⟨Z2402,(R (R Z5871 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3712,(R Z6942 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),Z4886,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5430 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 (R u36 Z2678 36) 52),(R (R Z6206 u35 35) u99 99),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,⟨(R Z3996 u93 93),(R Z7193 u80 80),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4320,(R (R Z7571 u35 35) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,Z5040,Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z6568 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4646 u127 127),Z7843,(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z5267 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2249,Z5786,Z2249,Z2249⟩,⟨Z3445,(R Z6828 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z4799 u93 93),(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨(R u84 Z1438 84),Z5374,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2472,(R (R (R Z6004 u35 35) u68 68) u99 99),Z2472,Z2472⟩,⟨Z3762,(R (R Z7018 u35 35) u99 99),Z3762,Z3762⟩⟩,⟨⟨Z811,(R Z4923 u93 93),Z811,Z811⟩,⟨Z1758,(R Z5479 u107 107),Z1758,Z1758⟩,⟨Z2825,Z6276,Z2825,Z2825⟩,⟨(R Z4046 u127 127),(R Z7254 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4200 u93 93),(R Z7301 u80 80),(R u1 Z17 1)⟩,⟨Z897,Z4949,Z897,Z897⟩,⟨Z1885,(R (R Z5512 u93 93) u107 107),Z1885,Z1885⟩,⟨Z2878,Z6360,Z2878,Z2878⟩⟩,⟨⟨Z297,(R Z4400 u93 93),Z7699,Z297⟩,⟨(R Z1124 u94 94),(R Z5199 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,(R Z5631 u127 127),Z2071,Z2071⟩,⟨(R u126 Z3205 126),(R (R Z6652 u35 35) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z478,Z4704,Z478,Z478⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5309 u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2291 u107 107),Z5829,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3547,(R (R (R Z6865 u35 35) u68 68) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R Z650 u93 93),(R Z4837 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1558,Z5398,Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z6080,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3840,(R Z7076 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4251 u127 127),(R (R (R Z7437 u35 35) u80 80) u99 99),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R Z4973 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5549 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6432,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4452,(R Z7755 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5221 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5650,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,(R Z6742 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z503,(R Z4747 u117 117),Z503,Z503⟩,⟨Z1372,(R (R Z5331 u93 93) u107 107),Z1372,Z1372⟩,⟨Z2347,(R (R Z5859 u117 117) u127 127),Z2347,Z2347⟩,⟨Z3663,(R Z6922 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4868 u107 107),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1614,(R Z5416 u127 127),Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z6148,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3884,Z7148,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4286,(R (R (R Z7468 u35 35) u80 80) u99 99),(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5013,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1966,(R Z5570 u93 93),Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R (R Z6506 u35 35) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4594 u107 107),Z7788,(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),Z5242,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,(R Z5759 u107 107),Z2196,Z2196⟩,⟨Z3386,(R (R (R (R Z6786 u35 35) u68 68) u80 80) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z551,Z4786,Z551,Z551⟩,⟨Z1426,(R Z5348 u117 117),Z1426,Z1426⟩,⟨Z2425,(R Z5964 u68 68),Z2425,Z2425⟩,⟨Z3718,(R (R Z6975 u35 35) u99 99),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z749 71),(R Z4890 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨Z2735,Z6224,Z2735,Z2735⟩,⟨(R Z4014 u107 107),(R Z7199 u80 80),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4351,(R (R Z7605 u35 35) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5045,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z6584,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨(R u84 Z1225 84),(R Z5283 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2253 36),(R Z5790 u107 107),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3470,(R (R (R (R Z6841 u28 28) u35 35) u68 68) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),(R Z4812 u127 127),(R (R Z598 u68 68) u80 80),(R (R Z598 u68 68) u80 80)⟩,⟨(R u30 Z1450 30),(R Z5378 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6016 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3780,Z7042,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u100 100),(R Z5487 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2829,(R Z6296 u80 80),Z2829,Z2829⟩,⟨(R Z4067 u93 93),Z7261,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4220 u107 107),Z7344,(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4953,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1898,(R Z5516 u93 93),Z1898,Z1898⟩,⟨(R (R Z2902 u54 54) u64 64),Z6380,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4408 u93 93) u117 117),(R (R (R Z7734 u28 28) u35 35) u99 99),(R u7 Z317 7)⟩,⟨Z1129,Z5203,Z1129,Z1129⟩,⟨(R Z2078 u100 100),Z5636,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3231,Z6688,Z3231,Z3231⟩⟩,⟨⟨Z482,(R Z4716 u117 117),Z482,Z482⟩,⟨(R Z1337 u94 94),(R Z5313 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z5835,Z2295,Z2295⟩,⟨Z3572,(R Z6878 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z654,Z4853,Z654,Z654⟩,⟨Z1574,Z5403,Z1574,Z1574⟩,⟨(R (R Z2585 u54 54) u58 58),Z6104,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3860,Z7084,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4260 u93 93),(R (R Z7449 u28 28) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R (R Z4978 u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5554 u93 93) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6452,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z334,(R Z4468 u127 127),(R Z7763 u28 28),Z334⟩,⟨(R u71 Z1169 71),(R Z5227 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5723 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,(R (R Z6749 u68 68) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z522,Z4768,Z522,Z522⟩,⟨Z1379,(R Z5335 u93 93),Z1379,Z1379⟩,⟨(R u126 Z2384 126),(R Z5863 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3674,Z6926,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4875 u107 107) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5422 u93 93) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2665 u99 99),Z6172,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3974,(R (R Z7155 u35 35) u99 99),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4295,(R Z7483 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5019,Z1023,Z1023⟩,⟨Z1974,(R Z5574 u93 93),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6524,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),(R (R Z7799 u35 35) u99 99),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R Z5246 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2213 u35 35),(R Z5778 u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3422,(R (R Z6790 u68 68) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z559,Z4791,Z559,Z559⟩,⟨Z1430,Z5363,Z1430,Z1430⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5980 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3737,Z6988,Z3737,Z3737⟩⟩,⟨⟨Z770,(R Z4894 u117 117),Z770,Z770⟩,⟨(R u36 Z1726 36),Z5441,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6244,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4024,Z7224,Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z268,(R Z4367 u127 127),(R (R Z7615 u35 35) u99 99),Z268⟩,⟨(R u30 Z1078 30),Z5049,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2030,(R Z5608 u107 107),Z2030,Z2030⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6602 u35 35) u99 99),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z454,Z4682,Z454,Z454⟩,⟨Z1232,Z5293,Z1232,Z1232⟩,⟨(R u36 Z2257 36),(R Z5800 u107 107),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3489,(R (R Z6847 u28 28) u68 68),Z3489,Z3489⟩⟩,⟨⟨Z615,(R Z4819 u93 93),Z615,Z615⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5382 u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2491,(R Z6044 u80 80),Z2491,Z2491⟩,⟨Z3803,(R Z7053 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z849 65),Z4934,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1831 36),Z5494,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2836,(R (R Z6312 u28 28) u80 80),Z2836,Z2836⟩,⟨Z4090,(R (R Z7272 u35 35) u99 99),Z4090,Z4090⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,Z7283,(R u1 Z5 1)⟩,⟨Z859,Z4941,Z859,Z859⟩,⟨(R u36 Z1836 36),(R Z5502 u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2858,(R Z6328 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z288,(R Z4383 u93 93),(R Z7647 u28 28),Z288⟩,⟨Z1103,(R Z5055 u127 127),Z1103,Z1103⟩,⟨Z2044,(R Z5618 u107 107),Z2044,Z2044⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6632 u35 35) u99 99),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z467,(R Z4691 u127 127),Z467,Z467⟩,⟨(R u121 Z1265 121),(R Z5302 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2262 36),(R (R Z5810 u107 107) u127 127),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3505,(R Z6853 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4824 u93 93),Z625,Z625⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5388 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6056,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3824,Z7062,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4235,(R (R Z7370 u35 35) u99 99),(R u65 Z26 65)⟩,⟨Z909,Z4963,Z909,Z909⟩,⟨(R Z1922 u117 117),(R Z5534 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6408,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4418 u93 93) u127 127),(R Z7743 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5209,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5642 u127 127),Z2083,Z2083⟩,⟨Z3319,(R (R (R Z6724 u35 35) u68 68) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z487,Z4736,Z487,Z487⟩,⟨Z1358,Z5321,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z5850,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3609,Z6895,Z3609,Z3609⟩⟩,⟨⟨Z683,Z4860,Z683,Z683⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5408 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2611,Z6124,Z2611,Z2611⟩,⟨Z3866,(R Z7133 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4275,(R Z7457 u80 80),(R u1 Z42 1)⟩,⟨Z969,Z4986,Z969,Z969⟩,⟨Z1955,(R (R Z5562 u93 93) u117 117),Z1955,Z1955⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4548,Z7775,(R u7 Z339 7)⟩,⟨Z1177,(R Z5232 u93 93),Z1177,Z1177⟩,⟨Z2175,Z5745,Z2175,Z2175⟩,⟨Z3373,(R Z6759 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z543 u107 107),Z4778,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1391,Z5341,Z1391,Z1391⟩,⟨(R u126 Z2393 126),(R Z5868 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3707,(R Z6938 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z722 7),Z4880,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6192,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,⟨Z3988,Z7163,Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z194,Z4307,Z7531,Z194⟩,⟨Z1041,Z5036,Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z5579 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R Z6552 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R (R Z7827 u35 35) u99 99),(R u65 Z421 65)⟩,⟨Z1217,Z5263,Z1217,Z1217⟩,⟨Z2246,(R Z5783 u117 117),Z2246,Z2246⟩,⟨Z3439,(R Z6815 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z576,Z4796,Z576,Z576⟩,⟨(R u84 Z1435 84),Z5371,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2459,(R Z5998 u68 68),Z2459,Z2459⟩,⟨Z3758,(R (R Z7009 u35 35) u99 99),Z3758,Z3758⟩⟩,⟨⟨Z780,Z4901,Z780,Z780⟩,⟨Z1755,Z5470,Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R (R Z6266 u35 35) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4032,(R (R (R Z7250 u28 28) u35 35) u99 99),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4191,(R Z7298 u80 80),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z4945,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z5508 u127 127),Z1871,Z1871⟩,⟨(R (R Z2875 u117 117) u127 127),Z6352,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4391 u93 93),Z7656,Z294⟩,⟨Z1118,Z5195,Z1118,Z1118⟩,⟨Z2059,(R (R Z5624 u107 107) u127 127),Z2059,Z2059⟩,⟨(R u126 Z3197 126),(R (R Z6640 u35 35) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z473,Z4699,Z473,Z473⟩,⟨(R u121 Z1277 121),(R Z5306 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2287,Z5820,Z2287,Z2287⟩,⟨Z3524,(R Z6862 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R Z646 u93 93),Z4832,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1553,Z5395,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3833,(R (R Z7072 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4243,(R (R (R Z7404 u35 35) u80 80) u99 99),(R u65 Z30 65)⟩,⟨Z935,(R Z4969 u93 93),Z935,Z935⟩,⟨Z1928,(R Z5540 u93 93),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R (R Z6422 u35 35) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4440,(R (R (R Z7751 u28 28) u35 35) u99 99),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5218 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5647 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,(R Z6737 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z491,(R Z4742 u107 107),Z491,Z491⟩,⟨(R Z1366 u28 28),(R Z5326 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨Z3620,Z6906,Z3620,Z3620⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4864 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5412 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u52 Z2620 52),Z6140,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3881,Z7140,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4280 u107 107),(R Z7464 u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),Z5005,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1962,(R Z5566 u93 93),Z1962,Z1962⟩,⟨(R u121 Z2959 121),(R Z6496 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4571,(R (R Z7781 u35 35) u99 99),(R u7 Z343 7)⟩,⟨Z1197,Z5237,Z1197,Z1197⟩,⟨Z2185,(R Z5754 u107 107),Z2185,Z2185⟩,⟨Z3382,(R (R (R Z6772 u35 35) u68 68) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4783 u127 127),Z547,Z547⟩,⟨(R u84 Z1422 84),Z5345,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,(R Z5872 u127 127),Z2404,Z2404⟩,⟨Z3713,(R (R Z6952 u35 35) u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),Z4887,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 (R u36 Z2680 36) 52),(R (R Z6208 u35 35) u99 99),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,⟨Z3998,(R (R (R Z7195 u35 35) u80 80) u99 99),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),(R (R (R Z7590 u28 28) u35 35) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5041 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R (R Z6574 u35 35) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4648 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5271,Z1222,Z1222⟩,⟨(R u36 Z2250 36),(R Z5787 u127 127),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3446,(R Z6830 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R (R Z594 u68 68) u80 80),Z4800,(R (R Z594 u68 68) u80 80),(R (R Z594 u68 68) u80 80)⟩,⟨Z1439,Z5375,Z1439,Z1439⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6008 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3763,(R (R Z7019 u35 35) u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),Z4924,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u100 100),(R (R Z5480 u107 107) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2826,Z6280,Z2826,Z2826⟩,⟨Z4056,(R Z7256 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4204,(R Z7303 u80 80),(R u1 Z18 1)⟩,⟨Z899,Z4950,Z899,Z899⟩,⟨Z1888,(R Z5513 u93 93),Z1888,Z1888⟩,⟨(R u52 Z2884 52),Z6368,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z298,(R Z4403 u93 93),Z7701,Z298⟩,⟨(R Z1126 u94 94),Z5200,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z5632,Z2072,Z2072⟩,⟨(R u126 Z3207 126),Z6656,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z479,(R Z4707 u127 127),Z479,Z479⟩,⟨Z1316,Z5310,Z1316,Z1316⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5831 u127 127),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3548,(R (R (R Z6866 u35 35) u68 68) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R Z651 u93 93),Z4849,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1560,Z5400,Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z6084,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,(R Z7077 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u127 127),(R (R Z7444 u28 28) u80 80),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z4975 u93 93) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1946 u46 46),(R (R Z5550 u93 93) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2947 57),Z6436,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4456 u117 117),(R Z7759 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5222 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z5651 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z6743 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z514,Z4748,Z514,Z514⟩,⟨Z1373,(R Z5332 u93 93),Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z5860,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3666,Z6923,Z3666,Z3666⟩⟩,⟨⟨Z705,(R Z4869 u107 107),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5417 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6152,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3885,(R (R Z7152 u35 35) u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,Z4288,(R (R (R Z7469 u35 35) u80 80) u99 99),Z88⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5016,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1968,(R (R Z5571 u93 93) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R (R Z6508 u35 35) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4600 u107 107),Z7791,(R u71 Z370 71)⟩,⟨Z1206,(R Z5243 u117 117),Z1206,Z1206⟩,⟨Z2208,Z5772,Z2208,Z2208⟩,⟨Z3388,(R (R Z6787 u68 68) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z553,Z4788,Z553,Z553⟩,⟨Z1427,Z5349,Z1427,Z1427⟩,⟨Z2431,(R Z5968 u68 68),Z2431,Z2431⟩,⟨Z3719,Z6978,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z751 71),Z4891,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1713 36),Z5437,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6232,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4015 u107 107),Z7203,(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4352,Z7608,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5046 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5601,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6588,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4667,Z440,Z440⟩,⟨(R u84 Z1226 84),Z5287,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,(R Z5793 u107 107),Z2254,Z2254⟩,⟨Z3471,(R (R Z6842 u28 28) u68 68),Z3471,Z3471⟩⟩,⟨⟨Z599,(R Z4813 u93 93),Z599,Z599⟩,⟨(R u30 Z1455 30),Z5379,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2481,(R Z6020 u68 68),Z2481,Z2481⟩,⟨Z3782,(R Z7043 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5488,Z1763,Z1763⟩,⟨Z2830,(R Z6300 u80 80),Z2830,Z2830⟩,⟨(R Z4068 u93 93),Z7262,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4224,(R (R (R Z7355 u28 28) u35 35) u99 99),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4955,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R (R Z5517 u93 93) u117 117),Z1902,Z1902⟩,⟨Z2907,Z6384,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z318 71),(R Z4412 u93 93),(R Z7737 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5205,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),(R Z5637 u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6708,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z483,Z4722,Z483,Z483⟩,⟨Z1338,Z5314,Z1338,Z1338⟩,⟨Z2310,(R Z5836 u127 127),Z2310,Z2310⟩,⟨Z3574,Z6889,Z3574,Z3574⟩⟩,⟨⟨(R u30 Z655 30),Z4854,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1577,(R Z5404 u117 117),Z1577,Z1577⟩,⟨Z2596,Z6108,Z2596,Z2596⟩,⟨Z3861,Z7107,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4263,(R (R Z7450 u28 28) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z4981,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,(R (R Z5557 u93 93) u107 107),Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z6456 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4531,(R Z7765 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5228 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2160 u58 58),Z5736,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3353,(R Z6753 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z525,(R Z4770 u93 93),Z525,Z525⟩,⟨Z1384,(R (R Z5336 u93 93) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2386 126),(R Z5864 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3675,Z6928,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z714 7),Z4876,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5423 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2667 52),(R Z6176 u80 80),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3975,Z7158,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4299 u117 117),(R (R Z7505 u35 35) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5026 u107 107),Z1025,Z1025⟩,⟨Z1975,(R Z5575 u93 93),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4616 u107 107),(R (R Z7800 u35 35) u99 99),(R u1 Z392 1)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨Z2242,(R Z5779 u117 117),Z2242,Z2242⟩,⟨Z3424,(R Z6794 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z561,Z4792,Z561,Z561⟩,⟨(R u84 Z1431 84),Z5365,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2451 u127 127),(R Z5984 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3738,(R Z7000 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z771,Z4895,Z771,Z771⟩,⟨Z1729,(R Z5442 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2809 126),Z6248,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4026,Z7227,Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z269,(R Z4368 u127 127),Z7627,Z269⟩,⟨Z1079,(R Z5050 u127 127),Z1079,Z1079⟩,⟨(R u36 Z2035 36),Z5610,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3071,(R (R Z6604 u35 35) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z456,Z4683,Z456,Z456⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨Z2258,(R Z5804 u107 107),Z2258,Z2258⟩,⟨Z3498,(R Z6848 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z4820 u93 93),Z618,Z618⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5383 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2501 u128 128),Z6046,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3805,Z7056,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5496,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2839,(R Z6316 u80 80),Z2839,Z2839⟩,⟨Z4091,(R (R Z7273 u35 35) u99 99),Z4091,Z4091⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4103,Z7287,(R u1 Z6 1)⟩,⟨Z864,Z4942,Z864,Z864⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z5505 u117 117) u127 127),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6332 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4384 u93 93),(R Z7648 u28 28),Z289⟩,⟨Z1105,(R Z5056 u127 127),Z1105,Z1105⟩,⟨(R u36 Z2047 36),(R Z5619 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3120 u128 128),(R (R Z6634 u35 35) u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z469,(R Z4695 u117 117),Z469,Z469⟩,⟨(R u121 Z1270 121),(R Z5303 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,(R Z5814 u107 107),Z2280,Z2280⟩,⟨Z3506,(R Z6855 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z626,(R (R Z4825 u93 93) u127 127),Z626,Z626⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5389 u107 107) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2507,Z6058,Z2507,Z2507⟩,⟨Z3825,Z7064,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4236,Z7373,(R u65 Z27 65)⟩,⟨Z910,Z4964,Z910,Z910⟩,⟨(R Z1923 u117 117),(R Z5535 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2928 u128 128),(R Z6412 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4420 u93 93) u127 127),(R (R (R Z7748 u28 28) u35 35) u99 99),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5211,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z5643 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,(R Z6725 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z488,(R Z4737 u93 93),Z488,Z488⟩,⟨(R Z1362 u28 28),Z5322,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2334,(R Z5852 u127 127),Z2334,Z2334⟩,⟨Z3610,Z6897,Z3610,Z3610⟩⟩,⟨⟨Z687,Z4861,Z687,Z687⟩,⟨(R (R Z1602 u93 93) u127 127),Z5409,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2612 u116 116),Z6128,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3868,(R Z7134 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4276,(R Z7458 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R Z4987 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,(R Z5563 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6476,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4554 u107 107),(R (R Z7777 u35 35) u99 99),(R u7 Z340 7)⟩,⟨Z1182,(R Z5233 u93 93),Z1182,Z1182⟩,⟨Z2177,(R Z5748 u117 117),Z2177,Z2177⟩,⟨Z3375,(R Z6760 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z544 u107 107),Z4779,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1392,Z5342,Z1392,Z1392⟩,⟨(R u126 Z2394 126),(R Z5869 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3708,(R (R (R Z6939 u35 35) u80 80) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),(R Z4882 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5428 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z6196 u28 28),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,⟨Z3990,(R Z7191 u80 80),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4308,(R (R Z7539 u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5037,Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z6556 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4636 u117 117),(R (R Z7831 u35 35) u99 99),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),Z5265,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u36 Z2247 36),(R Z5784 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3441,(R Z6818 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z582,Z4797,Z582,Z582⟩,⟨Z1436,(R Z5372 u127 127),Z1436,Z1436⟩,⟨Z2461,(R Z6000 u68 68),Z2461,Z2461⟩,⟨Z3759,Z7012,Z3759,Z3759⟩⟩,⟨⟨Z783,(R Z4903 u127 127),Z783,Z783⟩,⟨Z1756,(R Z5472 u127 127),Z1756,Z1756⟩,⟨(R u126 Z2818 126),(R (R Z6268 u35 35) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4038,(R Z7252 u28 28),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R Z7299 u80 80),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z4947,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1876,(R Z5510 u93 93),Z1876,Z1876⟩,⟨(R Z2876 u127 127),Z6354,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z295,(R Z4392 u93 93),Z7661,Z295⟩,⟨Z1121,Z5197,Z1121,Z1121⟩,⟨Z2064,Z5626,Z2064,Z2064⟩,⟨(R u126 Z3198 126),(R (R Z6644 u35 35) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z476,Z4700,Z476,Z476⟩,⟨(R Z1282 u93 93),(R Z5307 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5821,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3545,(R (R (R Z6863 u35 35) u68 68) u99 99),Z3545,Z3545⟩⟩,⟨⟨Z647,Z4833,Z647,Z647⟩,⟨Z1554,(R Z5396 u127 127),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R (R Z6074 u35 35) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3835,(R Z7073 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4244,(R (R (R Z7416 u35 35) u80 80) u99 99),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4971 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R Z5544 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R (R Z6424 u35 35) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4448,(R (R (R Z7753 u28 28) u35 35) u99 99),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z5219,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5648 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R (R Z6738 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z492,Z4744,Z492,Z492⟩,⟨Z1369,(R Z5327 u93 93),Z1369,Z1369⟩,⟨Z2345,(R Z5856 u127 127),Z2345,Z2345⟩,⟨Z3652,(R (R Z6910 u35 35) u99 99),Z3652,Z3652⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4865,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1606,(R Z5413 u117 117),Z1606,Z1606⟩,⟨Z2657,(R (R Z6142 u35 35) u99 99),Z2657,Z2657⟩,⟨Z3882,Z7141,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4283,(R Z7465 u80 80),(R u65 Z69 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5010,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1963,(R Z5567 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z6500,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4582,Z7783,(R u7 Z344 7)⟩,⟨Z1198,Z5240,Z1198,Z1198⟩,⟨Z2187,(R Z5755 u107 107),Z2187,Z2187⟩,⟨Z3384,(R (R Z6782 u68 68) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z548,Z4784,Z548,Z548⟩,⟨Z1423,Z5346,Z1423,Z1423⟩,⟨Z2407,(R Z5956 u68 68),Z2407,Z2407⟩,⟨Z3715,Z6955,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),(R Z4888 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5434 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6212,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,⟨Z4006,(R Z7197 u80 80),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R Z7593 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z5042,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5584 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R (R Z6576 u35 35) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4650,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5275,Z1223,Z1223⟩,⟨(R u36 Z2251 36),(R Z5788 u127 127),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3458,(R (R (R Z6832 u35 35) u68 68) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R Z595 u80 80),Z4803,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u84 Z1440 84),Z5376,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6012 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3764,Z7031,Z3764,Z3764⟩⟩,⟨⟨(R u1 Z817 1),Z4926,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),Z5481,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2827,Z6284,Z2827,Z2827⟩,⟨Z4059,(R (R Z7258 u35 35) u99 99),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4211,Z7311,(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z4951 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z5514 u93 93),Z1893,Z1893⟩,⟨(R u52 Z2885 52),(R (R Z6374 u35 35) u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4405 u93 93) u117 117),Z7702,(R u7 Z303 7)⟩,⟨(R Z1127 u94 94),Z5201,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2076,Z5633,Z2076,Z2076⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6664,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z480,(R Z4708 u127 127),Z480,Z480⟩,⟨Z1328,(R Z5311 u127 127),Z1328,Z1328⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5832 u117 117),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3550,(R (R (R Z6868 u35 35) u68 68) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z652,Z4851,Z652,Z652⟩,⟨Z1564,Z5401,Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6092,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3858,(R Z7078 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,Z4255,(R (R Z7445 u28 28) u80 80),Z35⟩,⟨Z943,(R Z4976 u93 93),Z943,Z943⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5551 u93 93) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6448,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4464,(R Z7760 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5224 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5652 u127 127),Z2136,Z2136⟩,⟨Z3341,(R Z6744 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z515,Z4749,Z515,Z515⟩,⟨Z1375,(R Z5333 u93 93),Z1375,Z1375⟩,⟨(R u126 Z2380 126),(R Z5861 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3671,Z6924,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z707 7),(R Z4871 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z5418 u93 93),Z1637,Z1637⟩,⟨(R (R Z2663 u99 99) u116 116),Z6160,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3947,(R (R Z7153 u35 35) u99 99),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4291,(R (R (R Z7470 u35 35) u80 80) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5017 u117 117),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1969,(R Z5572 u93 93),Z1969,Z1969⟩,⟨(R u121 Z2964 121),Z6512,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4603 u107 107),Z7793,(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1207 u20 20),Z5244,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2210 u35 35),Z5776,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3413,(R (R Z6788 u68 68) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z555,Z4789,Z555,Z555⟩,⟨(R u84 Z1428 84),Z5350,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5972 u68 68) u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3722,Z6983,Z3722,Z3722⟩⟩,⟨⟨(R Z754 u80 80),Z4892,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1723 36),Z5438,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6236 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4019,Z7204,Z4019,Z4019⟩⟩⟩,⟨⟨⟨Z247,Z4358,(R (R Z7612 u35 35) u99 99),Z247⟩,⟨Z1076,(R Z5047 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z6592,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z452,Z4668,Z452,Z452⟩,⟨(R u84 Z1227 84),(R Z5288 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2255,(R Z5794 u107 107),Z2255,Z2255⟩,⟨Z3472,(R (R Z6844 u28 28) u68 68),Z3472,Z3472⟩⟩,⟨⟨Z606,(R Z4815 u93 93),Z606,Z606⟩,⟨Z1461,Z5380,Z1461,Z1461⟩,⟨Z2482,Z6036,Z2482,Z2482⟩,⟨Z3799,Z7048,Z3799,Z3799⟩⟩,⟨⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u100 100),Z5492,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2831,(R Z6304 u80 80),Z2831,Z2831⟩,⟨Z4072,(R (R Z7265 u35 35) u99 99),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R Z7358 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4956,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1919,(R Z5518 u93 93),Z1919,Z1919⟩,⟨Z2914,Z6392,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z319 71),(R Z4414 u93 93),(R Z7738 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5206,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2080,Z5638,Z2080,Z2080⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6717 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z484,Z4724,Z484,Z484⟩,⟨(R Z1339 u94 94),Z5316,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5837 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3575,(R Z6891 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z657,Z4856,Z657,Z657⟩,⟨Z1584,Z5405,Z1584,Z1584⟩,⟨(R Z2607 u116 116),(R Z6112 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3862,Z7119,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4264,(R (R Z7452 u28 28) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4982 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1952,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1952,Z1952⟩,⟨(R u121 Z2952 121),Z6460,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4535,(R (R Z7769 u35 35) u99 99),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5229 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5741,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,(R (R Z6754 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨Z1388,(R Z5337 u93 93),Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R (R Z5865 u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3677,(R Z6934 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z716 7),Z4877,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5424 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2668 52),Z6180,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3976,Z7159,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4300 u117 117),Z7508,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,(R Z5027 u107 107),Z1027,Z1027⟩,⟨Z1976,(R (R Z5576 u93 93) u127 127),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z6542 u28 28) u35 35) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4618 u107 107) u127 127),Z7808,(R u1 Z398 1)⟩,⟨Z1212,(R Z5259 u107 107),Z1212,Z1212⟩,⟨Z2243,Z5780,Z2243,Z2243⟩,⟨Z3425,(R Z6795 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z564,Z4793,Z564,Z564⟩,⟨Z1432,Z5367,Z1432,Z1432⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5988 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3739,Z7001,Z3739,Z3739⟩⟩,⟨⟨Z774,(R Z4897 u127 127),Z774,Z774⟩,⟨Z1743,Z5458,Z1743,Z1743⟩,⟨(R u126 Z2812 126),Z6252,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4028,Z7239,Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z270,(R Z4371 u93 93),(R (R Z7636 u35 35) u99 99),Z270⟩,⟨(R u30 Z1081 30),(R Z5052 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2036 36),Z5611,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6614,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4684,Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5299 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2259 36),(R Z5805 u107 107),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3500,(R (R (R Z6849 u35 35) u68 68) u99 99),Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4821 u93 93),Z620,Z620⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5384 u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6048,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3806,(R Z7058 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z853 65),Z4937,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1833 36),Z5497,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2848,(R Z6320 u80 80),Z2848,Z2848⟩,⟨Z4092,(R (R Z7274 u35 35) u99 99),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R Z7295 u80 80),(R u1 Z7 1)⟩,⟨Z882,(R Z4943 u107 107),Z882,Z882⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5506,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6340 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4387 u93 93) u107 107),Z7652,Z290⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨Z2054,(R Z5622 u107 107),Z2054,Z2054⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6636 u35 35) u99 99),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z470,(R Z4696 u117 117),Z470,Z470⟩,⟨(R u121 Z1271 121),Z5304,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2281,(R (R Z5815 u107 107) u127 127),Z2281,Z2281⟩,⟨Z3519,(R (R (R Z6856 u35 35) u68 68) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z629,Z4828,Z629,Z629⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5390,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3826,(R Z7070 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4239 u117 117),(R (R Z7378 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z915,(R Z4965 u127 127),Z915,Z915⟩,⟨Z1924,(R (R Z5538 u93 93) u117 117),Z1924,Z1924⟩,⟨(R (R Z2929 u116 116) u128 128),Z6416,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4434 u107 107),(R (R (R Z7749 u28 28) u35 35) u99 99),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R Z6731 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z489,Z4738,Z489,Z489⟩,⟨(R Z1364 u28 28),Z5324,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5853 u117 117),Z2336,Z2336⟩,⟨Z3613,Z6903,Z3613,Z3613⟩⟩,⟨⟨Z696,Z4862,Z696,Z696⟩,⟨(R (R Z1603 u93 93) u127 127),Z5410,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2613,(R Z6132 u28 28),Z2613,Z2613⟩,⟨Z3875,(R (R Z7138 u35 35) u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4278 u107 107),(R Z7460 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),Z4989,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1960,(R Z5564 u93 93),Z1960,Z1960⟩,⟨(R u121 Z2957 121),Z6484,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4555 u107 107),(R (R Z7778 u35 35) u99 99),(R u7 Z341 7)⟩,⟨Z1184,(R (R Z5234 u93 93) u127 127),Z1184,Z1184⟩,⟨Z2180,Z5750,Z2180,Z2180⟩,⟨Z3376,(R Z6761 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),(R Z4780 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1393,(R Z5343 u107 107),Z1393,Z1393⟩,⟨Z2401,(R (R Z5870 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3710,(R Z6940 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z725 7),Z4884,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5429 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2677 52),Z6200,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨(R Z3994 u93 93),(R (R Z7192 u28 28) u80 80),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u93 93),(R (R Z7549 u35 35) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5039,Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),(R Z6560 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4644,Z7837,(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5266,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2248,(R (R Z5785 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3443,(R (R (R Z6822 u35 35) u68 68) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z588,(R Z4798 u127 127),Z588,Z588⟩,⟨(R u84 Z1437 84),(R Z5373 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2463,(R (R (R Z6002 u35 35) u68 68) u99 99),Z2463,Z2463⟩,⟨Z3760,(R (R Z7016 u35 35) u99 99),Z3760,Z3760⟩⟩,⟨⟨Z784,Z4921,Z784,Z784⟩,⟨Z1757,(R Z5475 u107 107),Z1757,Z1757⟩,⟨(R Z2821 u117 117),Z6272,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4042,(R Z7253 u28 28),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4196,(R (R (R Z7300 u35 35) u80 80) u99 99),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4948 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,(R Z5511 u93 93),Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),Z6358,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z296,(R Z4396 u93 93),(R (R Z7672 u35 35) u99 99),Z296⟩,⟨(R Z1123 u94 94),Z5198,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,Z5629,Z2070,Z2070⟩,⟨(R u126 Z3204 126),(R (R Z6650 u35 35) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z477,Z4703,Z477,Z477⟩,⟨Z1288,(R Z5308 u117 117),Z1288,Z1288⟩,⟨(R (R Z2290 u100 100) u107 107),Z5826,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3546,(R (R (R Z6864 u35 35) u68 68) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R Z649 u93 93),Z4836,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1557,Z5397,Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R (R Z6076 u35 35) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3837,(R (R (R Z7075 u35 35) u80 80) u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R Z7435 u80 80),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z4972 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R Z5545 u93 93),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4451,(R Z7754 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R (R Z5649 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R (R (R Z6741 u35 35) u68 68) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z493,Z4746,Z493,Z493⟩,⟨Z1370,(R Z5330 u93 93),Z1370,Z1370⟩,⟨Z2346,(R Z5857 u117 117),Z2346,Z2346⟩,⟨Z3656,Z6920,Z3656,Z3656⟩⟩,⟨⟨(R Z703 u94 94),Z4866,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u30 Z1609 30),Z5415,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z6144 u35 35) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3883,(R (R Z7145 u35 35) u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4284,(R Z7467 u80 80),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5011 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1965,(R (R Z5568 u93 93) u117 117),Z1965,Z1965⟩,⟨(R u121 Z2961 121),Z6504,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4584,Z7787,(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5241,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2188,(R Z5758 u107 107),Z2188,Z2188⟩,⟨Z3385,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z550,(R Z4785 u93 93),Z550,Z550⟩,⟨(R u84 Z1425 84),Z5347,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2413,(R Z5958 u68 68),Z2413,Z2413⟩,⟨Z3716,(R (R Z6964 u35 35) u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z748 71),Z4889,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u99 99),Z5435,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6216,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,⟨Z4010,(R Z7198 u80 80),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4348,Z7602,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5044,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z6580,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4655,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R Z5282 u107 107),Z1224,Z1224⟩,⟨Z2252,(R Z5789 u107 107),Z2252,Z2252⟩,⟨Z3469,(R (R Z6839 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R (R Z597 u68 68) u80 80),Z4807,(R (R Z597 u68 68) u80 80),(R (R Z597 u68 68) u80 80)⟩,⟨Z1443,Z5377,Z1443,Z1443⟩,⟨(R Z2479 u64 64),(R Z6014 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3778,(R Z7038 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),Z5483,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2828,Z6292,Z2828,Z2828⟩,⟨Z4060,Z7260,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4216,Z7334,(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z4952 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1895,(R Z5515 u93 93),Z1895,Z1895⟩,⟨Z2888,(R (R Z6376 u35 35) u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4407 u93 93) u117 117),Z7708,(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),Z5202,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2077 u100 100),(R Z5634 u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3230,Z6680,Z3230,Z3230⟩⟩,⟨⟨Z481,(R Z4711 u117 117),Z481,Z481⟩,⟨(R Z1336 u94 94),(R Z5312 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2294 u100 100),(R (R Z5834 u117 117) u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3570,(R Z6875 u68 68),Z3570,Z3570⟩⟩,⟨⟨Z653,Z4852,Z653,Z653⟩,⟨Z1566,(R Z5402 u127 127),Z1566,Z1566⟩,⟨Z2560,Z6100,Z2560,Z2560⟩,⟨Z3859,Z7083,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4259 u93 93),(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99),(R u1 Z36 1)⟩,⟨(R u84 Z944 84),(R Z4977 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5552 u93 93) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6450,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4467 u127 127),(R Z7762 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5225 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5715,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,(R Z6745 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z518,(R Z4750 u127 127),Z518,Z518⟩,⟨Z1377,(R Z5334 u93 93),Z1377,Z1377⟩,⟨(R u126 Z2382 126),(R Z5862 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3672,(R (R Z6925 u35 35) u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z710 7),(R Z4874 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5421 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6168,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3955,(R (R Z7154 u35 35) u99 99),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4292,(R (R (R Z7471 u35 35) u80 80) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5018,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1971,(R (R Z5573 u93 93) u117 117),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6516,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4604 u107 107),(R (R Z7798 u35 35) u99 99),Z387⟩,⟨(R Z1208 u20 20),Z5245,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2212,Z5777,Z2212,Z2212⟩,⟨Z3415,(R (R Z6789 u68 68) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z557,(R Z4790 u107 107),Z557,Z557⟩,⟨(R u84 Z1429 84),(R Z5351 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2449 u107 107),(R Z5976 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3735,(R (R Z6985 u35 35) u99 99),Z3735,Z3735⟩⟩,⟨⟨Z762,(R Z4893 u127 127),Z762,Z762⟩,⟨(R u36 Z1724 36),(R Z5439 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6240,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4022,(R (R Z7220 u35 35) u99 99),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z267,Z4364,(R (R Z7614 u35 35) u99 99),Z267⟩,⟨Z1077,Z5048,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5607 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z6600,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z453,Z4675,Z453,Z453⟩,⟨Z1228,Z5292,Z1228,Z1228⟩,⟨(R u36 Z2256 36),(R Z5796 u107 107),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3488,(R (R Z6845 u28 28) u68 68),Z3488,Z3488⟩⟩,⟨⟨Z609,(R Z4818 u93 93),Z609,Z609⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5381 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2485,Z6040,Z2485,Z2485⟩,⟨Z3801,Z7049,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z847 65),(R Z4933 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5493 u127 127),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2833,(R Z6308 u80 80),Z2833,Z2833⟩,⟨Z4083,Z7271,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4231,(R (R Z7363 u35 35) u99 99),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),Z4959,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1920 u117 117),(R Z5519 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2920,Z6400,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z320 71),(R Z4415 u93 93),(R Z7740 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5207 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u100 100),(R Z5639 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6719 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z485,(R Z4732 u127 127),Z485,Z485⟩,⟨(R Z1340 u94 94),Z5317,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5838,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3578,Z6892,Z3578,Z3578⟩⟩,⟨⟨Z663,Z4857,Z663,Z663⟩,⟨Z1585,Z5406,Z1585,Z1585⟩,⟨(R Z2608 u116 116),Z6116,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3863,(R Z7128 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4271,(R Z7453 u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z4984,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1953,(R Z5559 u93 93),Z1953,Z1953⟩,⟨(R u121 Z2953 121),(R (R Z6466 u35 35) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4542,Z7771,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5230 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R Z5742 u127 127),Z2164,Z2164⟩,⟨Z3357,(R Z6755 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z540,(R Z4775 u107 107),Z540,Z540⟩,⟨Z1389,(R Z5338 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2390 126),Z5866,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3689,(R (R Z6936 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),Z4878,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5425 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6184,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,⟨Z3984,Z7160,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4303,(R (R Z7515 u35 35) u99 99),(R u36 Z156 36)⟩,⟨Z1032,Z5034,Z1032,Z1032⟩,⟨Z1977,(R (R Z5577 u93 93) u117 117),Z1977,Z1977⟩,⟨Z3018,(R (R (R Z6544 u28 28) u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4619 u107 107) u127 127),(R (R Z7822 u35 35) u99 99),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),Z5261,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u36 Z2244 36),Z5781,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3427,(R (R (R Z6799 u35 35) u68 68) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z569 u28 28),Z4794,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1433,Z5368,Z1433,Z1433⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5992 u28 28) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3754,(R (R Z7002 u35 35) u99 99),Z3754,Z3754⟩⟩,⟨⟨Z777,(R Z4898 u117 117),Z777,Z777⟩,⟨Z1744,Z5467,Z1744,Z1744⟩,⟨(R u126 Z2813 126),(R Z6256 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4030,(R Z7248 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z271,(R Z4372 u93 93),Z7639,Z271⟩,⟨Z1082,(R (R Z5053 u117 117) u127 127),Z1082,Z1082⟩,⟨(R u36 Z2041 36),Z5615,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3107,Z6620,Z3107,Z3107⟩⟩,⟨⟨Z461,Z4686,Z461,Z461⟩,⟨(R u57 Z1242 57),Z5300,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2260 36),(R (R Z5806 u107 107) u127 127),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3501,(R Z6851 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z621,(R (R Z4822 u93 93) u117 117),Z621,Z621⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5385 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6052,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3808,Z7059,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z854 65),(R Z4938 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5498 u127 127),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2850,(R (R (R Z6322 u35 35) u80 80) u99 99),Z2850,Z2850⟩,⟨Z4094,(R (R Z7275 u35 35) u99 99),Z4094,Z4094⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28361 ok28361)
