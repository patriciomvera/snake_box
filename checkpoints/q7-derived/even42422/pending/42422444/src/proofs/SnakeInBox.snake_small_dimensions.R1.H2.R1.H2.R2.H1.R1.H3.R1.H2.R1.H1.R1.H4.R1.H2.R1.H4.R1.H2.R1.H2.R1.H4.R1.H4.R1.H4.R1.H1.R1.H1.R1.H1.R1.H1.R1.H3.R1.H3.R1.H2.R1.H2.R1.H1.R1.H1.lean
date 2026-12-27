import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39894 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 101165136986134) (lf 90117)) (node (lf 125905692565667) (lf 1035953265466703896) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1008922877649125440) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 1130507971080994852) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 79174032212100) (lf 12214255627) (lf 891813892429758502) (lf 79174032212100)) (node (lf 7449600047) (lf 15301640278) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1008926177526235220) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 138001863524420) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 1144016569262653498) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 123156845740076) (lf 16644571321) (lf 16644571321)) (node (lf 48933972287513) (lf 1103469878763061256) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 101164197462024) (lf 3178761) (lf 3178761))) (node (node (lf 2214813717) (lf 15704342552) (lf 2214813717) (lf 2214813717)) (node (lf 12953575613) (lf 1035951071812173878) (lf 12953575613) (lf 12953575613)) (node (lf 1144037465621381278) (lf 137998642053140) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522871) (lf 675621313334919188) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3424627) (lf 891813891624452122) (lf 1204359)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 9371927879724791709760) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 138001058676774) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940485) (lf 15301640203) (lf 107764488208452) (lf 9731940485)) (node (lf 483379) (lf 126459138850916) (lf 483379) (lf 483379)) (node (lf 102157552558725185994768402) (lf 9372062998708729348180) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130777) (lf 138003205701720) (lf 16712130777) (lf 16712130777))) (node (node (lf 116558232961156) (lf 1026937269984591883) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 9371999926323713490988) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189211) (lf 1130522262853320712) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 981884780365135896) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 8633941019886220738618) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 138001058545686) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 720657309608706068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 8191237162221244547104) (lf 2483134469)) (node (lf 102816082649251) (lf 15033909306) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198019) (lf 9371900862525073948744) (lf 13893198019) (lf 13893198019)) (node (lf 1007715) (lf 1130514568553513002) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 981879282806915083) (lf 891817185193279550) (lf 1433745)) (node (lf 34638307680279) (lf 8633895976193365557292) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544182333624451366932) (lf 1053965472737607770) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 208915397443676) (lf 7453151213295266594824) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 86871553228934) (lf 1026940568519524363) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 1008911881861595190) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675162) (lf 1130507969470382092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 7010456379322219577356) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 1053947873035026456) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 9371900854828492554298) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789637) (lf 134702523695130) (lf 15369789637) (lf 15369789637)) (node (lf 3178833) (lf 882806691967041556) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 94567328481304) (lf 7305793448880598712356) (lf 1105927)) (node (lf 12684992683) (lf 15034024008) (lf 12684992683) (lf 12684992683)) (node (lf 14765605004) (lf 1117015866312949832) (lf 14765605004) (lf 14765605004)) (node (lf 2056419) (lf 122058139721822) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 123157517262902) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 9371810775139363586092) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 1117021365481701482) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443547838) (lf 6125057697579801018376) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10330573015638421438472) (lf 1053967664244621323) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200551866551) (lf 8412670160794827784246) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 1130491477332590612) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 7010501415318493364236) (lf 3260715) (lf 3260715))) (node (node (lf 3422871587) (lf 1117009263874179096) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 8486529196882861523002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 1103489671583268896) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277145) (lf 8191327227616722354196) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 6272613645666841002010) (lf 155659)) (node (lf 1026915284114751620) (lf 102266124582956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 9150539929242110165056) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609034) (lf 1130512369127571492) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 109960827576452) (lf 12886007872) (lf 999900283486847014) (lf 109960827576452)) (node (lf 11745452199) (lf 17046683734) (lf 11745452199) (lf 11745452199)) (node (lf 184723389923344) (lf 9371927890719907987540) (lf 184723389923344) (lf 184723389923344)) (node (lf 7986667575) (lf 1103500669249847366) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1144019866924613643) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 1008926174841880620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691900403601361141784) (lf 1130494775062216712) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 6241394709) (lf 900814488306286616) (lf 6241394709) (lf 6241394709)) (node (lf 12953575585) (lf 8634103147273783115830) (lf 12953575585) (lf 12953575585)) (node (lf 123709890961569) (lf 1103503964429336596) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473723) (lf 6272586620770541846548) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3375481) (lf 7969732118148251156512) (lf 1335435)) (node (lf 1035927981531652230) (lf 12214517814) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270277) (lf 1117015865776078912) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324271) (lf 1130514568285077542) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 139275) (lf 15704612970) (lf 909835988728627270) (lf 139275)) (node (lf 12550856883) (lf 136354877866086) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1144034160575987798) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 5903588682303826657288) (lf 2056315) (lf 2056315))) (node (node (lf 14228299908) (lf 1144030862645379156) (lf 14228299908) (lf 14228299908)) (node (lf 9224227824150619963546) (lf 7822257256844736544822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1103463281961631756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 7010429357724455305228) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 1116992771199516696) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8043681238323460374586) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 1103490770423824406) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 7231862348601457147924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 999887084515360800) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 139650460008506) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246211) (lf 1035937872303800392) (lf 15772246211) (lf 15772246211)) (node (lf 811059) (lf 134701583810602) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 1026915279751708683) (lf 8191327250706466537534) (lf 1695883)) (node (lf 65425170161687) (lf 7822257251347178405932) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311307530389) (lf 9150612001129799385178) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007229) (lf 666607519023661064) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251527134608856825886) (lf 9150449851752004452406) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 7969687071156861091852) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 981894675969933336) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295802051) (lf 1053944574500323386) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 1130512368456482842) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 999900282278887444) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 116557292929048) (lf 7969885242734605287460) (lf 581639)) (node (lf 103915460059277) (lf 136352864600136) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 8634112164368642523208) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1130511271360757822) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 900822189384204346) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8486403088396713525292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 9371999957110039068772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 738665111048454152) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 1144042957541720170) (lf 6107389979) (lf 6107389979)) (node (lf 140200551833759) (lf 981884780365398070) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658223678075989245982) (lf 1130494775867523092) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 828753600296828940) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 125351037157400) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 9371981919621785370682) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040039) (lf 1130514567882424352) (lf 2040039) (lf 2040039)) (node (lf 3490139) (lf 7969714098252183502870) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3211631) (lf 720660608143589402) (lf 548883)) (node (lf 1368103) (lf 11543429164) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1026926274868330560) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 1103500666968145956) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 14228185172) (lf 7969885243834116915238) (lf 352267)) (node (lf 1581231) (lf 128657491050586) (lf 1581231) (lf 1581231)) (node (lf 5839167571) (lf 1117015867118256212) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 138001997742150) (lf 17114783975) (lf 17114783975))) (node (node (lf 172051) (lf 1117002668079775816) (lf 172051) (lf 172051)) (node (lf 105016045559987) (lf 1035951071141085228) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930377) (lf 138001058430984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 7969885227341442498568) (lf 3293453) (lf 3293453))) (node (node (lf 1279072873453092876) (lf 123156845395992) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953526433) (lf 9371981917422762115126) (lf 12953526433) (lf 12953526433)) (node (lf 123709823844512) (lf 1103469879702585366) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277119) (lf 7453178241490100633620) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3473785) (lf 7969741125347505913888) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 126456051843126) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 9150620994035402981440) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503516619794991923246) (lf 137999850258470) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 17046683659) (lf 108864000081990) (lf 647185)) (node (lf 12550824083) (lf 139654620758136) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 136354475212886) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007675) (lf 5682263782215928414216) (lf 1007675) (lf 1007675))) (node (node (lf 47832446984211) (lf 15033090059) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685107373) (lf 8412553067204515938358) (lf 12685107373) (lf 12685107373)) (node (lf 104576584816600607743361050) (lf 1130488178260787212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522841) (lf 666609716033650700) (lf 3522841) (lf 3522841))) (node (node (lf 14966595743) (lf 102260353220632) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8633977048683239768122) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520101) (lf 137998776270870) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293511) (lf 8191093040436098662420) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 828755800930730020) (lf 13221568645)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 1008926176720928840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056437) (lf 134703463465030) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 837769595577647158) (lf 972885277557784644) (lf 1433759)) (node (lf 101717107957927) (lf 9371783753541599313964) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 9371999951612480929882) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227967) (lf 5903651732698609958920) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48930482233367) (lf 1144034161448697946) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405487) (lf 8412616117599299239990) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 1103503963892465676) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 828750301761896460) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 1117002666804314136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369576645) (lf 8412697184591615311930) (lf 15369576645) (lf 15369576645)) (node (lf 13208400242012121219142) (lf 137999044952090) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 7453376399873705295892) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 119852807421963) (lf 999889283538616356) (lf 1630343)) (node (lf 103915460010125) (lf 15034122324) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 9372062992111659581512) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 1319057) (lf 102260353220615) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651826838) (lf 954857684774584364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 134704670924888) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 7453250292487068925960) (lf 3293443) (lf 3293443))) (node (node (lf 102815008776339) (lf 12885426200) (lf 102815008776339) (lf 102815008776339)) (node (lf 9371810785588751483038) (lf 1053942375477067830) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862863) (lf 1103486372243030036) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391797) (lf 7969885229540465754124) (lf 3391797) (lf 3391797))) (node (node (lf 15235080355) (lf 123159932780568) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 8043681241621995257920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876169) (lf 1130525562998865952) (lf 1876169) (lf 1876169)) (node (lf 3342687) (lf 828753600967917590) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 828753601236353050) (lf 1138821)) (node (lf 10847144912192639614982) (lf 126455380754476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101460469257547055112) (lf 8412697187890150195264) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1126029114627145898) (lf 137999716040740) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1400971) (lf 1138774) (lf 909820588586516522) (lf 1400971)) (node (lf 1581201) (lf 15436873830) (lf 1581201) (lf 1581201)) (node (lf 5839151171) (lf 9150611997831264501844) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 134704670638160) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1677893637) (lf 981901273039798283) (lf 1677893637) (lf 1677893637)) (node (lf 103916399648923) (lf 9150611975841031946284) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354006204616) (lf 1130512367248523272) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244303) (lf 8191327221019652587528) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 1144008871808172056) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 7822284280641524072506) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1130494776001740822) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 6272613642368306118676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 891813892027105312) (lf 1409359877)) (node (lf 102816082665643) (lf 109963645616186) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 954873077937373256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 1130511270018580522) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 12348932176) (lf 81605370723245044590002182)) (node (lf 169328146415636) (lf 8043600165833586163756) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972254741) (lf 1117021358502264918) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 828743704423596040) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279848181766) (lf 139646433148939) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 9371783759039157452854) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1130494775330652172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 6051225687487578062860) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 954868679756480536) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021443) (lf 8412670162993851039802) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603340847750594596) (lf 1130491477735243802) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3195211) (lf 747678907372978196) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 1105944) (lf 891813892295540772) (lf 11074183301)) (node (lf 59926403915789) (lf 136352327729216) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832672909) (lf 9150566955237920948296) (lf 14832672909) (lf 14832672909)) (node (lf 2056439) (lf 16443179088) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 100064886964278) (lf 999907976310145094) (lf 1187857)) (node (lf 101717107859607) (lf 1008911881190506540) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1144039664711090276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 7305631303900850290696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48929945329673) (lf 128657893941354) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117039) (lf 9371846809433940754486) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843421) (lf 675621316220600340) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 7969714092754625363980) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 123159530078232) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 9371927876426256826426) (lf 15369674949) (lf 15369674949)) (node (lf 15504007335) (lf 1130496975696117792) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 891794097462362132) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 125353386082328) (lf 828755801064947750) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1035944469373567060) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 138001863278660) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1053944574500093959) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 666607519896076296) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 909828288926007304) (lf 3449251) (lf 3449251))) (node (node (lf 981871590588432522) (lf 14630469656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 21475369022) (lf 8412697182392592056374) (lf 21475369022) (lf 21475369022)) (node (lf 1144037465621479630) (lf 1130512368053829652) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522869) (lf 6272568606372032331796) (lf 3522869) (lf 3522869))) (node (node (lf 6778298403) (lf 126458870415384) (lf 6778298403) (lf 6778298403)) (node (lf 8486430125394151096454) (lf 9150485886046581620800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 134702523777060) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 891813891356016662) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 882787995705966614) (lf 155653)) (node (lf 125905692565637) (lf 1144039658134208536) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 8412670166292385923136) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801067) (lf 1103489671851704356) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 900799099506311300) (lf 12214951990) (lf 909828290939273254) (lf 900799099506311300)) (node (lf 1433771) (lf 15435874390) (lf 1433771) (lf 1433771)) (node (lf 122059683872966) (lf 8412697198885266473044) (lf 122059683872966) (lf 122059683872966)) (node (lf 8523800631) (lf 1130514570432561222) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 954868679756480523) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1026915279752052780) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 1130491476527284232) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 7305766411889671651336) (lf 3211529) (lf 3211529))) (node (node (lf 2214813709) (lf 16643981336) (lf 2214813709) (lf 2214813709)) (node (lf 106115691421857) (lf 1117015865104990262) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144036915530023070) (lf 1103500665894404116) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3506547) (lf 101165405175834) (lf 1335431)) (node (lf 819750800901554310) (lf 105565330604086) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270279) (lf 1026943873228505152) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833871) (lf 1130507971215212582) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11611021453) (lf 15435874315) (lf 972885284000301124) (lf 11611021453)) (node (lf 417827) (lf 128658162139236) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 123159932780630) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 138003608354910) (lf 16712130745) (lf 16712130745))) (node (node (lf 14228299922) (lf 1053958870097805396) (lf 14228299922) (lf 14228299922)) (node (lf 102816351084699) (lf 9372062976718496792620) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398212635) (lf 1130525561388253192) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 123157516566552) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 9150449853951027707962) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1130507970141470742) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7969714097152671875092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 891800692518862880) (lf 4630618117)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698537163) (lf 981894675970048072) (lf 14698537163) (lf 14698537163)) (node (lf 1007699) (lf 134701583564842) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 981879286095626284) (lf 7969885257028256448574) (lf 1695889)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200348022960848916) (lf 1117015867520909402) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056413) (lf 666607517010395144) (lf 2056413) (lf 2056413))) (node (node (lf 100065692762246) (lf 1035947770123173978) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956063) (lf 8412580088802280210486) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956933029609626) (lf 1103489670241091596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 7305604284502109274124) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 1116998268757737496) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910847266820) (lf 981886979388653626) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15369789605) (lf 138001058578458) (lf 15369789605) (lf 15369789605)) (node (lf 3211601) (lf 891813891221798932) (lf 3211601) (lf 3211601)))) (node (node (node (lf 73735) (lf 100064886702104) (lf 882795692287361060) (lf 73735)) (node (lf 11611234445) (lf 125357748158536) (lf 11611234445) (lf 11611234445)) (node (lf 120959836651660) (lf 1144037464077221960) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056403) (lf 138003608961118) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 1053942377691824182) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 900814489246040108) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 1144042963245973610) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204511576254) (lf 828752500516749320) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1269787) (lf 1117018060974129252) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 8486457137089800208438) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418591) (lf 738671711003901972) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309867) (lf 7305649320498383061004) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 1144030862041055256) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 9150611983537613340730) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1130511269347491872) (lf 1892581) (lf 1892581)) (node (lf 3359067) (lf 828747003898052630) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 828750302701420570) (lf 286731)) (node (lf 125355399856260) (lf 105564659515436) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453641) (lf 9371900858127027437632) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 1130514568150859812) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1138699) (lf 12885426187) (lf 101166210727974) (lf 1138699)) (node (lf 12819226795) (lf 15034171482) (lf 12819226795) (lf 12819226795)) (node (lf 1513254010252492816) (lf 1026943874570682452) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114800375) (lf 972886379418288198) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 981894679258415176) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 8486484153190006341676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709622493385) (lf 1103475376321282056) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 882780299124572168) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888104259596) (lf 954857684640038936) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 12953559225) (lf 9150611981338590085174) (lf 12953559225) (lf 12953559225)) (node (lf 123709958095064) (lf 1130525562193559572) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506491) (lf 828747003763834900) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3408249) (lf 738678307201253408) (lf 1597579)) (node (lf 8486322024707295297670) (lf 119858981978166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 1144037463540351040) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291535) (lf 137999850012710) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 139271) (lf 16644104312) (lf 108863999836230) (lf 139271)) (node (lf 12282388643) (lf 139653412798566) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 125359358771286) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 828739306377019400) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 1144030862041055243) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 837769592020877366) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961290) (lf 1130484879725854732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326231) (lf 7231790286609372577804) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 1144014369366392856) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 1008916280176607290) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 1130512368188047382) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 7305649324896429572116) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 8191327234213792120864) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 109964048269376) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772377291) (lf 1053952271081717832) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 138000118693930) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1053936877918584843) (lf 999903578263633982) (lf 1302663)) (node (lf 65424633159703) (lf 1008908582655574060) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 9371972930014716657754) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 5903633718300100444168) (lf 1810621) (lf 1810621))) (node (node (lf 13745439023113) (lf 1053962168901124186) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608588390430) (lf 900819986804178998) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869909) (lf 1130514566540247052) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 693631315811188748) (lf 3227941) (lf 3227941))) (node (node (lf 105563922088080) (lf 123158724673560) (lf 105563922088080) (lf 105563922088080)) (node (lf 15369543875) (lf 1116994970223034426) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 1130514567479771162) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277139) (lf 101165002768404) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122439) (lf 116553869885451) (lf 8191246171619522560036) (lf 1122439)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130512370872401982) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 954865381221548039) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 8633977040986658373676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 9371999958209550696550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 7969732104954111623176) (lf 3227907) (lf 3227907))) (node (node (lf 50029859659795) (lf 11543085080) (lf 50029859659795) (lf 50029859659795)) (node (lf 7084410014100092207262) (lf 123157516828726) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195727) (lf 1130496974890811412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 828755799320117260) (lf 3440941) (lf 3440941))) (node (node (lf 15235063971) (lf 128649974693912) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 9371999934020294885434) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892553) (lf 134700912476192) (lf 1892553) (lf 1892553)) (node (lf 3539291) (lf 828752501456273430) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3244399) (lf 7969714100451206758426) (lf 548899)) (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 1116998268757917760) (lf 48933166948361) (lf 48933166948361)) (node (lf 137454725906634) (lf 1103503965503078436) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 614411) (lf 14227767307) (lf 972868784883367974) (lf 614411)) (node (lf 12953428113) (lf 136354072559706) (lf 12953428113) (lf 12953428113)) (node (lf 6107603027) (lf 1144037464882528340) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 138002265931850) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677893637) (lf 116557292945492) (lf 1677893637) (lf 1677893637)) (node (lf 105016045559979) (lf 1053965469650599980) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454554312) (lf 1103486371437723656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 8191246156226359771144) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873855746060) (lf 1026915279751708696) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 869299194305118368) (lf 9371999931821271629878) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1859683) (lf 1130491477466808342) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 693635711844433940) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7453250305681208459296) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 128655075131446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9150639008433912496192) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 134702523826218) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385035) (lf 17046790270) (lf 111063023091786) (lf 385035)) (node (lf 3422855189) (lf 6863008545114027376684) (lf 3422855189) (lf 3422855189)) (node (lf 51132995624981) (lf 139653010145366) (lf 51132995624981) (lf 51132995624981)) (node (lf 2089211) (lf 5903624711100845686792) (lf 2089211) (lf 2089211))) (node (node (lf 84022336846697872777953286) (lf 15033524310) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 8486340043499488362550) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825607806998102042) (lf 1103469879031496716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162395) (lf 7969660049559096819724) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 981886979388424216) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 9150485882748046737466) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 1130525562327777302) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342663) (lf 738671710131486740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 9059893259) (lf 7453250307880231714852) (lf 10000375941)) (node (lf 24741897609229) (lf 15033958464) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832722117) (lf 8412697192288196706376) (lf 14832722117) (lf 14832722117)) (node (lf 2007267) (lf 108864000188486) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 954863185621057590) (lf 972886377069412422) (lf 1695903)) (node (lf 105015777091751) (lf 7379562415175108132908) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 1035953273654001764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 828747002958528520) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346057) (lf 125359359058020) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405471) (lf 8486403093894271664182) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 1130525561656688652) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 7010483400919983849484) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079184) (lf 1144024264971190296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495621) (lf 8486484160886587736122) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219110) (lf 1103472079396962336) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 891794095449096212) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 119856096296984) (lf 8191327236412815376420) (lf 1122313)) (node (lf 846771849111306380) (lf 125358553464916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 981901273039814740) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 134702925987902) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 981886979388424203) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 8043735273822407524396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1103458883646619656) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 765686710825992200) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 13422362648) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588483047582) (lf 1116992771199778870) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862815) (lf 1130507970007253012) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424565) (lf 972854491232206860) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 1026940568519524376) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1008916280579260480) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711983305) (lf 137999447605280) (lf 16711983305) (lf 16711983305)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 828755800259641370) (lf 1204357)) (node (lf 10847144912193109417990) (lf 128654404042796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101460473106039078920) (lf 8486484164185122619456) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742821) (lf 1130496976098770982) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 14630469643) (lf 972881985465417790) (lf 1663115)) (node (lf 105564794618000) (lf 15705309290) (lf 105564794618000) (lf 105564794618000)) (node (lf 5839151123) (lf 9371972926716181774420) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 138003205521488) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704458261) (lf 123159530496084) (lf 5704458261) (lf 5704458261)) (node (lf 103916399583387) (lf 9371972904725949218860) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354476007624) (lf 1130514566271811592) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 900819985864507416) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 864793388808405050) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1130496975025029142) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 828750302298767380) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 101165807829024) (lf 2483101701)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094792527882) (lf 1008922878185996360) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 1103490771766001706) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 954857688331354156) (lf 999917876880851032) (lf 1187979)) (node (lf 20669825044) (lf 1008906383632285740) (lf 20669825044) (lf 20669825044)) (node (lf 51132995510293) (lf 1144042956669141078) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007725) (lf 7010429355525432049672) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546408279781031942) (lf 139647305891926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 7822284278442500816950) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 1130496974353940492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 6125012663782550487052) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 105558888153112) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 8486457139288823463994) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 1130493676758532122) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 7969741118750436147220) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 196619) (lf 101166076264484) (lf 13221666949)) (node (lf 1351139264859291684) (lf 116561655005256) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14765605060) (lf 1026943873765376072) (lf 14765605060) (lf 14765605060)) (node (lf 2023651) (lf 16845832272) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 981884780365135883) (lf 999917870841004112) (lf 1140957193)) (node (lf 135802102669479) (lf 8412580083304722071596) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 1053968771675144294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310257855) (lf 720650712538939400) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48930482233353) (lf 128657893703691) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117023) (lf 954863182332723254) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 1130485979774369812) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 6125057699778824273932) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 1026937269984591896) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 1026943872825851962) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 134702523744288) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 972858889278717972) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523928) (lf 7969759143044550311974) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 139652204838996) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1053958868151484500) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1130522266879852612) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1053944574500093963) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8634031084182186917932) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106505241) (lf 1130484879457419272) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 101164197216264) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952621706) (lf 1835032) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 175926223028256) (lf 8486484158687564480566) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 1130514567077117972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031))) (node (node (lf 6778363941) (lf 128657893703704) (lf 6778363941) (lf 6778363941)) (node (lf 1035937878814244998) (lf 9371846814931498893376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084363) (lf 138001058660388) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457381) (lf 101165136740374) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 7969885235038023893014) (lf 286725)) (node (lf 94569074278532) (lf 1144042956669141016) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 8486457142587358347328) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 1130511269615927332) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 900799099506311300) (lf 12482723851) (lf 101166210482214) (lf 900799099506311300)) (node (lf 1433767) (lf 15704342614) (lf 1433767) (lf 1433767)) (node (lf 1513254010252492816) (lf 8634058127770183745620) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798679) (lf 134703462613062) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 105558888153099) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 1116987273641639980) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426767385) (lf 1103472077786349576) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 855758701360300040) (lf 3227913) (lf 3227913))) (node (node (lf 1812111373) (lf 17046683672) (lf 1812111373) (lf 1812111373)) (node (lf 12953575609) (lf 1144037462869262390) (lf 12953575609) (lf 12953575609)) (node (lf 123710025212065) (lf 972858891627593748) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391803) (lf 6051225691885624573972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3539315) (lf 828752502127362080) (lf 1597575)) (node (lf 1035923583015338118) (lf 109963377180726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 1035951072483262528) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833839) (lf 1130511269750145062) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11610988677) (lf 15436177510) (lf 999906881764573252) (lf 11610988677)) (node (lf 417811) (lf 136354743648356) (lf 417811) (lf 417811)) (node (lf 14295916739) (lf 1026940568519524438) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 5460866824533992112136) (lf 16711884985) (lf 16711884985))) (node (node (lf 116558232961156) (lf 1053958868151468043) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905947) (lf 134699302109192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1026920777309929496) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 9371810782835944980538) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1103489670912180246) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 828752501322055700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 7969885240535582031904) (lf 2483200005)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772278987) (lf 123158724788296) (lf 15772278987) (lf 15772278987)) (node (lf 1007667) (lf 138000118448170) (lf 1007667) (lf 1007667))) (node (node (lf 1302667) (lf 123156845395975) (lf 8191246185913173721150) (lf 1302667)) (node (lf 34638307581975) (lf 9371765739143089799212) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429617172) (lf 1144037465285181530) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056381) (lf 7969660047360073564168) (lf 2056381) (lf 2056381))) (node (node (lf 100066162565254) (lf 1035947770391609434) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823216705591) (lf 8486367065097252634678) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 1130511268005314572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 7453178237092054122508) (lf 3178785) (lf 3178785))) (node (node (lf 10625612834976808763408) (lf 954873077803057176) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490495683) (lf 123157785264186) (lf 13490495683) (lf 13490495683)) (node (lf 15369543845) (lf 1130507970409906202) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 101165002522644) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 102263909990424) (lf 7969876235535350530084) (lf 188423)) (node (lf 103915460059301) (lf 126457259802696) (lf 103915460059301) (lf 103915460059301)) (node (lf 14765555852) (lf 8634103157169387765832) (lf 14765555852) (lf 14765555852)) (node (lf 2056371) (lf 16443179118) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 1116992772475125814) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 8043681230626878980140) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 1144050659827368056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7231862342004387381256) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 1144039658134208523) (lf 3959644179) (lf 3959644179)) (node (lf 140200551866527) (lf 9150539923744552026166) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913148743045081579550) (lf 1130493676355878932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326251) (lf 7453223273088327909388) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 119852807929880) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 9371972912422530613306) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711999717) (lf 891800695404544032) (lf 16711999717) (lf 16711999717)) (node (lf 3391835) (lf 6125039690877872898070) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 7010483408616565243930) (lf 548875)) (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 981890277923536960) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 134701180911652) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 106507) (lf 13422878792) (lf 8191210143922015158310) (lf 106507)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (node (lf 184723389874192) (lf 1035951073825439828) (lf 184723389874192) (lf 184723389874192)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 123158725189704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 9150566939844758159404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930389) (lf 1130496974085505032) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 7969876220142187741192) (lf 3178765) (lf 3178765))) (node (node (lf 1279072873855795220) (lf 94563771711512) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 106115557171361) (lf 9371972910223507357750) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714764448) (lf 137998642298900) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522875) (lf 7010456383720266088468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3424633) (lf 828753601639006240) (lf 1335443)) (node (lf 1400875) (lf 15033876534) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 8634103152771341254720) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 1130525563401519142) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253969) (lf 16643981323) (lf 972886383511928902) (lf 253969)) (node (lf 12282388627) (lf 136355146301546) (lf 12282388627) (lf 12282388627)) (node (lf 981901281160872082) (lf 126458870415446) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007723) (lf 7969624018563054534664) (lf 1007723) (lf 1007723))) (node (node (lf 30238650343447) (lf 119855827861590) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227823600260169882) (lf 8043618185729653817398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 1130485979237498892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408153) (lf 7305577262904345001996) (lf 3408153) (lf 3408153))) (node (node (lf 10805829783) (lf 864793387331960856) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8412616119798322495546) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 1130514567211335702) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227975) (lf 738671708118220820) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 828753601907441700) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 116561118134336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 1117002666804428872) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651140118577370775602) (lf 134702926594110) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1433735) (lf 1116987273641295879) (lf 891820483728162884) (lf 1433735)) (node (lf 11437512784544503578646) (lf 8633913990591875072044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510599237829) (lf 8634112174264247173210) (lf 121510599237829) (lf 121510599237829)) (node (lf 137455329837244) (lf 828744803935240200) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 48929945346069) (lf 1144034161180262490) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251522628260181950494) (lf 8043681236124437119030) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761947) (lf 134699570298892) (lf 761947) (lf 761947)) (node (lf 3309861) (lf 6051252709085342334988) (lf 3309861) (lf 3309861))) (node (node (lf 123156108132496) (lf 1026930672914726936) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377182403) (lf 1144016568389910586) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391780423) (lf 137999044706330) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375445) (lf 7305793440084505690132) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 116557561364504) (lf 7969903257133114802212) (lf 1237127)) (node (lf 11611185293) (lf 14227783764) (lf 11611185293) (lf 11611185293)) (node (lf 6376005711) (lf 9150639012831959007304) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 1130514569895690302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715081) (lf 954865381221548043) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 9150485875051465343020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 9372063008604333998182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 12214255640) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588751548590) (lf 1026920777310191670) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862875) (lf 134702523645972) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 101164465651724) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 136347495612440) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9372062984415078187066) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999689) (lf 137999447359520) (lf 16711999689) (lf 16711999689)) (node (lf 3277151) (lf 7969732112650693017622) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 828752501724708890) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 15033794604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1144019866924793920) (lf 48933703852041) (lf 48933703852041)) (node (lf 137454725906602) (lf 1130525563267301412) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 1155211) (lf 1106006) (lf 7453376411968333201450) (lf 1155211)) (node (lf 1581229) (lf 139652607492186) (lf 1581229) (lf 1581229)) (node (lf 5704933395) (lf 8486529211176512684116) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 204821) (lf 116554004594699) (lf 204821) (lf 204821)) (node (lf 105016045559963) (lf 1117015864433901612) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159866671304) (lf 1130507969201946632) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162383) (lf 972852292208951304) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1035922479140667416) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 9372062982216054931510) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130493676490096662) (lf 6913040483) (lf 6913040483)) (node (lf 3326271) (lf 7969687075554907602964) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1089541) (lf 3539321) (lf 855785095008075808) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 136351656640566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 9371999937318829768768) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538181550126) (lf 138001058709546) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385055) (lf 819749699509993516) (lf 118759604551760) (lf 385055)) (node (lf 20669939748) (lf 7379517379178834346028) (lf 20669939748) (lf 20669939748)) (node (lf 51133264076869) (lf 1053967664244621398) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056427) (lf 6051198663690790535176) (lf 2056427) (lf 2056427))) (node (node (lf 84023517438318590189256710) (lf 125351037157387) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565801365676) (lf 8633913996089433210934) (lf 105565801365676) (lf 105565801365676)) (node (lf 122610379350171) (lf 1130491476795719692) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 8191020978444014092300) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 1026922976333217816) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 954865381355978810) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 134700241633302) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457353) (lf 828753600833699860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 116557292929035) (lf 7969759141945038684196) (lf 11074117765)) (node (lf 59926403964965) (lf 125357211287616) (lf 59926403964965) (lf 59926403964965)) (node (lf 13624713357) (lf 8486484168583169130568) (lf 13624713357) (lf 13624713357)) (node (lf 2007251) (lf 138001998348358) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 954863182198259723) (lf 999907975236288582) (lf 1695919)) (node (lf 105015777091735) (lf 7822284272944942678060) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 1053967672163516516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 6125039683181291503624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619751945) (lf 125359358771211) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117051) (lf 8633977046484216512566) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810651) (lf 137998105427980) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 7305631306099873546252) (lf 3260711) (lf 3260711))) (node (node (lf 123158188531856) (lf 116554004594712) (lf 123158188531856) (lf 123158188531856)) (node (lf 125908377215173) (lf 8634058113476532584506) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400238163494748198) (lf 1130493677161185312) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 7969885233938512265236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133852274697) (lf 15032582155) (lf 972867686848200740) (lf 40133852274697)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 123159530094676) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 138001460871230) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 1008922876306948140) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 1130480481410842632) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 882806691161735176) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 14227767320) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371806279240076607646) (lf 1144014369366655030) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202699612367) (lf 1103489670777962516) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473717) (lf 5682272796012252938260) (lf 3473717) (lf 3473717))) (node (node (lf 15235113123) (lf 1053962166686400536) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 8412616123096857378880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040009) (lf 1130494776941264932) (lf 2040009) (lf 2040009)) (node (lf 3375461) (lf 7453250300183650320406) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7453250302382673575962) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 136350985551916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 8634058116775067467840) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742765) (lf 134702523793446) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155085) (lf 1835143) (lf 891820490707484740) (lf 1155085)) (node (lf 1466419) (lf 16644833400) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 9150639019429028773972) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 138003608223824) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 696341) (lf 123159530528852) (lf 696341) (lf 696341)) (node (lf 105015911276715) (lf 9150620983040286703660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 134699301863432) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 954863182198259736) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 8043645209526441345082) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 134702523662358) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7010483405318030360596) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 972878685319921696) (lf 4630585349)) (node (lf 129204227498147) (lf 12482953274) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328519692063694858) (lf 8634031099575349706824) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974931) (lf 1130512369530224682) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 94563771711499) (lf 118759604731992) (lf 1187975)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731908) (lf 1144050653250650198) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007709) (lf 7231790284410349322248) (lf 1007709) (lf 1007709))) (node (node (lf 100615985488019) (lf 123159932780555) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356211759) (lf 864791189785149494) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 134702523580428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 6272586616372495335436) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 123158187737112) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 8634031091878768312378) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134568224772871192612) (lf 1130494776270176282) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293515) (lf 7453250299084138692628) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 1138712) (lf 972878685588357156) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 13422477384) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120959836651660) (lf 1035951073020133448) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023635) (lf 134704671424600) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 981884783653765174) (lf 118754638495824) (lf 2214731789)) (node (lf 135802102669463) (lf 8633941012189639344172) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 1117019166458445926) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204511772894) (lf 7969714090555602108424) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10330573015638421454868) (lf 128657893974122) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911309487) (lf 8043735279319965663286) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 6272631652368769122316) (lf 3195179) (lf 3195179))) (node (node (lf 3422855203) (lf 1035944469373550616) (lf 3422855203) (lf 3422855203)) (node (lf 15369543813) (lf 1035951072080609338) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 138001058627616) (lf 16577781927) (lf 16577781927)) (node (lf 3178841) (lf 999880487445594132) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205143286557491204) (lf 139646432641035) (lf 855785095410728998) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 14630469718) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1117009263874195540) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 1130525565414785092) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1053944576715079738) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 9150539918246993887276) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882073) (lf 1130485978969063432) (lf 66526426882073) (lf 66526426882073)) (node (lf 3547567) (lf 972878683709308936) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 15301640216) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 21475368992) (lf 9371927874227233570870) (lf 21475368992) (lf 21475368992)) (node (lf 1144037465621479582) (lf 134700107169812) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3408183) (lf 7010438369321756573716) (lf 3408183) (lf 3408183))) (node (node (lf 6778298373) (lf 136354475212824) (lf 6778298373) (lf 6778298373)) (node (lf 1035941177416278150) (lf 954868679890862144) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030211084331) (lf 1103486373316771876) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506533) (lf 972878684648833046) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 6051252716781923729434) (lf 548869)) (node (lf 125355869642914) (lf 100067101294636) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 8634031095177303195712) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 1103490771363348516) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 109960827576454) (lf 12483387450) (lf 972878685722574886) (lf 109960827576454)) (node (lf 1564847) (lf 16643981398) (lf 1564847) (lf 1564847)) (node (lf 1513254010252492816) (lf 9150566961834990714964) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798647) (lf 138001997496390) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 123158187737099) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1144008871808516140) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691760790363645214744) (lf 1130493675550572552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260681) (lf 7969849198544423469064) (lf 3260681) (lf 3260681))) (node (node (lf 2214764557) (lf 819749693805658136) (lf 2214764557) (lf 2214764557)) (node (lf 106115691389089) (lf 8486529194683838267446) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 1130522263658627092) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 6125012668180596998164) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3252619) (lf 7305649331493499338784) (lf 1204363)) (node (lf 1035927981061849222) (lf 116560447045686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512009) (lf 1053965470992777280) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324303) (lf 1130512369261789222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774698310208405636) (lf 15704342539) (lf 107764488454212) (lf 774698310208405636)) (node (lf 3959873587) (lf 139653278580836) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1053962166686400598) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 5682227753418909384712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116558232961156) (lf 1117009264881107028) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 7379535399074901999670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 137997836992520) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 828743704692031500) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1053942375476805656) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 900822185827434554) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130511268676403222) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 7010501419716539875348) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 972865486348484640) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 136351925076026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 1026930672914841672) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 1130525563669954602) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 123156845395979) (lf 972881979022901310) (lf 1433739)) (node (lf 65425170161703) (lf 7379535393577343860780) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530437) (lf 8486529214475047567450) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 8191020976244990836744) (lf 2007261) (lf 2007261))) (node (node (lf 819742003734659206) (lf 1053962166686400519) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 8633941017687197483062) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 1103490769752735756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 693631313797922828) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454623) (lf 109956934729752) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1026922976333447226) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 1130511268944838682) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293521) (lf 972878684514615316) (lf 3293521) (lf 3293521)))) (node (node (node (lf 319495) (lf 109955994812427) (lf 891802891542118436) (lf 319495)) (node (lf 95119232770189) (lf 128656283091016) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9150611991234194735176) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 16845832302) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 864793387331960843) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 1008916279237083180) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 9150639028225121796196) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 6107127827) (lf 1144040757645852683) (lf 6107127827) (lf 6107127827)) (node (lf 140200551833775) (lf 9371900852629469298742) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913288357382577569822) (lf 1103473178103300116) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375405) (lf 738667312084975628) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 15033090072) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 8634112156672061128762) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023753) (lf 1130512368859136032) (lf 15504023753) (lf 15504023753)) (node (lf 3440987) (lf 828750302432985110) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 7305631313796454940698) (lf 286739)) (node (lf 125355869642884) (lf 116559775957036) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852101) (lf 123158187917376) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176132714901618730) (lf 137999715794980) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 221195) (lf 13422911560) (lf 7969876236634862157862) (lf 221195)) (node (lf 1433773) (lf 126458467762266) (lf 1433773) (lf 1433773)) (node (lf 1728595) (lf 1053965472334954580) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 134703462858822) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1053952271081603083) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1026943871886327852) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762026697) (lf 134702523547656) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 891787498379329544) (lf 3244301) (lf 3244301))) (node (node (lf 1279072873855795212) (lf 981879282806915096) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12953559201) (lf 8634112154473037873206) (lf 12953559201) (lf 12953559201)) (node (lf 123709958095008) (lf 1130488178931875862) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244351) (lf 7305604288900155785236) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3449251) (lf 747685504442744864) (lf 1597587)) (node (lf 58827831877675) (lf 125356540198966) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270217) (lf 8634112159970596012096) (lf 14564270217) (lf 14564270217)) (node (lf 13503584176538450182190) (lf 134701315375142) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 385041) (lf 16644137080) (lf 999907981276201030) (lf 385041)) (node (lf 12550824099) (lf 139653681234026) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 128657893703766) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 5534689829625983565832) (lf 1007707) (lf 1007707))) (node (node (lf 47832447000599) (lf 119856096297046) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559227) (lf 1008908583326662710) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357895706) (lf 1103466580496564236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 7453151215494289850380) (lf 3490073) (lf 3490073))) (node (node (lf 12819112095) (lf 954865381221548056) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 8486403096093294919738) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 134700241387542) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7969732111551181389844) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 8191102056431446442020) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 12885606464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 1144024264971305032) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 138001461477438) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 7969885260326791331908) (lf 1695879)) (node (lf 11437512780695877238806) (lf 9150422824656682041388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510599237781) (lf 9371981937213971415130) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 7969669054559328321544) (lf 2089087) (lf 2089087))) (node (node (lf 18143619768329) (lf 1144034160575987723) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405495) (lf 1008916279908171830) (lf 106115691405495) (lf 106115691405495)) (node (lf 761941) (lf 137998105182220) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 6272613637970259607564) (lf 3162407) (lf 3162407))) (node (node (lf 123158188531870) (lf 1053952271081603096) (lf 123158188531870) (lf 123158188531870)) (node (lf 14295834821) (lf 1008926175781404730) (lf 14295834821) (lf 14295834821)) (node (lf 61029808136231) (lf 1130525562596212762) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7969876226739257507860) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 9060401176) (lf 972867685371740196) (lf 1368199)) (node (lf 12684992653) (lf 119860995244116) (lf 12684992653) (lf 12684992653)) (node (lf 7449747535) (lf 9371999941716876279880) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 138001460625470) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 954865384912748602) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 9371846803936382615596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 9372063010803357253738) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260675) (lf 7969741112153366380552) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 12482723864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588751548574) (lf 1035927976699150390) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025195679) (lf 138001058529300) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375413) (lf 972878683977744396) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 139646433148952) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 900825484362317888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040037) (lf 1103500666699710496) (lf 2040037) (lf 2040037)) (node (lf 3318163) (lf 8191093041535610290198) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 7453223280784909303834) (lf 1106053)) (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101460473106039095364) (lf 1008926176184057920) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 137454725709994) (lf 134701181157412) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 1269899) (lf 704523) (lf 7969885246033140170794) (lf 1269899)) (node (lf 1417361) (lf 15302656100) (lf 1417361) (lf 1417361)) (node (lf 6107619411) (lf 8634103163766457532500) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 138002266177610) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 116557561380948) (lf 5704458261) (lf 5704458261)) (node (lf 103916399648939) (lf 1144037462198173740) (lf 103916399648939) (lf 103916399648939)) (node (lf 136354476007636) (lf 1103490769484300296) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 999873890375827464) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 1116987273641295896) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 7379562422871689527354) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1103473178237517846) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 6051252713483388846100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3187075) (lf 882806692772347936) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 139650191573046) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 9372062987713613070400) (lf 58829979607107) (lf 58829979607107)) (node (lf 110621361574202983892762670) (lf 1130507971483648042) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647215) (lf 954857688062918700) (lf 122058139484240) (lf 647215)) (node (lf 20669939732) (lf 7822239236948668891180) (lf 20669939732) (lf 20669939732)) (node (lf 51133264076821) (lf 1144040757645852758) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056411) (lf 6124985639985762959368) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546404981246148614) (lf 136348502523990) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1130493675819008012) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244315) (lf 666609718046916620) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 1144016568389681176) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715075) (lf 8043735281518988918842) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603340847750594628) (lf 137998776516630) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162443) (lf 7305658332095684329492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 9060401163) (lf 855785095276511268) (lf 13221601413)) (node (lf 59926403964941) (lf 128655746220096) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832722061) (lf 8634058121173113978952) (lf 14832722061) (lf 14832722061)) (node (lf 2007219) (lf 138002266783818) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 954863185889493046) (lf 8191327255104513048646) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 8043645201829859950636) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 1117018066946818148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 828750301493461000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48930482233365) (lf 125359359090788) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117047) (lf 9150485880549023481910) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 1103464382010146836) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 720652911562194956) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 981901273039798296) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 9150566947541339553850) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007367) (lf 1130494776672829472) (lf 15504007367) (lf 15504007367)) (node (lf 3539285) (lf 8191246162823429537812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 15033524248) (lf 999889284612472868) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 128657088397396) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1026937269984608340) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 1103490773510832196) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 1026922976333217803) (lf 1812111379) (lf 1812111379)) (node (lf 12886417590) (lf 8412670155297269645356) (lf 12886417590) (lf 12886417590)) (node (lf 48934106603545) (lf 1103463281693196296) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935))) (node (node (lf 837756402512576650) (lf 704536) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 1008926175512969270) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 1130511268542185492) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506485) (lf 5903633724897170210836) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 125359358771224) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 8633977051981774651456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136354878750920) (lf 1130496975964553252) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391845) (lf 882806692101259286) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 882806692369694746) (lf 1597573)) (node (lf 127005875298467) (lf 139649520484396) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 9150566950839874437184) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 101166210834470) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887652990688889487364) (lf 1835019) (lf 909834889216999492) (lf 9887652990688889487364)) (node (lf 450611) (lf 17047486590) (lf 450611) (lf 450611)) (node (lf 6107586579) (lf 9371999948313946046548) (lf 6107586579) (lf 6107586579)) (node (lf 25233924184) (lf 16845226064) (lf 25233924184) (lf 25233924184))) (node (node (lf 10000416900) (lf 1026937272333533268) (lf 10000416900) (lf 10000416900)) (node (lf 105015911276699) (lf 9150638997438796218412) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 137997836746760) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 100061329932312) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 1008911882130030650) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 101165137092630) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 999900283084193824) (lf 1409392645)) (node (lf 129205167038635) (lf 119859250413626) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 9150539933640156676168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 909820591472197674) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 94567328825388) (lf 122058139615326) (lf 1302673)) (node (lf 34638307680295) (lf 8486322023603420708908) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429731860) (lf 1026943874973335642) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 893021) (lf 7305577260705321746440) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 123159933182042) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 8043645207327418089526) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956933029675210) (lf 138001058463756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 828747003226963980) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 1026926274868150296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868501719538221060) (lf 9150539925943575281722) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1603340847750348836) (lf 1130496975293464602) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342667) (lf 855785094202769428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 94560952975371) (lf 101166076510244) (lf 7231862348606289805445)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (node (lf 13557596300) (lf 1053965471529648200) (lf 13557596300) (lf 13557596300)) (node (lf 2023603) (lf 134705074077790) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 123157516566539) (lf 999917871914795096) (lf 5435957261)) (node (lf 100617327796375) (lf 9150449846254446313516) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 1144040764222718054) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204511772862) (lf 8191075019440519381000) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10330573015638421454856) (lf 139653010145291) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015911309471) (lf 1008922876978036790) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451415) (lf 1103469879568367636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 828752500785184780) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 1053958868151468056) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1144037463137697850) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 1130507970812559392) (lf 15503777959) (lf 15503777959)) (node (lf 3227993) (lf 81371243085844) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9740205143287027277830) (lf 11543085067) (lf 882806693175001126) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 1835094) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1144030862041071700) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 134703328641092) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 1144016568389681163) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 9371900847131911159852) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 1130488177992351752) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 999900281473581064) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 15435874328) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421881) (lf 1026943872557416502) (lf 106115691421881) (lf 106115691421881)) (node (lf 9371954918371161129118) (lf 81372115501076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424567) (lf 7305586274501646270484) (lf 3424567) (lf 3424567))) (node (node (lf 10773348923200854310916) (lf 139653010145304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 8043735284817523802176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 855774097408770084) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 999900282413105174) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p39894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e635c86b30cca19640d791f905de0dd292dce290b9e3a0a92cc6b70d6a36f46e585cf2292372287ec64d0d8243f440e475b8e2a1d6c05c816d046d1bfe37f86d8a4af1bfc8ce52559d0e493c74e51e78c9a479c3fa52538ea2494641c875ca44f489c3a9524180ce4902927c4812479493638a88370e19488604a804b014d1b9e01b86f300f6085c38080130dce1ea41f7474f88ea11e474146f78f6602e437b871e8de71d3c3ab86e70de61c043d89220a4971c6405c46ed81721c5438c86e70dda1c043d69221a44201ea924c8270f59491e133824aa48b019c0348e26a487075c127524183be085a91fc39d09ca0fd291ec6b70d66160a91dc02d049d48e6302839d0a4e10fa8e5c097239548de8a48e8ca46b1c94099523381f24892918c077000604ca917c04d010148b691480b8a44b489405c522b904e1c92914c725244f209c38c52258e36488e89a8132a443001c1f7521f811e02446df521d812a471290dc8370e4148660378080a42f019401d80e1029e485603b920d817247268e487008e73205439c51fd83f62a8a702ce051a0e101c704420f841e475c73351df8b920fd28ebc6b90d660e14169836c841f083c90a8e191c62076403391df012a48348fe86b90d660a1c1318e4b012209dc90b91d706ea0dc415e8385042a1d4c41391bf0e32035c23380b8a3af47f48ef82631c9609dc04880670d721acc0de8ea3238602e438c86ed0ea6473415e91d6a42f477c8ff8df3241a0384693804b2225475e8eb836ca42b477c13691fca3d347a43a75213833e04ca907c8370e9d477e6aa91ff1be6477c0da920ea42320e439a520f83063742906d1fd0d721acc05f80c105260dc2905c6b70d6a1acc8a484551d223a0474f8403240a3a8c904c47f0b05481e41b87a8a40b11ac03481a3240702e48cb8714a40320e438b51ff835e1ae4359828707120dc28fed1fd1ccd471e8e38183012a35528dfc6650cb201b403782ef237d47f635c86b3050e0e141b891fb817e0a6a8fcc6b90d6606bc1c38370a3ef039c04051f580aa029a8f9c0fb027d47c639391ef902a1d528f6c13300ee47ae39091e9906e1c028f3c84b1039479635c86b5239f02648e751e381ca3a7a892c09b224947863798756a3bf1ae435991d723bb0a1c1b851db809602028ecc84d100f20fc40351d7870a399a8eac75701721bcc38e51cb8d721adc8e551cf8516092a107d1cf1be647546e8819f1b6e475c7334207840e007410751d78d721acc16a838706d947560ca91d38d721adc8e8c09702f510ae2159106a39f065435c86b7032e06646e88db7012e472a8e6c1df0429472e081817ea39320dc38a51c78302060c6c68d55238b014c05351c38d6e1ad423b847323833a448a48e96a37f1ae435980cb019a0dd28dec1e5044546ee2688124a373102c74f51b7a1e61a628dac07107460fea8d9c01f006208128d8c67f0dae1bfe42486ff107720ec36051af81da02028d6c6b90d6e46ae04b817ea35312042c1436f8cee1a6a1b6c36f01a20db28d3c0d306e11e0633983cf0ab6134a37ec6fd0f01461e8c38782a34b07bc0f8866ca34712fc3ea869d0df71bec41951a18ce61b328cfc6790d31467633b918aa3370adc8ccc82b0ee320fc3b846f9905a1be43cd8378a32f1b9c8cac7c1090d464e34283eb09d146460de837101aa16028c7c68f0cde0bd4353518d8d061b623bdc84b0ef5462e35586d88ee71dcc1bd86f90f354626424918790961dba8c2c2b7225b1b048968772a30715543665181825e0b32410c8210c9945fe39f87d1905e1f423f1c7e310961cea8bec6b30d161b7a397c6fb0e5d45ee3f487f30f1545e642587e2a2ef1f8c4258828a2eb03c414d51738a5a19343f3882f104145c6274916f8f9a1f6642587d8a2db1ae41938329055e09228b5d1630cd945a639f9167905e1dca8b2c2990522035a8b1c02d005e16b28b0c12f09d5457e1458246a2bb0a24124515b8ab60f6422d449f8926127c1df80150f4220dc37251598aaa112c22d515789e6455624884bc83d307a40f39144a2a70c9c8a2809903ce0a2c124426583ce0994123515186aa0c9a8a7c06b229b03bc040514b81fe047a8a4c09b08fa0eac228514781f6047a195c6b906620caa8a2c6b90655450e05f80c30af54506359913f86661b3289ec0c301a6073289dc07107ed44e603580ed010544de3d79135902a1c9a899c3f92263175c2ed866ca25f1b043fc912d905e2102895c1e903d619b2894c07108fa0fda893c09b0d6a348c892c47f08a1448e352851ca24303b488fc1ad039544762ac8460a23706c42bd511988d2122288bc0ed035a073288ac0ed222701ac040511181da01ac2158082a21f03ec09041d58ab211920e7c1d5017e073a886c66f0d161a9a885c0d103a1442635986b50d722faa883c06b01de0212882c06b220710b4042457d9a36149c69145798afa034c2bc51018d820de441e883f0f3143fe29586c10fc643f6425883aa1f707b412350f98d3616e43fbc82b0edb20fc3fb425b84b61b043b6881b108543de331865521eb156436650f3905243c64258848a1df19ec27e869ca1db042c0bc50eb8cfa1a72874c4a5094e00ca873c69d219718fc15a50c58d620a9c19c8308a11b432c86285cf211943960f682890455438e60784f917e543865b584f9169d) (ReplayFast.packedGroup 6 0x1adc35a8e0b229211447048395074a139470283eca3bf034c06880cb018a1adc35a8e6d229211447358031072a13948ef822aa5cf0af406880cb018a1adc35c92e7044546f606880cb23794b3e20383eea51f472c0db8db3262a06d46d182111b324bbc6cd82790356364c070819500c6024405c871d0fde205c0b183d701a6034406580c50d6e1ad46db86051b5a114401892432517172411252438da618d2918c451005e05f2108c211263147b606880c50d6a1ae48e6821524863762384c0630e121fbc3ab8215001e00148f64211a51606ac0db819501a2031403186b50d724b3c13e928f042237c40a787090fde1d5c8e682152486391a384c0630e121ca4918528fa59e09f494581ab032a034403180e101b634d494792ff1ac237640a580f5239a47c4099532988f6470a108d28b239606d4332865904220bcc3599329265628da913d22704354cae94591cb036a199432c821105e606ac0db86c30abe163c5b55329a516472c0da86650cb2084417986b714554b3e94581b50356065406280630d6e1ae49468ddf01c2053c03b8701106e1c8496753278d6e1acc35c8b7d06762cb2992cde92292379a991c8150f214c8607080e31bd94c7e0ca80c500c61adc35c814f259f4b3c099528ba5164c6298ec3772637094414d5319a39606dc6d99315036a368c13e81ab1b2603840ca806301a24c6405c8715106e1c049478d5b0072055403b5319812202346cd9317a5fe34b298ac6b70d6a11cc23b8dad229236aa945c1ab036a034406280630d6e1ad435c82c5251a377c070814f00ee1c0441b87150e424a2c13b8e3726274b9c127528b836a06ac6ef814f01c206dc738819500c61adc35a928b1ae603d409a84e51cd64524736809308e602e2945c0c525154c4613b81df01221c6c3aa80b9043a188c8e18ea2a61f1acc35c828725294c3616a92a0a61703ec9835305a60a3742126c1e704994c260368142a60f01b40dd8140a60b0c1c725530180da03ec98047a5904e1e92981c06d260306b40a047b38f2e1eca97fc0950d6a1ae4131824aa5fb493405c52fb80aa099c97cc1e704094bde41c92f58e2e02e2979c39106014bc607092911bad4bbe04c92b8a5db4aec1be52eb81d60a6a974c18323ea34fa126c6b50d72026412f824ca59b052c96652e7805a05f2972c38505e54b8e34b82fca5c31a5c1804d65806e00e46b291f51a554b7e0c18d2ca5bb49cc38752db81f204ca96cc30704614b5635986b925a94b5e03792a2a5ab06d48ee52d3812208c20bdc0970d6e1ae4142829b017e05ea955c0970d6e1ae495552d186760de295cc6b50d724ae2967c0f302f91e1641f8784a59b05546c952cba51e3582964c06b009a46ba963c36f258b0a848cd52c38f921e5c38952c187460fda95fc059023d4af6075826d053547d604a80eb04da47d295dc82d0f354ae60f68289049d4ade08a811d13bd1bc63f786f0a56b36cc3698db6a5670a1411152b18d364abe360882b107e20f28e4c0b9239201e2956c0812557006c0be52a98d4a0bf2953c0bf019648ba952c06d01f6050a37dc6fb0fa94a8e14291bca5431acc35c838506d94a762ef82288fcb213436cc83f0fc90f5e35c86b50db229141eb8a570d662abc19d81c106f64a743cc43d78db20f5c9508dc5070e370a950c6d90d6e1ad445486b925410f5e1eb812b0db21ad435c8a450d662abc3328659066e0d14519839105d94a860d5817a905b20bc41647838e3a02e2328cdc52396368a1ebc6b50d72291415083d725460ada1ebd2a10d6a1acc55786b9148a0a84354876f10961e0c185833b14ae4a2451987790f3e20d436c88a90d86194435b866305ea2ab44c086770d3a13c4281850514ee2a6c53384d509a6071c1eb817b228e363a36cc6b50d7229143598aaf0d8a1b0c36c833706760d1452b8a3307260bd4556867705424a9415b87790f3e20d434e84f10b222a6a952c6b5254704544c052a19b424a168e58dc28db31ad435c8a450d6e2a443598aaf0d522a14340855f0db2213441f878525091f3e41f87cea53b20fc3c2929ca53f0a8415b529d8d6a1ae452286a925094a6e2288e6c986b093c71b4b4786ee1ad435c8b47253644225c9c0670d6a1ae48e68215248636fa5a3c6b30d6a2d1c19c834518692d1e35986b517260cec5a3529b86822cd294cc2a105694a5e73684751ce94a4e04b86b50d724a4a94ac1b506e94a4e126824b005a03448d652918356474a8e5c1b323954a3e04b928b8d6e1ae4945528d812e1adc35c80391ae64a2e07e817ca5130a9c1a2830aa50f03a490e528585420c2a424c84b10924672941c2a106161e0c42588290d3549d66df86051b9515f62be8cfea4df11dc239926ea443039c91051c5817e03148e24d5da4ea357469581811a6135760c381831ab949ae150926aa4bf497c6c781971b254a060ca8dd9032e06646df91cb1b35488e91180670e361d5405c862b043949fe1199201817248043ae527d8d6e1ad472091491c7949ee4138752a4f3366c6b58d0d24ef052c09952759a6a35840c28db8a4e7209c382414580da0512938c6b70d6a346c8a48d18a4df38a48a48e26a4db019405c9229027549ae15a9187061549a64258782a4cf1adc35a9265a2923a1a931c2b52333466434d52618b06391a92fc199033e36e292ec04d2271)) (q (ReplayFast.packedGroup 6 0x4bfc4138dd90f1e26b2592c2c5066e04ac09881bf164a03e4162827d01a2031403186b50d722e941838dfb042a075c0ec824f1be937ee0ca86b70eae1d4c3f788270e521e3c09d834b0abe1c840e38b769b730b145c980f9011e09f419b812b026206540318dfb037e2c946dc81d9042a1d5c3a987ef104e1c74394878f017204ec2b0834a9bf70654162827d1726023c03181b123da1d5c3f7871d017237cc610c6b70d6a11d423c9324964b0cdc09886b9037e398c1c8872102d22c925c9c27d0262065406880c518422e4c3a988270f1e0d2c3698dd09b732e941838db9072205a43904db99c6a09346fd4ba58d6e1ae45d28b2c86db0db41088ddf0dca04ac06892a1246234fc72783911cea04c46e2808f186a065406880630d6e1ad413f847b1b72085c3ab87ef0e3a1ec405c91ef01b639b46a0852725fe30743028e369b731adc35a85cf1cd64524736852714a10db6068812b04224a84918813123f236e41b683851bb934fe108812b026203448de92a11a7e37148fc8db8a54306c40de8dde9a7f03440958211237a48c41bb86e501a6031436186b70d6a1ae41b68d3f186a023c0ca80d30196018c35b86b51cde038c23680b90e2a1c5c38c88371072209c38087b90ea6085c2e48e750b9e39ac8a48e6d0a4e10e41ca8007251f0fe4200807aa3df034c06286b70d6a45242288e6b072a139423b83f4903f20fc40f864c9a7f09dc71b824f25fe00c4228846086db03e437282110256034403186c30d661ae48fc836d057a47bc69f82771bb24bfc2304d3f80c603e48f78de908e6023c0ca8d3ea3df065406980d1018a1adc35a86b9229211446f3803109ca093c09d8dd90e4e09dc8f791cca46339c48fc8df0a37b1b9409586650cb20cdc16282f3146f1acc35c8a37067628826b4c251046134fe6f680e301721c64413875323d930866e781b11b712e9635986b91672157c59546e5842204ac09880d301a2031435b86650cb21acc35a86b91b7a375c8fc81b105e6388c71686e50eaa149c714914908a2389c01884e5049e386c1838b2b06822f323aac6b70d661ae4993833906822f62372c2111bae06c471680d1025647e471186650cb20bcc0988dbd01a6031435b86b50d721b9470d824f049600c42288e290a4e0a54390c6b70d661ae459f8c21068a2e72372c2111bae06c471680d1025647e471181311b7a1adc35986b9060e1b945d28b9d0abe2e6a372c2111bae0e4471042118eaa1b941088721057a4a8471047218eaa1b9410881311b7a053c070819500c64b6c39088370e8a07123a3c2512389084610882bd029e03840ca92a11a7e37ec3b08705104e1d1c0e24d3f82624ba46e14211826234fc6e18385042134fe0ca814f01c2018c96d8721030620dc10887010ec20e1469f476180c61d8269fcd3f23ea37ea372c14f01c204c40ca80630dca35a46e292db0e42060c41b8e251a821c0403c91f5007638026b4c1950dca35a40a780e104fa1c226facd3b23ea37da6b4c6e502621d540a7819501a2018c6de8e2325b637d43928d39104e1e3c97f8e1b04f226b618383468dcb04c43aa814f01a21ae43728dbd1c4637d469c92ff1c360c1c6b489ac9beb04c40c18dbc9ad306046b4829523891d5635986b906ee1d5415e836d1bea1b961628e25186a1b9401b803b1a8247d470046e58262371407c808f038204ac0df814f01c2034c06580c500c61b0c35b86b30d6a01e438088370dca00541ca84510af239b42c88399073a39a4735841d07ed30d606880c50d6a1ae40eb81df18693896737840101a6032c20584111cd64b047344df586ee1ae43598755057a0db40a78e2306720d044db475586ee053c0708131032a018c1088dbd25b61c8441b87010eaa37d43b0c03b00ed1d56070806300ee00dc8fa8d38842308440a780e102620654384827f1ba10846031814f032a4b6c39088370e020384108870900ee09fc01d83f08c47060c69d43f19c96093470c421180c6053c0ca92db0e4e20543b087550e36023c07080bf01a2077c13b80b9043a0a6c128823304624c443118307037a39d2098c0d1018a1adc35a86b9036e08440988e251c5904c694781ab036e4bbc1f891bd265204c28dec6c30122024c93e84e50b1e24c2098d2ef035606d40ca8063246238dc6ec80e1237a04c405c51bda5de4c62098d28f03564bbc6ec8131237948c694781ab239648c4966814f259548c69188131251e06d40ca80c500c61adc35c817d01e604cc39388150e3602e4989c27924df09ec73a523183564c821f8d2ef02624a3c0d581b7036a06540318e711be2391c070809104f20fc405c91bd8e32209c392931e87e306dc06980c50d6e1ad435c92f124623a52098d28f042206ac0db81b5032a034c06880cb018a018c35b86b5057a49bc7168e711be24bbc070814f1c8e024413c91bd1c2a00ec0ed921700ee1c0441b87a90dca4bc474a914908a23a340188395074a08ac00a8e7d0b9204c420383f0a5e311d475152e78c0a3a52937c21101a2031435b86b50d724b9c712ce252626386a712c21124de06d471192f102c60f5c0ca8063012209e405c8719104e1eb4712932b9c5218147184e25842249bc94780d3018a018c35b86b5229211447138395074a13941f684071c4949be35b86b524dd4c661408e4a9c0b034c062806300e6) (q (ReplayFast.packedGroup 6 0x4cbe098814325de487c954819500c64b0405c8719104e1c9438a88370e8a1c04354814f25b601e40e282bd08162d1c74f8e45265b17f430182c09bc71adc35985791bc54c960c0931f1ab53756098814325de487c0ca9327263e34d46ec93251ba94c9e6cd8d2d1b2a4c968e28d6983b635a298fc063029e04d298ec1831bb237540ed82530461378e0988169066e06fc6f1818103064c7435986b91b1a362c3698bdea63b03ec08f931982864bbc96092a90262487c0ca80bf01a2032c02d80531a764b7c6a24de382864bbc9608337255204c490f819501a602fc06880cb018a1adc35a8df31bb237c496f84351bc64c5e1d28450a62b050c09880d1019607948fa82251aba01642f1820aa62304c40a192ef243e4aa40ca8063258202e438d88150f221c6441387ad017e034406583ef0b924ba6114829b057a0ddc1a352df80c602e438d88150f221c6441387ad0e2e20e43ae8407072e0fbc2e482250452075c15e8231263a0d1a967cd8b030a354a966c14325de04c4965c3d724ea374221fc605087d188e0a192ef1bb204c43118dbea58309e498c528b8e32209c3d683950062018c203928b07dd4aa623c846b1d3d308603186b70d660fbc1ce857918411ea68cb87a8a5374a8473881af1be14a3e8eb8e62a46f49cc3e252358c0a10ea21bc279060e0044009816f086e08da8fcc031044537d627286d317991bb603186ec859311d41644c2181a6031403186b70d6a3a548a484511d1a0e541d28df485931adc35a8c2108f647e2160c2c9058243f2918c6d30a4e159a8fcc479036239f28f7d1491d29477e009843a8423065410880b90e32209c3d686b70d6a39b48ef9149057a39ac272926ca3db050c9778e370262487c06980c500c61adc35a803b03b6005411983950c0a4a6a8eac8272469470e0a792da8e9f1d3c74884711d2d46f673881bb1b453a8638a80b89bf7178c103478f860e2f3a108c6b70d6a11cc23b8e6d229239aa0a1c2110372050c1b6c36d04fe0a04711436d9c6209f473a41438f1e08440d681b906da04c40ca80d1018a018c35a86b9028638c46e88df31cea3a8c8e1808f01721c5438c8837104e1c043a98dfb1c96093c0eb81e71c321d8410a815b057a399c9548ea09bf704c46e8808f032a018c8e180b90e2e20e43ae80bf060e077c6d3c23104a2471a0a1c78f042206e41b681310d6e1ad40a18e2d1ce2373c6d38e47060e37ec23a84791cfb48dc74a4dfb9b4e391c0ef81311b9e023c0ca80d3018a018c35b86b501721c5c38c8839104e1d743d682370c0a3a548a484511d1a0e541d285cf1beb4b3c73e4da78262373c047819501a6034406580c500c61adc35a86b9049e00c40eb81e708a2385474a803b08ea1b9405c85c90b9e1c5474688371749050e23d878f0262065406980c500c61adc35a814307ae36f46d3921f1b7e49d405c86052292114438c92591b920e541d288271b8e1eb49674da78262065406980d10196031403186b50d72093c97f803103ae34c4046803701721b9438a85c90b9e20dc6e48ba58e024a3a0a1c47b0f1e08440d6819501a2032c06280630d6a1ae404780b90e32209c3a98ba51b4e375c6ec824f005a47b415e81429b4f11ec3c7819500c6023c05c8719104e1eb45d28da70e3620543f68211037203446fd86d31bea149c72092ff0306352a6fdc0d11c6e4bfc0c18d409beb06542b34db98d6e1acc71b8e410da6149c6674da781a6034406280630d6e1ad435c843308a200c41ca83a5049e38e470d8d8f24f92e963c78ba49b1f173c9674ba586da08440d686c30b1e1ad435b81b908f60654031808f01721c5c41c87b90e3620543c88ba522921c5441b87c10d661ae46c786d3060e2f7a6c7ce6f1cd634fe2058484974b023c23d8195058e39b42938b938c0a10f2163c6b70d521acc35a86b90da60c1c5ec834d17d6149c29285210c0617f471482bf858e0afc87e44358d6e1ad435c84351bbd2c963028bd48f1f08440d69320886b37a418386050a4e2f52108c36d042204c40ca80d1018a018c35a86b91b1e36646d9808f0f1e4c5421a8d9b049e00c46db827f164a1b9406d9316964b034c06585c90b9e0ffc6d546e5a3aa085a21ac2111b6e08446cc827706da36cc98a81311b1e023c0ca80d100c61adc35986b5086a36b4293860519a21b4c6d191f91b26038405c871710721ee421e44358f1e04c46c7808f01a6031403186b70d6a45242288dab005e007c1ca83a50b9e369c01e840707de1ea43d5883710721e8437483bf002a12bc07b81211ab50db610881bb1b3206f46d181b11b26199432c82f306da2d1c3aa8db70f1e04c46c7808f04fa03840ca80630dca1d5c3f7871d017210d4237847924ce36b2372c27d0d661ae410a8339068229221b6c211037636643c781311b1e023c0de8da304fa06c46c980e1032a018c35b86b50dca085c6db85cf1b5645246d6847501721c5c41c875d06da366c1838605046d1e3e06880c50d6a1ae40eb81df049e366a372c1bb042206c46c980e10262363c0478d99037a368c13e819500c61d5c3f7871d01721d4c413878f0ebe0db46cd81df060e0d2411b86271b6d0db609881bb1b1e06c46c980d125fe4b7a108c19501a2018c3328659025608443728d3f06da0cdc13e82c505e62e4c6dc80db164a06c48f68d350ea6) (ReplayFast.packedGroup 6 0x47d48e28e0b04a200ec0ed82310ebe209c3758705002a01e41ca8b4788020fda4dbc74708d23a7a3a2d27d08ea392a160c1bf037a050c97782c10c0f4b046ea42c1837e06ec0b481650262050c977921f032a018c35b86b501721c5438b8719106e20e441387010e8a1cd43ae87b90e4a10d43119149058237cc9508de90bff10dc91a42c182ce15340b481bb037a0594098814325de487c0ca80630d5206040c189b7029e4c7c96d8497057a07142ff86070bfa180c30282c11cd9181e0a7813102864bbc90f8063046e2d1c0028e2500f117fe15e86a91cea1d1c5a386070bfe0b024dbcd5b1a5a47d499346239bce06040c18d791a9247d48e28d691c1110d6098814325de487c0ca8dd91b36188c8fa92171bed06fe098814325de487c0b28d45032a018c2b48435037e083c13d80b90e2e20e43ae86b70d6a05a46bb89b71d1935de0b4813102864bbc90f81651a8a06540318569086a06fc107827b01721c6441387250f5a1c5c41c875d0d6e1ad42938d77229237a46d68181030635ec6a591f5238a09446c94d7782ce05a40ca86c30d661ae46f38dab263e157c6b2c58f17bd10d60b284351a8b1adc35a93291d1a4bc48f7443582864bbc0b2856903721c9c13c83070262487c0ca80630d6e1ad405c87170e3620e440a875d0f2210d47468ea3136f37c48a4818103063a546c58d530c0a47141288234886b1c9c13c83070d6e1ad429387470da60d244db8de7229210d24dbc6b30d72070c4db47478d6e1ad48e047278d6e1ad47358e712292149c7364569a4fa149c72341658262050c977921f032a018c95481651ba236fc6b2827b017105962b4814325de1adc35a86b902ca1c9c5ea8747037a38dc73a8d771843181473647478d6e378c0b286b50d721c9c5ea86b317b2365409881bf041e18845e98d450bd603e45d4840b1b611c9e6f18d952552059c3a381bd0e4e30826f1cd950ad2050c97786b70d6a07040d7929b1c6e39d46bb8da309ca39b43028527194d37569378e368e4f050c9778131032a034c06280630d6e1ad40df820f04f637646cd8e4709ca149c98f8e410e4e114440a8395074a1ebc1f684071c7136562b492a90262050c977921f032a018c09581b9237a38dc73a827b01721c5c41c87b91aee48e47364d778262050c977921f2552065403185691cea38dc13d80b901a6034406580c50d6e1ad4108c45125160e9473441658ad204c40a192ef243e018c35b86b502d205946a281c1035a06bc94d8da31c6e39d4272827b194e18141084d458e8e06f43a3820f0372050c97786b70d661ad4610827b1b36391c2728ca70c5232a2610c7470372050c8eb92a902624bbc90f819500c602e438c88270e4a37746d0931f09ca398a3a3c569255204c40a192ef243e06540318e371cea377c13d8181030602e46b98d410e2e47d48e288391c020944374875d23d915a6954813102864bbc90f819500c64b0405c87170e3620e440a87350fda35943a381ad0362308490f86b70d661ae42b48bd902de03e495a4569a60a0c1c6cd8e470da613942b44c218262050c977921f2552065403192c1017235943a381b1035a1c6c40a87910e32209c3d6871710721d7406581691aee30846a28dd51bc6381412882311b26076c6ca4e0581a602fc06286c30d6e1ad4053801f00ae114422d4de38d661ae49678d551bea34b26ead2ef258247d495192cf1aaa0af46b5c6d30699351635986b9013a06149678d8d1bea356a610c0cb01a202fc0ca814302624bbc90f92a92582018c05c8d650e8e06b40d88d7725be1c6441387ad0e2e20e43ae833701a6031436186b70d6a35ac61093271b2609448e28d45262e11826c9c13102864bbc90f8231046a076c70c8e150c0a3812610c0cb01a2050c19b813125de487c954819500c64b0405c8d650e8e06b46b580bf0d8a02741398c21038e0a6a610c6c5019603440a1833702624bbc90f92a9032a018c96080b91aca1d1c0d68d6b013a09cc05f81b11aee4b7c6108401081a102c74d8e7909a21452610c13102864bbc90f92a9032a018c96080b91aca1d1c38d88150f221c6441387ad017e034406581cf25d20ddc2e4834907e6157c6104d778d661ae47258d9b1bea391a6b5c6650cb20794951822505da0e442f483009acb4aa40a1813101a6034406580c50d6e1ad4966845125160e946e347478262050c977921f2552065403192c101721c5c41c875d0e6a02fc06880cb018a1d1c6b28d5d1ad60c1c96f816f001e03dc1188d7704a2015c0534d6b9bb206046b54d658e8e04c40a192ef243e4aa40ca8063258202e438b88390eba1cd405f80c51aca0c1c98a816f263a004400793190462094405393110816353a6b2c13102864bbc90f92a9032a018c96080b90e2a20dc3e08d619a7e39123a3c13102864bbc90f92a9032a018c96080b90e2e20e43ae8169262a4c746b08005007635946fb8d370e8e08c26b0c13102864bbc90f92a9032a018c96080b90e2a20dc38086c31bc6163c0dd8dd5264a37b46c98d610816052c03c53258a9a059c098814325de487c954819500c64b0405c8719104e1c940c093251ab6125c9974dd58d86378c2c781bb02864bbc098921f25824aa40ca806301721c5c41c875d02d21c644139315263a15340b387250e2a20dc3e093271baa138c9978d3f1bd9)))) (q (q (ReplayFast.packedGroup 6 0x173c71546298d661ae431486d3149118a638c88270f5a4ca40318e911d0218a4203855f07d9352e6a591c1241703840718e6f23fe37b28e0d329011e068c0b28d4b1c4a09ec03180b90e32209c3a98715106e1f0435a86b7057e45248e092058d6a1adc8a481310d661ae469f91f99cd60dc41c28e54a383470474351ed82621acc35c8e759cea388a8e3c2bd06e9470613d813100c61acc35c8e2b1cde077c2e78375057a08726a5c2bf02ca068c04783071cf2352a884c3a51d3703ac2324e798da618a26a5cd4b04f237d6994806301721c5441b87c10d6a1adc8a48e9126522e9669f8e9e8c531acc35c8a4882cb1ad499481a3011e04c435986b9174a38940b292ef0ad238dc14683751aca0af41708d9b01f213949368169179218a45e6416582ca0a0c0b28ba51c4a0afc09886b30d7235946fa836d04fe39d61b883851c4137d635b86b501361ae4125825122924ca40d1808f00c602e438a88370e1a37d2712c20f1ce905967258e1b04fe05925d2cba505062e9413a81658ad205947224ba59aca2e9497785691c134bbc722840b2652023c0d180632582480a6b2c0db01c6391497f8d4e974b0cdc1b686b50d6e0afc8a4809b2652068c04780630d7202e438a88370e1a2e946b2824b04a237d697f8df51c0b00dc04f4df59a9e34e46a4840b1b27173c3764d658da64ca404781a3066e0db403180b90e3a1fbc40b85691c36173c31a4ba58136023c09886b50d72392c125824f04a2079c70c920b0076027c6aa490181721c74292c7ef102e18d2163ce970cc2196435986b90a490afe29393290346023c0318e9301c60afc13a80b90e3620543c882831c820b1c1438e6c858f0a1429382c71d2d14962f0925b17d10afe2938e9301c63a5c29085252652068c047813100c61acc35c8d93174a390413d80b90e2e1c6438d8839104e20543ae87250ea61e4415f806f120239b41ba82bd05c247fc69691c31bd1240674b86b30d720c1c369890101ae03c4301c6c30d661ae46b242bf84f604c435986b91c520afc7368375057a381215fce2903be09ec0d1808f0d520c1c3698231046e0d3430e8603057d2e9603186b50d72026495c824f1c52008c01881d703ce09fc70580b900761c5437288370b922e9492d4d938a4e3a4c0718e972652068c047813100c61acc35c80cf09060f8c6c98e4104f602e438c871b104e20543a987911bea1c9c1ba82bd1c0a38a41698e569c0b018c8e64df58a4e3a5c13d81a3060e1b4c1a682bd253a0b1e0d1827b058d364e06780c90a4e3a5c99481a3011e04c403186b30d6a1ae495c824f1c5200b40eb827f01721c644138753042a0af409f83751a5a0b147364d4588d2018c1ce8d449ab7018c6a2c40b07dd30861c28e628287050c05c4745a2ca0e148df443588da038c69f41bf8d8611820b2c08f01c6102c90241438e3249cc03d4131826205940718dcd02ca038c35b86b50d7206fc0d781b1086a499c3a28143184239c474a8ea3060e2c92610c1430e8a0594071843524ce06fc0d786b70d661ad435c8d4517aa2f646ad86d31841356e0b28d4b81c63a7a6a2c1bf035e05940718143060e39ba0a1c14302ca038c4dbd2ef1c891d1621a816501c6499c74981bf0a4e059407181b11d3910d60df81b1035a06bc0b280e302864bbc7228db11cde0c1c74f8e9d0d661ae46fa41bfa642059609886b70d6a05940df8dc922924b320dfc1650262050c977921f032a018c0df8435035a06bc0d882c11a8a02e438b871b1072205439a875d0f721fb435a86b7136e45246a586230e8a03e40b783071b25188e6db86231ce9352e71b927d1c8e48c472549b79b5638f4735862381f20c1c0b744359a9606f40df81650d6e1acc35a86b9086a188c6ad9149252e0c1c5ec8bd50c4e26da6adce910e9e11bc9334623886a050c0b28d4b037a0b040dd81bf02624bbc90f8195017e018c35b86b501721c5438b883710721c0439a875d0f72356c31191490e8a03e40b783071bbe39b4712814f087e001c03c47459b4636b421b843e8c4739ac1838622886b050c0b28d4b037a0b040dd92ef0e8a10d26a5c14325de352c160820f04f6378e8eb8e349a97050c0b28d45037e04c4977921f032a018c05c8d4b23ae06e41078e051bc6377435a86b7229204c40a192ef243e065403180b90e2e20e43dc8715106e1c040df8da1029e382421f8e569c13034c0658063072a001c1fb840100f138160b28e549bc7050c6ead2ef1c69352e38d88150fda1c5c41c87b90eba1cd490f8d4a9aef10e493e4d4b832a02fc35b86b51a96356c6bb8e6b1b2b45246c9cb931cd935de35b86b30d6a1ae4183862317b22f548a48d698da64b9a6adcdf31cea471c183825102de003c1184d4b9c6e391c725871f8da6159a164c71f017106fe0b2813102864bbc90f819501a6034406580c500c61adc35a81bf035a06bc0d88727058215a46a280b90e2e1c6c41c88150e6a1d743dc8791059245243828d2d060e1aa42a685ff1d2a14943699109265a0d32696cdb30a4e36b2382cea30a4e1d1a164d2ef0ad20c1c35b86b51d223a3429386d31d060d3422882bd23f10b0698992ef258238da0dfc1bf03760b0438282c91be51c160a192ef02ca1d1405b816702d204c490f80d30196018c0c08183136e11bc23a92671b5a35ec6a58e83029e) (q (ReplayFast.packedGroup 6 0x1d1a94ec39103954a060b286b70d663a3474886d31529352671e8c2104963524905c251013d47e6031800700f534e670d8c211a7147b6361858f02ca1adc35c878f07e1465e205846b011e018c8cb8e7103460db490151c78f5620e43dc8438a37335046108e36a32f11ac047806303420db46c74e7588d612125d2cc2108c105965d2920b02c9059e05c9229026905960b286b70d6604c40b385829caf058c35986b9032e497c6ef8de385c20dd26a7d1ff1cdd34d635b86b50eb7026c228416782621acc06a86b9174a059424091f902621acc06a86b9174a059c7378371070a396a0b3cba502ca11fc69a81671cda475c72b41679a9e34d45d28e2502ce09ec205846701aa033c04780630c0a378c11281d7232e1d6a6f1c6b90d6a102c2f58bb09a9f119c0478ba51c4a059c13d806302da363a69acba502ca059c23f80d502621acc35c8d351a9e39b41b883851cad353e0b28659090219842f08ba51c4a035409886b30d6a1ae43028be70b9e39d269acba502ca38940b3827b08fe119c06a808f0262018c35986b902da02e438c88270f5a1d4c8f681df0b9e351410e91c71cd9059e5d2816725de378c71b4167974a0594712847f08ce0354064808f0262018c6a7929d02ce308471b8e1b23fe09fc8dc92810ded059e5d28d4102ce47fc0cb8d34a53b1b0c04e84609a9f1acc35a86b91c8239b4125829506e1059e5d281651c4a11fc2338d3b1a7209fc0b34ba582ca04c45d280e31a9e48d294bd24f1bcd4a3e162928b8c0a2cd291ac55d24a939ee2408e869a9f05945d280e101b6038c6a7809524ce0c1c06c813100e61adc33086590d661ae41f192350afe49bc73c8e9f0bc237b471584550b0e173c73d8431175d49be037828501ad48d60b2847f246939e67498e9f0c0a39e2933cd4f1842391291acba501c6036c35a86b91d3e3a4c6a78c211c8a0c1c3028a448bff1cd43ae87b90bfd39e61f186610cb21ad435c8e791c5539ee20684071cf52e9635b81650d6604c49048ba4a40b10442424d4b81361adc35a8451074a009414280d71a6f03ac0ea4ba582ca04c435b86b3174a119c2c14ba59a9609e40d08165011e04c403186b70d6602e438b88390e6a1d743dc8ba5240a17fc69b5205974a059409886b70d66354a15fc1a1011e0afa6aac4811d2117f63ae808f00260e7c11b854d0bfa43fa5d2cd4b04f2023c0d0806301721c5c41c87350eba1ee45d285ff1d26102c04781a100c6480a2ffc1a1011e17fa5d2cd4b04f2023c0d0806301721c5441b87c11749352e0b28d4b0d6e1acc09892089a9705940988d551a960a040d08165011e04c403186b70d6602e438a88370f8248d497792051ac34bbc6b05247826248f291acd4b050206840b28167247134de8d48e8282cf026404780630172059409886b50d720a0c1268c210496093c12881d702ce493c38a88370e1a023c7028d4882cf023c03180b90e2e20e43748d37007648d4714839d02cd48d603192349a6f1c5c41c86e9011e018c7058d37073a00dc0b352398502023c0d0806301721c6441387ad02621adc3598e411c3646e4902d1a91c7946e62e78d451c89352e0b281311a963556927874e9a97392c04c92b9066e0db40d0808f0262018c35b86b301721c5441b87011a96354e8d48e909a9746e404c813100c61adc35986b50d7201ec01b803b0b06355470c80d5248d0fc638c88270ea6392c04c92b91c620cdc1b6813100c61ad435c83f1050607641278215004600b415e82c5027e36da314c2c50e110afe07c82c524d9059635b86b502ca0afc8a48e8d1a9648146b28e710c523a8c6a9827b08f2023c03181df246b173c3724d65a40a023c0d086b50d6e452491a8ea31d1a11e413d806301721c5441b87c1090e3a726a5c1651d461ad435b82bf22923a3423c809b011e391c95c8e2d04fe173c6b28d4b1ce2068491c4d6582ca391c1418d64a47348d435a86b722921bb474652358d6a1adc8a48e8d08163a7215fc165057e48160718e9ca38338b475186610cb21ad435c8e8d1cf31784734c5cf17cd308614192fe857f059474a82bf184239c26a9d28f1c5930860b281310d661ae41438c2106e1352e047813100c61acc35a86b901324ae41458e2d049e0dd413f81d7057a08543ab87ef0e3a02e4314c19723fe37c215fc1651d4611d4047806303420a0405c871710721cd43ae87b9057e4bbc2ff8e46857f05947518475011e0684031828101721c5c41c875d1c5a0afc7238605060e077c11b42bf82ca3a8c23a808f0342018c14080b901321c5441b870d02ca023c35a86b905064bfc1258d5304a238120b3c1670029059615f81650c52352c9059329011e068c0b282bf0c52352c712827b00c602e438a88370f820a149028e6f1beb475c72d4d8f81721c5441b87c11a7d352e0d1808f060e0a146a580e31cf23a7a6a5c2792652018c05c871d0fde205c38d88150f2201bc6fa86d3069a0af431a85c904512fa6031843581721c5441b87c1086918a60b282bf1a9618a45f480e3050e39ba5f4c2bf02ca352c314809b0d6e1ad406a8451074a0e5413a93290346023c03180b90e32209c3d682871c4a018c3938e231b1e39a2314c09b0d6e1ad406a8451074a0e5413a8659229219842f093290346023c03186b30d720c1c31480b901c6499c74f86d317d2) (ReplayFast.packedGroup 6 0x23d60b2808f1d46391c6b2843f1d29084607b83f1050a4bbc0378165011e018c35b86b50c0e02e438b88390f721c7c71b8e25087e39b404d82108e3f03dc1f8828525de01bc0b2816302621adc35986b90e3e03c406b88f512a21b4c982471f8e3620543f6855d02ca1c7c8f6494d812a026c23040f787e20a1497781310d661ae407b833723fe0dd48eb8e57057a0b84107808f00c638d413d80b90e32209c3928da125b6053c6ee443f873a10fa4a2c3f123ae375239ac6b70d722f3a07bc0f70e6a068431184811cd51cd607b83f125de181c0b2808f00c61adc35a80b90e2e20e43dc87350e8f38dc7358d951c491cd61f892ef0c0e023c03180b90e3620543f680f702ca1adc35986b50d724a8438f8231060e2f545ec86050c422f4c2ef8e8d08fe3a0a118ce47090238f207bc3f1026203dc0d0819f0e8e368a07bc3f125de181c0b2808f00c602e407b871710721ee41188e7108fe39b41ce843884630fc49778607011e018c05c871b102a1e4438c88270f5a1c5c41c875d0e6a030c142806f02ca0fcc183816f0022003c6ad82310b92094497443f38e2a20dc3e08d6081ef102c1f88165011e04c403180b90e32209c3d680f71c4a0fcc3a3c7471c9d0fce35b86b30d6a368c2728ca707e6188465440f7811e018c05c871710721cd420580c307e20a1403781650d6e1acc35c8945060e2f6496f8ba902de1b4c74080f301ee363402d83cf0241251670483f08e8f01bc16c92b3005a051a311c1a1034639c21f8c13107e21d1c311820f265211e492a462388ce11ac91e86228e8f0fc409891ff128a25340cb92970e8d25364a283f1041e1ae414381310d660dc41c28e210d720a1c09886b306e20e144a6924f1ca9253609886b3050e1ae41ba82bd23fe1b0c2c7894c961704c435982870d720dc41c291ff1bb92536047806304fe059435b86b30d6a33146608621128525161f881310d660a1c35c8371070a47fc4a281971bb925161f8820f0d720a1c09886b306e20e1471081310d660fc414386b906ea0af4047806304fe173c4a1d22701711d1e0d181971be10fde13b91cc87e30fdc1f88e6e8e3b389471186b70cc2196435a86b907c6173c2f08943128a33345e980d7050638dc147822f16150fc60b281310d6e1acc1f884670b06119c35b86b526523a8c23c847523de25321f8c3f107ee491c0b286b70cc2196435986b50d72032406a848108fe3a7c73d8e2b1d2617842e78ccd17a6333c302833b2472306c21bc29504950fc61fb8e2b07ee1c741b681650d6e1acc35a86b91a920f8c8a483f1086e0c1c5ea8d6917b110de74e807102ca04c435b86b30da6254421b80d70506391221bc0f124ce060c6f643f18342023c03180b90e2e20e43dc875d0e6a05941f884370e8d35261fb816502621adc33086590d661ae42f0894d1d3e173c4a18bd3199e0c1c36992811c8d1c760d083f702ca023c03186b70d661ad435c80c901aa0db405c8715106e1c0474e8e9f0da62f641838e45049a093c707801d005a1d8408a811f1b0110de21b843887ef0fdc38e8467248d1c7638e8e2307ee04c435b86b30b060594047848108fe39ac7128e6d0b9e0e748e38d449a7f20e43dc471d8e3a2d1e235846f08d21d1a38ec3f702621adc359871d0b051d4e04c828301ad1c760d083f7011e018c240836d01721c5441b87c10e3a34fc713471d811e068403180b90e2e20e43dc8715106e1c3423f848101aa03240b286b50d721c742058d551d0610f421c8605000e352238ec08f0342018c05c871710721ee438a88370e02196433084810bc211fc06781650e3a3a0c8fc84388e3b023c0d0806301721c5c41c873502ca04c435b86b90e3a0c1c0b78bd301e603e42e781411b6d1c7604781a100c602e46c983f087ef059404780630d6e1ad48cb871d0c460fdc7388e6b034601c48a48e6d06da02e438a8717106e20e438087b908720e545a391f88c471adc35a846d08d239f21fbc71d232e0594098836d129a1ad435b9149011e068403180b90e2e20e43dc81650d661ae46bb83f70ea60c1c5ec92a30342023c0b2871710721cd4183816f01e601c409881410c451d4e38b88390f720594047875287ef1004038839507ed35de35a86b722921c5c41c87b902ca023c35986b9257235dc1838bd9256a4a8e21f92a2a56b04c48f692b51ccd35de038871710721ee40b2808f02624a046bb52b98e2a20dc38091f8a56b03c494e494d8d6e1acc35c8e8d1d221b4c5ec894d060e38f4940c28325014aa603180b90e2a20dc380807b000a1b92940c6b50d720264125920b852e035a5c9c0f103991c768cb8165011e018c35b86b501920354233871d1ce239ac0d191491cda0db471280b90e2a1c5c41b88390e1a1ee421c800724162e4c71b520b8d6a1ae4610824b2416350238ec467232e059404780630d6e1acc35a86b903420db405c871710721ee4940914925421c743a98307087e2f64951c6d31d291d4e3618439174a49f238ed19700c60594233808f03420db405c92a125021c5c41c87350e3620543f692a92546100438e87ef102e1c644138753019e0e54008801302de0fec2e4821d068a18d2950c71710721d7439a81a1011e1d1c1f8843725414aa60d084671c5a1c7c71852a38e2a20dc3e08467090d4a8638b88390f72119c0b2808f0872))) (q (ReplayFast.packedGroup 6 0x9ec3028e6d22921144735846708fe1d547378e710816069c8e4443587e21c841418e3687e304c436186b70d6a0fc437392ef23a610d404d8451221249ba373c3f101ee04c435b86b50d721b9c392809b229211446e4802f02fd1c9637383f10262474c07b81311b9210d403892808dcf0fc409886b70d66160c32c866107c617841b683f101ee04c403186b70d661ad437b86e70866026c228802f072a0e948d68dc71ba2373c92c840708f21b4c1f789670f5a209c38c875501711b9e09886e723a61c92373c0f70dee0db409891d301c60f8c3a780f71ba236f46e585cf02c910d607b92ca87e303dc1eb86b70d6a10d439a86f70dce4bbc96087451d3e391430283f08e8b033c977872523961adc35c80c9026205fc01680f30e6a119c95982bd0eaa3a746d88e4509ca0244936472581ee3732373c0f7086a1cd437b80d5019204c435b86b50d720db43738dcd239605fc01680f301fa093c93287550e491cd606a80c901ee0f5c09886b70d6a1ae474f847f1b9a3a4c0bf8605005a093c72246e78cb219841f185e1086a03dc3598e9f1b9a38ac74e85cf23961b4c6d884e5196d10d623380d5019e032407b813100c61adc35a86b901c610d43a286f70e6a4bbc96086e7239605fc01680f301fa08944a88433229249f46d58d790122052c05c92b30e320af48ea49518bbe120a39ac0f7086a1d1437b836d0e691d1606a80c901ee0f5c0988d55249e11fc3a286051d051cd6071846701aa032409880630d6e1ad435c86e7239605fc01680f301fa093c3928433229249f47138dab1af20244162814b24491c9623380f707ae018c39a809101721c64413872512a218147148dad161635ea4a8c0631b6e36345858e308e6b119c06a80c900c601cc39a8e1b1b36024c16280b9245249e2373c0e308ce035406480f707ae018c35b86b50d7237246e8914924ea372c1268c210496024c6dd8d3104a202e401d924d013d10d606a80cf019203dc1eb81310d6e1ad435c86e7239605fc01680fd049e4b0421a82250b92254423f8b470816038c23380d50192018c0b287351b5a35ec0488039029647224a8c0f70dee1ae406a86b501921adc09886e702fe00b412792c101c6119c03189510d72035435a80c90d6e04c4373817f005a093c96080e308ce03dc37b91cb0d66392c7238d9b0da6139449c8be8886b1ae406a86b501921adc098817f005a093c07e80f3239603dc1eb86650cb20bcc21a847f136e2d1e0d28db71b5a2c963028d9a936f4b04071846701ee0f5c03189b711ea024405c8719104e1c9499580630b9e36dc6c68b0b858a49da4dbc3e30cb219842f080e308ce035406480630d66059474b8e290e6a36b46bd81df012226da21ad1cb0cca196417986b901aa1ad406486b7026205fc016824f01fa03cc071846701ee1bdc21a80f70dee0f8c32c86610bc24b0403186b31d46391c7168db31b1602442e781df136f0b140a59223172110d696080e300c610d447a89518122363a47ace4b0b9e386a21ac3e30cb219842f092c101c6018c47a8091086923d63598e4b1c36366c36982c517211b9e20580e308ce03dc1eb80631ba20a0437392ef243e49d423f88f48dcf03dc6e882810816038c23383d71b7a173c373927508fe2542373c0f700c630843738d3092a303dc6e88dbd0b9e0f8c32c86610bc20a04071846700c61acc37b8dcf0da6259c21a494584fa386a47ac6f724051d5607b813101c6474c6e64747a40e1c02390c0f702621adc35a86b91b8a38dc04b87208e8b03dc09886b70d6a1ae46e487211c791cd607b81310d6e1ad435c8dcb1c821c8691d817e8def06940d48db32396373a0b2c06301261bdc6a240f782ca03dc0708b0a841f388c71286b70cc2196435a85e11cd6173c666416581ee038c06d81650d6e1ae4737820f24cd15fe3aa872087e71adc35a8e7c87e33a1c8a48e9284231b4c2e78cce841f0c1c51f40f782620fc497780f708ce2d1c108932907e6389423a820e87e74ca40b28131246a1c7a108cb4708ce11c423b820f8d6e1acc74e8e931a9615fa07bc3f1050a04c407b820f0342353c72b420f81ee0fc414292ef011e04c403186b30d7208448ff8375057a0b841078e4504f602e438c88270e4a018c6f691c31b61084610880f707e24bbc0b283f31cde1d1c72282c11d3d0fce73d8e451d3e39bc38f82c18d6e1acc35c83070da62f62108c0f707e237d407b83f125de023c03182c10c0e02e4737821112a10b0607b83f125de023c03182c10c0e02e4737871710721ee407b83f125de059404783f311ea11fc74f843f1d250b0607b8e6f042303dc0b286b70d661ae4108830717b21b4c74f421181ee26dc1f840f787e20a1409886b70d6603dc10881a11cae47fc2c18622842308441f880f70582475c9238e62858308444a283f102621acc14286b906e247fc07b81650d861adc35a855d0b1e1cd43a28295129608bc461421181ee0fc4098821105821d1c738924f1cd51d1e977816502621adc35985830e3f1adc35a86b91d1a391c7519149060e2c9474a42c1811e018c1f88211058202e438b88390f724bbc0b286b70d6a1c7c3a3421181ee0fc49778165011e04c403186b70d66084430380b90e2e20e43dc89511c6e3894738843f0afe352c73649518e2e20e43dc83f125de04c435b86b30b06) (q (ReplayFast.packedGroup 6 0x65416343058106199432c817f05e604c418281bf817e032c0df804b0bf90b1e30082c687e703dc693857d1a46340c1608d0d1842060c67a43f18a4e10d2118c6d31989084635a86b91c82092c14a8a371445083e2c8857882ff020c35a80d1017e032c06286b9035a05fc610824f003a020407b8cf50306340a0bfc08303761b0c0d6858f017e032c1f980f70afa1e3c6864131811e020c0ca92450e9e0db40988e6d1c4638947358c35073a173c0bf8da301f2083c3028e37237209347008041002a1ba441c87170f5602e491f80dd2535083e32c8e231c4a39ac2e786610bc21ad435c8be882ff389409581ad237a377c293820f0c0a060c8dc41318cb2020c33085e101a2031433286b30d6a1ae40988e291d2e496c0bf82f31b5a0b145998b91060e0cec7208437168905fe36186b3035a06ec2c78e950da6337a098c08306da196433085e10e9e491404781950cca08441798131036206fc04e8c21046205fc1f886031a710fc616286d1060e366a0bfc6b50d7205fc183928a860b03dc6868307060908c632c86610bc21d3c04780f70d861ae46938e311b6e3a7c7488df3260a0b1407c80e5166649b41f58b27085a116a098c2110d8604c45d282308423020c06880c50d6a1ae40d681bb04221c641f882318462391a300c0ef004600742fec42701090fc61f8824e858f03dc69384751a12019c16343f181de0fc2108c6590cc2178407b86b70d6634246938d190afa08446914083810615fe61081be87e3008c00e8080858f03dc6848d1f1a0e33d413e804101be05b697e809e8107198432c86b50d72020c96581a10c4639b47118e371c4a493c30285e11cd6083c2e7816d17cd020e90f80f70d6e1acc04192cb058e18041f88d151cda38943028e4f0afe1c142c183e387c61c9c2fe47058902259a2bfc0ef25390fc6332865905e61adc35986b9060e0fc47148dad1d2e0b1459c86d323523a521f8c30707c6199432c82f30d6e1ad435c87050afe1c745ea83f10c0a0b14718471d87c61c1435b86b30b061c722bfc6650cb20bcc1f1848112ce1c7438f857f05820e44733471d8a4e34b41628e2c8e0b0c1c35b86b30d6a1ae45968b350a4e18146a98ea28c030b1c96586590cc21ad435c85e10c02306c73646018cb219842f082c72596199404182f30d720c1c3008e291b5a3a5c92d82c51665180616392cb0cca196404182f30262180491e46d18d6a1ae41628dab1b6e0fc47344601860e180418246039c5626dc6eb46018186033c2b4c6c307e7118422d804b22050c1607b86b50d72342467e928f1a4d04c618386650cb20bcc38c81310a4e254475142c7a596199432c808305e61adc3598e371c82386c6cd8e4b058a05fc1f191a90d6e1acc72385690da62df20bfce4b0d6e198432c86a90d661ad435c8e3d0bc223d45998b7b17222e3c18285290a461b4430085fb21f904c635b86b90afe2cb45e18391136604bc6d0408381064b2c4a2875501064b2c09882c7249e0f8c0bf83f31cda1c9c71286050bfb1b0c35b86b50b1e33021f9d24f07c64b2c90f83070bfa1c1430183f28e0b0c1c92783e30d6e1ad435c84750c0a23e45ea85270bfe37c441c87170172039492a45fda49e0f8c38284358d8617f2163c945058e448403686650cb21d12163c6590cc217844a280ef0d6a1ae41638e6d1c4639ac712871d0b9e18145a342c78d6e1acc18387ad1d2e0b1c36984348f5b1adc35985830e330c1c35986b50d721c643028beb0da6470238cc6c31d46149c2fec58f0f1d04c604189450eaa020c4a28467018601b40bf921f0d6e198432c86a90d72259c2ae924f248a17845928e6d1c523a0c39a8e97060e173c05c8bd30e2e1c6441c88270bfa1eb409883ee964b1964330921f0106259c92785e10aba05fc35a86b9164a306e7118e6b1c4a173c3028be9841e2d1e0b48be6964b0c1c5928e7924a92c9618386590cc2178492284670d6a1ae459286050bfe2f9c41c8717017203946eb85cf1bcd2c9623380c31c6237cc0ef80e501721c5c41c875d1b4d259e4b38e6d16173a5474b83070c071b4c30149678d86163c233817f12ce39c47168ea31be23a7403389b781ca4bdc2ff49678d6e1ad4293878f1c4a1814660478f8d6e1ae43c749518c0a47024a2c0f70d6e198432c86b50d72342468a8d1b1a4e0c1c3028bd50afa493c2f08e691a311d161c882eb027f1d1409f475580da05043a2c01b235d1cd674980e51bd11b9e07b8d0301ca347a041c06d02fe487c07b8d0d1c8236fc70d80671c9611d404186e70d6e1acc38d88150fda49847208e4b08ea36fc9188e36810703dc6868e411c9611d470d806700da05fc04186e781721b9c72242319c96198432c8e3d0bc223d46dc408381ee343472584751c36019c0778e3700da1c6438d8827102a1eb43f6873504620e7447a83ef0802020c00d81408e6b11d4918472581ca3912044c05101111c8606b802702811b9e06f8d3b08a3012c8fb417f82fe09e413b8e2282ff251471b41318802021a07bc13123a605fc22881310d661ae4146837505a603dc6e14651a5aa4c3c1c282ee88a305fc07b81310cca196435986b9050e0dc41ba8385250a0bba21ac5831d290fc65928db682ff03dc1eb813100c61adc35a86b907e237143288e25012e05fc946802f01fa35cc0a584350122) (ReplayFast.packedGroup 6 0x193237ac81d0c9912863e584a0802b1bd400a46ef8dde0052375c6eb00291ba6374801487ef019c1fb478f81f20194909476380de4aca3aec09922b91d5e04c915e84cb0264132422380de088a30ac6b50c2908ae037822a844f01bc113422580de0892114c06f0451093e04c824e848f0264123424981320922125c09904951d3e04c90fa8dc71acc37146df8d661b7a193c6b9064d1b7635986dc8dc31acc37044d58ce613522a0c6b70a81150e35b85428a8b1adc2a2453f8d6e14fa1fcc07107f1051e0368146810f01ac04340a7812a029a0a0c06d0281171e33885c689b719cc26d44d78ce6135a269c67309a5136633984d88c2f1ad430b46198d6a1862309c6b50c25021603580848d4f19bc353432d8d720cb2194c6b906510c9635c83248e8b025c8764179812e05e20bbc09702ed05f604b817c8a8f1adc2a343fb80e20fea1fec07107f902c621980b08def068437b473581ee49c2399c3ab2251013e02791068e4f0144888472580de439238fc0f71a4d1c7607b8d228e3703dc690471981ee347a38bc0f71a351c5607b8d188e0b03dc68646f181ee3422368c0f71a0d199607b8d028ca303dc67e462781ee33ea311c0f719e9180e07b8cfe8bff03dc68a445180da11422bfc06d23e515a62d480328a5306b40a2413f80da06b409f4451809646ba1ffc1b103950fce3e0848887c706c42c381cc87af01c41ff434b8362160a182c4cf0251083e2c381b10b0105ee3f787928163020433286590162472c32840b182f60204058820f23fe03bc8df8304841f02048df8450837f1e5c3df417b849a02c62bf86b901020a1c359838506e202fc06585690162020435c82870d660e141b881bd017e47fc986925f037e024c07b8d091a463434239827703be0a6c128823307c61d72058c57f016102e641b873281631ae404082870d660e141b880bf01620a6c06591db0d8a084413940b181ee05ea041c0150de21d5a040c083252202c4041808101ee3454955806f2299020604180b100de02e4959802d235a058c1eb820f003a02fc040420f81624bbc07b8d1b02f734343028d26817302c40378083017203bc10740b98162020c07b8d1b1a4e03dc9778d0d0c0a11d413c91cb19fa0194681819b01261b9c05c871710721d743dc834b02f609448ef823286971c6c40a879104f203dc681819b057a0ddc1a586d31a4606dc8e940b181064a44058424d81ee3442058c083016203dc1268d14858303f401940b1810602c4126c0ef00d6083e04b86b70d724ab20dfc06500ce3662058c16307ae03dc6848d1b1a06019c13e80930336349c23a86051a1a4a4c1268c2104a2341c67a80dd008205b2041c08325de4b2c1078083016203dc68a80ed037d08d60d8858a841f02c404192ef0c0e083c11a80f1050a01bc1f9801d044a17ac0434235860e4bbc90f80f71a36349c16081b1249e34641ce80f71a4e181423a80f1050a14a414d8251046a1d8c3f787bd087517f60d680d68a5303dc1c88d10841f020c05892ef01ee1b0c686820f01ee4bbc68683f381e248621f8c46908ea3a7a118c0bf0186160a107c04b00a2118a058c0b1010603dc68a80ef037f01bc2b440b1846202c41f880f71a3603bc0418e9725de39040d08607050a487c749873508de02e40df820e87e301940348dad0a523a0a107c0ef050a1c5c38d8839102a1d743c892d90c064c6a0dfd2ef1c8203dc68d806f03ae076c1128e0b009e06fa058c23101064bbc90f83f107e617f405880ef25de181c142806f0d861adc35986230c0a17fc41c88110c621724112801d010a10bc1074623a3c637ca2fed2ef0e4a37621f9c08325de487c11883f101de0684303806f07e60c1c3118627090217f421385df003e0fe2313c6b50d721d3c05c806911f218147484623860e03bc142806f0e2e1c6c41c88150eba1e44301829b04a208d496c81d703b608940df804f0c0a3862301c30701de0684142806f06ee0a544d692e9057a06fc00e92b287e74bbc303828500de392c722847507e638f430085df04490fce077806901721c5441b87c109164bbc0378401080602140288e3887e30684977860701ee1ad435c8d271a1a11d4302830711f217fc1f1c8390e2e1b9c05c423181064bbc90f806f01ee1adc35a8623046234547368e371bbe39c407784730a4e38943038605128e0f8c735843f0f7220e438b80b901ba476c6a0423181064bbc1188b0b1c8108c604183f30c464bbc90f821107e208c46f880e508d2180a1f8ce9d07e23912301c6c30b1e4b0435a86b90c0608c47518e47060e18140ed88f9240208da118c6c30b1e1adc359852707e208c472546038d6e1ae46fb8e15060e149c5e745298376493a291c06b009e021221bc5290a4643f221ac0e903950b0607b8d0d0afa0b046914305a45e3572163c04b037f17ac042417f8e3602e2098c04b00d647da041c6b50d72020c06280d1032a04c46e28dcb1b7a024c033827d259637441268c21049611d46dd8d3104a201040b680df1b9904c6041817f026203dc0df8d148423013c8a7417f8106034406286650cb20db41638e2902fe0bcc6d682c5042238a40338e97011e065435986b50d720c1c0ef8b39166a1b4c31386211d2a08740d887570fde1cd43c142c78d72020c06886b5018a0c14127824b04a230841268131011e))))) (q (q (q (ReplayFast.packedGroup 6 0x96415d515f8d56187431091b083e707cc0fa866ca2bb079411251538b0e160268cc3a31a31454607883910535453604984730fe5451e0da832102ed44ce33f86d6a25303c40d780d6a24f03c4890c1b101ad44468518411216944267e284111f81441614186130491440e141825f21f7079c12350f3835e3a5a876c1af050e0e241b54849909220a23fbc7f70d3543962cb85bca1c73a4406b8097228935a66b483ec9d473ccc0a98f1a8fcb1f942964ea185ee1a9a74fc0e91e613a7602c81249d2f0a1c1b54e95850e0a6a749c6050c653a4604c828b01ad3a3607a80f91e393a1e374870282cf01940b34e8380ba3a062e2820a9cfb03540618225003a021273dc1b30206051a71ec47d1c7939e60cc922d027139c60da832105160daa737c60b066e08b41924e6da2ce1e6a735c34f05520c92734c34521d643cc8c54e678b2a16e2731c55709a504a607e8176824704a400d81229caf1fac3a18dcc9c9f0f3c26d4e4b89461e02723c28b06e5391625184d29c8314347164e3d87560fe271cc7f9101138de15c86490b7938d614f8779056938c63ea87be9c5b154c25184d49c57186c6d64e298abe14ca713c4a309b10c3619d830c9c471ad43664e1b89460f6426c4e198f5a201430647678fe21d9a70ac3d90b8d383e3c38e0ba2ce4a7a704c64b056d381611f832a9c0313c42c54df789ea468a6fac743032137ce2cf86129be31554225853e8fcf1f9c6f6c7d1097d37a633b869c9bcf0a2c1b84ddf8f461f0a6eec4a30a7d3766147920a9baf0cc43664dd58a9a14c26ccc54b1b31373e95d837a9b9b04740c84dc7862a1b326e2d2690e75370e11f86149b771b0431c869c9b731ac441d82a124d20c3a6dbc23f064936ce1aa86de9b630a841874dad812602446cd4dab905a20226d3d2af0d3936866d087e69b471a7441587cf023a12fa6d0c82d0d39366e2cb860c9b33124c2984d9585160c8494a4d9380ce1ec492491e12496002c10b4d8f812a03a406b4d8d803608126c5c6cb08b536062aa85449af70e8c20e913a869b0c1c1a64d798eb60e940ea474787de1d1c03d4d778b4a184a6b9c03d080e0fbc6b4c74700f135960d9810302ed358629d87449abb03bc6adc051220935560d282c50265354e07e81ab02ed353e06f8043013d352e0bb91d1021614fa6a4c1b9028115a62d585689a83014c094855b0ce634b269dc0f1039534e634986dc875f0ebc1d6866c9a63156422d4d2d871e1b32693d115035a006c0a04d23850e03c41c4829a928703c44a14d2183b21d848f482149a3f014c8a34d1b884a021268cc41f07f13456075921c9a2301b40dc80d69a1b00b408f4d0987161b32683c2bd0289340e20a8cff80f2122e38587c9091517f603685fc99fb03440e54cfb81e2333267ac51f02dd333e0de836a999b0e244a14ca984de1b32653c373055245121a9c35301ad30d61cb83ec98430504017913a98370e9c1f04be989020f5a5f3c48107f92f4e2cf861897870e8c5d2c48122752e3e1508308891b1f242464b7b8ab613525a3c2b50ee21e641bc4b45a4d220ea59cc3a322752cd691b848c966719bc3664b2589ca04ea585c2b1023d28de2e483d69447156c36649b7a4e601ea4d9c6f50edd26b61c382f683d708140f5861884e301540748271014d259e0dc814492a30e8c1f049478d821e741bd43a787520e9c336494580ee47ac3c74943835e072a47cc04d222523d607d92a70281212e07d8140908f108c1fe42f1829e1e3a174c2e90cbe0bc2422c47b248505b6046816c8dcb019c372484380ce250a37fc6ab0dfd127e33e9282893b127424f484180e244ca0b2c47102c91bce03486f2907f066490b483d81c6481241cc46d091510fe049843e857f09f415f48378d56495a417c6b922a5209e8718c28858f01ac163482583324c7a411c46b1ab520860468e04903b1ac4935481b8d624a222bec0f70af9206602c8204902f1aac8c648158d724542408c6b7224d01ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e8c1f1ab4307460d8d5a1832305c6ad0c15182635686088a671abc299452f8d5e14ba295c6af0a5508560338214813f023404f4233812208ca0b7c08f02dd0fbe03483ee8877024c21d43ed80d20fb21fac06907e908660338218843b019c10e421780ce085a10dc067043504ee032813a826b019409a413780ca04da09cc065027104ce03281328873024c21c443d812610f211bc091046d1b5635586d486131ac418445318d5e14c2296c6af0a590c3e358830e861b1ac4186430b8d620c2a36bc6ab0dad203e036922e901720bc4104801905e20023bfc82f0efd1fe641787f88f7320fc3dc4769907e1da239ec83f0e791bae41386ea8fbf209c3ef474b904e1d2a3f9c8371d411ede41b880e8f3f20dc3db479d8f3e1e723c6c79f0f191de63cf87788e871e7c3a147318f3e1cc23f4c7f30fd11f563f987d48e831fcc3a048059036202a401c81b10051ed640d87b48ff7206c3fd46f590961bd23f8c84b10091e5e3cb88188fdf1e5c3f847c98f2e1f223d3c7970f4d1fb63f788168e9b1fbc3a644a1902a12823f0c8150fd91f2e40a87e08e9320543a446e990721ba23d1c8390f451b0642386c08f7f211436047b9907a1b023d6c8430d811e4e42086c08c9b209432647919046) (q (ReplayFast.packedGroup 6 0xe2c180528f8b2a16da946c27d0c514a2e3b882ba9fef3fdc0a79036a513101c850500f8a7a11827aad289201e06147aa5289830e06047a152858c9618fc274528388b232a2940c6770da949f62258612a4f309bc14d52778676467293ac39d087149c60108017023d3b464158eb18ee20ad2754d2c50d3d3a9e7538eb31d4a060c7584ea79d4e3aa40c28ed09d4f061c0c08ea6a4d7499477b47478ee64a7a002c013000a1d1a933c49123253af60388ebd081610447e64ebd80e201ac75f84031d79499620584112139498608d84c4968f0a7c5a34d73872e35ca92fc9b30569496e7a782b4a4b30cdc17950299fda3bac0a79028a4af047c71652559dfa0544766524f82923b32926d24d029e05547bd524d9f36052c7f3413b843a47c409d52478042005c09252438d6e460a81fc14f207d48fe3ce8850a47b1dc415b523b829e05547c05239822a4a7a8b7c11522dd48d68ef929ea46310bc043522fa226007411140078e0e1ebc20583ed000e01e2379c6f3042d48b61278249055248a61988326a44f06cc0a05223872e10141f6521f83b2486613f8216a42f12144dbc9b70f8947a602591e88857014421544d7803e0094015803121d2135a909c5df22b9482e06980c303a5378e1468de2a40b1a4c36f453b8a7646aa900d1a504451ef621d86310fda1ef28fcc52702dd35ae0d482811ad547de03281a70f0547ce07480a6a3df007408f51ed84ee08728f4c0e70109476e11987650f2e18c28eac1c90b1d46063d688050c1139ae1978e6aa2e7045408e89daa2df0474434472180da1c828a9c06f044a00a406b50fd90561db42db50a78a9a1abc153816922e5406e29687e38fc6063a7f1c6b9065e1b3271bc6910db92576026910692af143c3c0494b8776252c26086470c9616f47a782b692971f4c3eb87fb0ef238da499c3bb123b165c2db48fd8c7a18fc8f448e58d260d5c37048e3835e3a42470c44b08c523761a0837a91a3429c7808407216122d683c90830c0a422a443c03702d9220e14a81218242221a43bc09b0132188430b88fc90db153c12bc11723d904861668257024222ba431c33703d71a4436f4121926607ac090886323aa025c43b812f1fc605a449f445d825e3ffa0f5c863113207ac353855501360254436842908b921b604d8095005600642f783e108c507ae06480c50136025c32e868b0b02151a090c8e104ae239445a8863024205a40f588b48243218c06480c50136009c00c8099012e237444c85511106150c2a2865d0cce1a9c8a981210c3221b212bc25711c20b362ac894c83d7026c04a80190132025c80d8f3f045e094c47181eb2029095e8ea8863059a234444c8257129624fa12bc0c7012a026401480970a9a05a415386b120363cfc7f182570d821e3418582c504464062468c94d059a15642a482a70cfa1ac404d8099123a155449f849302d223444ae8bd30c32255c2c9861f21f92346153861d11a144b63c88f9d8faa12f2430c57b0dc50b368ea88b510c20b32461cf9b117f3e2c0c18f26917715444414861916a218c8ea88991186025c43081691fc604bc45f42cd90c20a9c01380190132025c45d812502360adc3b7877b059a22fa7ccc2b71f131de441a869c9f0f025400c809900523df610582729ef3142c2694f758b723d3e3fd87749beb0a7c08a82b6968b0a7c15b49698aa21b324a5c557129924ee7cb81831e4124be0fd90f8922f37d436048efa25a4a6246cc6710d99235e4158771253123461178b4490e7165c2dc486d90da08bc43948838136025c2b6854290e7031c062809b012e252c2a1856d06ea25a47ce486d81323e244368183030a3e62436cf89012a026479281811e9d219624984be90c7218c08a885c859b0a9c166486390c622640138019023e031c014822323aa220c436887310c9226604d80970aa6476a436c8871106009c00c811f23aa025404c8097122e04bc44c486390da23bc468886311ae0a8415b87770faa153c8f688d8922f3de47ba83871ef921b608a811d10d923be477854f125d23be0138019023e475404c809710da23bc15382b70ede1dec48b82cd8d1204bc7bc82cc925f221c0138019023e031c014822323aa24ec4974f759eea3c6c0c18f76925f21cc1538099012e0adc3b7916f1ef204bc162892f02d23e1a7bccf79060e3dd28b7c2a70ef649a41858169125e3aee344918090e70a9c04b8873056e05a43b78f751f0e49a4162830a9277009c00c811f018e02ec88991d5018a026c04b85550a8615142ae848f23de15b41ba885d054e45bc49d82b7068a1ddc7be8ebb0faa054c25f51ef90ee45bc49951ed892213dc25f516f8a9e1a2409784f7022e13ac8b784bea3d312fc8f1c2b723bf1de43eb51db894615128ebc095013209ca8eac0c5004e051a5a2c6b1168a0c3a804c7ad0ff616da7c4c0950132025c79e9009030e3e224b4c8e3068a25a28e9c273239b0064014820aa37b1ac43dc500d8136026430b4f9d812a025c7a0cf411ea746f47ce81851ea51df63c2877c9e833d0480651c9859a1bf441a51c7854246128e1c03700f24b744104f47830e06047a34ded9bda1e4a8e0ce31097946fe7af818320293d067c681871e8146f60c081831e513d660c28f58a3730a240f68224a36347ac09951af850a45728cbc63b0c8e13a28c6c7710f72) (ReplayFast.packedGroup 6 0x451c0da802101ad4b56356861b25a94b6670484bea5ab165c70c4917823a245a967c6ab259719dc6d352b9a55e1a7a913c2f91cb9406e2a6901aa3f3038c90b47bd88ea1ef2734c6831cd1127e358849e800f038c003519781da021a1a6c279069905960718164a253068c8fc49338c3624ca470c55511c1439614391289c53125c714483981ca20e221fc471087d3de62ab8f78841301741044fd188d2465a6f1c1b71d6937460758fd09b97186c8724dc98372378a6dfc103244d20861a08816858f039c163481581b62082408c32f102903de07b88109b7b023c35a86b70126372c8a48dc9012236fc9778dbd1ba2198432c92b88e3b1adc35c817d005e1ad48e880d30eb606d4040439f819601ac03887150d6e033c359839f0b061c7229dc1b70a753f7e2ec8fde84cb0a2c1324d61836e35823a7c2890e9d1d9e965808d0122231c4aa876712b54b361d284d8a597231c0fd8954a58b173c00252c18a8219ac8a252bb811e02446d852b98b9e178445152b5890235ea959d169056d4ab632f8324a55707ec12e52a78a16162a6d6c1e504451d9e12e87671b594a8e15482eaa53b1434353529b86ae481294bc02d0036082a93cc0eb24f149c61428228a3db053c94650138cd60bba379d1eb00f1001600286f29eb3077c8f64d359a6a3d648095247a49a3bf2920c55709a927ce501917313e6157c7f0523ba49a3b3492681511dad20be8a2825f105d14ee085853aa433076413e82148413097c2e281e7041146ee2a891b789461502094c1b7025105b606f846f02d946b633683a70b4e00ca75fc6771d7d465e1cc84388ebb07b43ae514d81da48c2891c1ad086934e61b88d3906d543f62d484490c25400e04d806d05ce0b7c8d2866d076600ca7efc65b0ca6198433391a51fa70a141124fd184c63f3602b80a68087103c06f846b072e010c3d492229bbf1f142424043881e010c06f84f7077e377c2424fb989ee13f46484fb7a27e072a7c4c0ef24613e0600f913a9eff19e42ca90fd0d353d262e792188e971c3c3a581fe9d87156c26c4ec18802146225ec54b092612f275fd1b70da93af637c869e9d6b14f40bc426586260992743c2050b8d15f631a83850af934d60c381811e9132a62ac8590926f197433582f2925b069c3f7c4e502690336066811510b11d262aa84608afb1b3c1b945658ab2073220dc0bd0395071633384d8819b0714066927100d63af4761439f8aba033c065806d00d6009401086b70ca234d48d684e50afa24b20e2c39f0822071403892711fa50e7e0e280cd00e249c47e641c58816101c0e280cd00da3a1c80142cb8aca1fbc39540cd9d6a008400b91bb038a0e7c75a8f8905963afc27283b509e21a94066841b0f6a20c434f8936819b3e240e2839f059632a475f81a70ab211dc200874900d6189c0668d091e6200dc06d8f7e9d7f01b47c04ca9859601ac31381c5073e11dc7c484010e923ad40368ebf1f02069c7608f3108b2033606680bd1a1232a414d4ec180d6189c2008749006e036c7608d091eff01bc7dc80cd017a018414d82511fbe09fc0b64ec1899a448a75fc06b1d850b2e1cf840b1f1201ac75a81c500da3abc272847700d60b2c352806d1d5e069c0308ebf1d66039424487c1229a1fcc760808d08aa3a9275fc4f1038221bc49b81610e6220d434f439f838a01c41cf8fd300e201ac75f8fb700da3dfc0d3846d01c601847e884e69fb3076410a4fb780de01c47db827f1fb13f46038808d01263cb422a8fd0873f0e7c75a4fdd8df61a7a7ebc77905753e3e75c8fc308163f127c4ceb51f120e7c7e24f899f1201ac75a840b073e3ae27c4ceb500e20e7c7e14ec99d923bdc209909c9d9310342028ef49d8f19ec34e4eb7a3361a6a75ad27100e23ad475b8fd5082a3f4a75bc40d08163f6a75ac07100d64a5c75f4e8789ca225273bc40b216935fe20a90aa99f3104473b487983be1b922dfc61f03f60aec7a785be90cb09dc920485790920dba429d19916891d2601280170ce619c41f044e78fe60fca24dc021002e19cc09240b181621c5a24cc54b10c9071693881c487d33e2494f43a1a076102c81c439f89a2491a161c63f056d078e41587711689071644e81c500e201ac75f8fd3082a10440718ebd080201ac0388ebf00da3dfc7eb8fd50b0e3e7c0a78fc30d4a01bc7db887b0a32214c03083d910de21e433d8699105620a43b687d9232e13a42dd8499093600ec0ec8e870ec107867c78f9f03063cb20e2c89d03c61034205806d1fba3f147ed86a50b0e3e84070923b1afe01bc7dc8fc500da3e04030886f10a621ec1f584e309ce0fa434c882903c2071413f8fde83c701ac763889d00d601bc75b806d1d5e3ae4030929b1d66066494e8ec51d863af4235840301ca1a9416183eb09c6139c0f182cb038a02340498ea508aa3b02165c06b00de3adc13f8ec8838b06640bf87830e9247840e241e380d63b1475c86a519f201bc75b81d903c6078475a87f5105217142dd869912c507160cc821d057a04bc17f8377038907860f181e10de90b0e0358cf900de3adc0368eaf00c2215c49b82c300d63b22161c5cf04fe492c92483f500220e841cf926d05960b0c950c6990dea20a294ec15109c221ba94dc587252f3b142048ec2a52b1ebc92491352496002409a52938b2e186c2dc52918d9a))) (q (ReplayFast.packedGroup 6 0x19fc31088d1265130766418bd11996047460e92c7199130765e8822d086617a466393291c1620222ffc36d045a10cc2ff8c1d177a327c0b48db10f161fa49984c1d86da17fc1168433148a1bde0b48d9922f636c22ffc22d17aa3214668811d05420adc3b79269171e0cec14a8c1c86db1b8c145824f00621d6c06982951a71079e34885e0807f0a0c2f892e90ce24bf48a48251049e0074016803103ea079c093875b0b8e030c069845308aa021413082950d9a0dc431387190e3e49141b685ff0c461bdc01f816ca5d34ba4127828b0dc54ba6359867103ea079c2e3845325d14cc67148c7aa65b13d427f8c4aa63313fc62f531189ea32ba8c4d1890dad4a8e17692478366040c0bc51578d3a20ac3b887cf25b1436632584be9f1b192415c84c303ee0ed42e34f539da21a7a75fc773168938c63558fce9bef1ee43c9882b22ce0b0e161869a995b38c426148d190121f4440084c3097e10142e848bf8d4a3b5a413c55f07d64362406d16705751e6e31088d088bb01841168433052a117406984411bee1b1c2ac845304be3e343cd880d0b8e17c42f185930cd2144c45f88271afa32b46488c811876323463a86210abe13e475f4cada1be19dc1b7882b105220d43e788070fb21e74994860f06f232b462e86d3092213cc27491570806436a6becf531925209e4138c291856305c6078d7d184922fe4f98337245205e407e8301256e323c98888be901b2a6c40692d519164b5465f8cd919ae124c08e836f105620d43b886d9100e1e7415b852b06f21924369860ea11b4a2c4154d7d8abe35f23cdc22d0dba1b8c32d8675066e171c3cd92d51916335c99d8caa9f1b034c11d8239229208b421985e90bea17bc2d691b9245a2a6c99e92d5191608b496a8f8d0d421a9492392a3195632fc6698cd916fe157c8464f8d98b632ac65f8cd31f1a3362923c6b9063a0dcc33682ef020e12b2916c68b0db937de06980c3052a37dc0e5858e9bef1ae41988b33045a10cc54d88d925aa37dc6455177a6661b7286fcc61198632c466e8f8d89e6157c31090de9ea733146729177196535f63108ebe93e7323c45f8cc119c232bc2af8856917f3344249931888bb018414a86b9045a026c219875b004a00bc00f83b107660e94093845d04c6097c6ec8d790b8e4cfc3638d7d13e60cdc18e835f0cda0be433a879b101a4b546458b7f023a22fc7c6479b984e0de43cd882d0d3633824f9c75b005e007c093823b047208b42199229245a197c3708a9b05f2203496a89f3191535f63ad83a50766097c2e3802501360a5c131802f003e049c1d882390d7208b421993311ea60c744718d110cda17d435186a1010a35f49968d7d1cf24b5492389f69afb35f46474f538eb600bc00f8127047608e41168433245a2a6c996822d0866073c7a94f8d968a39b41be4f53a67a4b5466c8b7f023a0d047a98f8ca6631a2c998533f8eb60e941318464a6631ae4336831d0dc142361a0908ca63f0cc435c858f0d9a238c998517789264c7a4f9ccd916fe04741a08fbe88bb01843ad802f074a0ecc1d886b90866058c191832102f202fc0d981ab04c6097c6bc85c708ba171c11684650d8e19b44f99177265b4b54645517793e608b496a8df7997e335c249811d1bee32aa4f9ca770cea33048bb8ce088bb1d6c017801f024e0e941d983b1045a10cc33792e70cda1a3c2fa86a10d4602144f98c8f25aa4cb46418c9b16c211744ed49f39afa39e496a924713e627a299ed2d518454cee248931ea223444477e480d901a4ce630d8c22937b146c413924713794cde00f820aa66b373439d91791b3232fa22ec55f08b945de6cc91770d354cce32786cca663195c914532f892237da8c3cdb1230e4a62424c8490d394cb696a8c76a6570fac2e853298b361884307532783ce171a992c3bb22ad01860308555264a150298cc11d26314c9632a85550d6e4ba2990c5110b154c7e08e8df6a63b0fac7ea531b87a2171a98cccbb19de37de33d8df6a62f0f4c23253158ef20ada0f1c1e321d5466e14f811d233643aa989cdcf21d54b6e1ee82030b8d018696d8060a6233efc7e586d31f914bde416836ea5b74bdc2aa844325b54c3e8b382b6a5ef0a542aa858f052e4bc60b981caa5df202c40452dba5e2163c0d5817700421d4a91dc1ab01ad3f3e3dc888790560dba406c6ad25aa1e4c70c8c8b22ce1924443406184c6155435b806125de2032443c11d056d203604d844325e24b6c2aa86b7086611941da92f725be4bf49788163045a094413086cd2226221c95b91730c36165c3068809101a1fe43c68dcb05660c3c5204e79a476272c27989e69afb335462f8caf023a0eec2798fce80c3155435b822d08660cc4366867100c2322c96a8c8e80c30c84221809b04a201846be4d6780ca39e2443cd291ace019c44340618ce2058c00b806100d601bc4a992df023a221a986c78d061d38663568e189b5736ac8cf5305823a4bfe26291df057536e66018c071b722e6297ec1ed0512093a97bc01d0036093c0688176a5e3030405f824f005a05da977c67125d3098436652e78d161b8296fc0fd024d4b760d581d09b13079c1054d7d852e25626b8c6770c36369a443cd891afa35c46b38cf708da037c0d4827d110d36e630d8db892b308e40b980d692a7254c4ac891b0c361ab448b52db8516) (q (ReplayFast.packedGroup 6 0x1aac619861d0f5a201471a85e318614d460f485550ce23f8c2f78adea66f07a49a789630a9e10cc99b93510bde1aac2198ce10c3a1eb44028e350bc633729a8c5ef16294cde08e854f19c62c5c356861d0d821de45a28b8505524cda9a7c11d12c617c42a788fd269b13d427f8c44a69703c467e829aa67f1fd43f88e349ac74cfc875496383d2258c6b1534983f64d226b1c11d0a9e2a8c50d81fb0c3e081c15d87790d82048c6b15349823a153c15d92ff0eee0ed43a08465013a064a988d1e304ad3d4e0e3916492c71ab40f4811d0a9e10cc98889631ea6186c3c987ad22ce1fe44028ebf157f047458e8b450c362b1471a85e9157d3d4e4b186ad023a153c2aa84331ea618743c987ad22ce20145c5cb4517162e3471a85e9170d3d4e58d8abd1ea63af40e0858f161d258e356811d0a9e10cc4b1861b25aa1e4c11691671cd64d2475f8a0aa6931ab42a7861b0f5a20143c987d10ff2459c154811d266e2c742fa82b70c9628341dd84c2963b186c58e85eb12662bb24b1c55508861ae404d934914aa0cbc48d8b3302e6258c8b25349855210cc50b93378d5a153c30e86c10e861e4c8b3811d05760adc3248e19045a094c6e6910102c60cdc196531f8bd62afa988c6ad023a153c98893198c3637da988c11d0a9e15549788e0111f94bc608e854f0dee23f2977c4ff259d4b7e3378fe2a5831a1c95851578cf21a6a870c1fb21bf0a7c15a4fd7a63223f27c6cfd70d812c765918e3516393df63d688051c693d4e35c8adb16320cbc5994ebf83f60aea1d9c031003e0eca743c0d501860a6a71ac59b0c4218224acce350d81246e19782a9069e0c9a1d9c3b3074a3a1a20dc11d11f907a601f854903d2375c32786dc83d3110c01f85490662026c0f492c102e60a5420d854f0136246c6ec41e99da2026c01f8549052e110c4ac829503d1256635c83311666249c6488959263d07a6768803f0a920cc414b86bd1d7e08ec11c822d0886111c653809b0866324c48d8c8f0cee035c019895903d215041af848f0cce2d7c96d829f1916165c97786829da3153c01f4ebf8b1e43dc978854091fb23f48ab4ebd86823afa73cc6212301382e1d985ac9afb047447e92ec9773047470c8647177133062a88dd6994f12ac0ba854093e7197c40849bd8eee1de43ea86c10c86130a4a9c361106f1a4c37048279c12130a3cdc4f1191e15442c54441892237b20f4c5410cd648a201fc331007e254c14a81e9194e156422b845304e607dc101879b066e11040698cc126220d940da81b90eb64514017829d024e178c2f785f105f2013c4de8837168e382c5b24441807e0cc44a9829503d2329c2ac845308ae09cc101879b066e08040fb828f052e19c401291490d72026c6ec81d1088200cc2f185ef0be2170c158804f06561d1496f81030cda3af41b982d713e639e46be8c8d190230ec4138c749cf3144c08e8e791f8d3af619b836105f226f45a38b831c17438475e479b83ee45241928329255a0a7415482b11f1a4b7c0bc85e30bde17c40d982f9009e20dc647879b1af920de28988371afa39e47a990de994f3df40f4483799c2338c768836e8f3730ec3cd8c8c83d300fc4a98295066220dc22b8273051e4a5c9a48e0b194e034c0da875b03d24cda653c179194d382e1928329055e382c105534986624ab41b281790dba197c8a252ada55a1b8241bc03f12a60a5419888370b1e375c9888657065636840e553358c361ee2988c1ab035e0ca2660c2a906be0c9241bc837066200fc66081b5262133061988cc1064920de198803f106e4c468a28cc18cae375a41bc6b906622ccc01f8953052a058c705817905620c948bb83371982323c6408c8b1922324c63a861b0abe20da660c02d007e10cc66086ad2622082c139809d2202186c99a5311982e303c6118c2b0abe1a049a44cc199824c4467053498c361bfa9a3c325036a05e24a9c55512a63df63388dd6921b03344864953813600fc221855506624b040b982950836058c9a38f7d013a254a7bec01700463df29a3c09b007e110c2aa833125824d160b98dd8a6871ab42cb861b268344bc2dc533f853e3b4220dc58f083637628c0c6ad0b2e186c8c04e57811e02344a489251cae36626d0c0bf1b414cf694f82b7053e2cc2998c1c313ed4bb6846869ca5d3156c3398dd78d72375a413c621104d4b362af852aa58f1a042af86fea48b026c019811f2599471e62d850513ed45ee069837284cf099c23242c18136134c26a83a505813e360d581d11b4305e4061802f0eb533066708caf1982338c33d8da11c51382e00d801f1b7305e4069875a9b370ccc5994d5389b2321607e811e983b354c2c64be38ab60f3c5ed80fd09b12f8635b855b0ce6375a5edc55b079e047c26c4bb98d5a1e4c70c91670fa2164c7c64061821e0ada012c02500c12346976869c8def13d465546838c36366a307c1631b3117fe1808df888bb1a0c1a086d6819f00bc00f812480c3033c3ad403f80c2117401f436d8d62471a01fc22d086600fc1b685ff25aa307437b8bb9193605a46d887890f161e1440287e90f3214bc2988c8b0c8e15642c7860f052a0704369837b1b711bde01f836d0bfe10cc11692d5183a10cc11692d5023a1bdc249836d17ca23445f1867717b615642c584f12345234611684330bd217d45f08bad0b36) (ReplayFast.packedGroup 6 0x19a4192833715ea29d48af8a7a98071ab4507861d0f262d7c8b390de925f338c12446f7807e0ef40f482950dee32440f482950dee0ef414887f50d5a300c497867d0d3620ac507861d0f71300e735891b049200b40188db8968f125c5784ad583f629ca497cb6126a62ada01fc3bd03d200fc5a38c091f620ef44a98b3b1c6e30142cd867d1806186c66a892f15a92d1e01f81e91f6200fc1de8cd512a638dc64f86dd0dc619d419b87f1168e32640fd8afc8feb153464047f18dc60cdc37cc6f90d3500fe0f48dab17160ef46d585e31922439c1de8433007e1afc6468e3525ee202201fc6ad077a10cc01f8af50c3a20ec3f887f4a1cf0ef46494dab877a10cc8ea917721ce302c60485590b1613c46d58c050bd61462873d17703d20ef48738c870a9a186c35683bd0f5a00fc3fd935715f9439e8ea85590b1e162c0e084f1267e47540f483bd0ab2162c2788c8922da439a8bbc1e923aa0ef46418c9b193245dc2ac858b09e215349675177877a1afc8bb51d5877a29c28cfc60923b24a028c0c2a906591fde30d87f7123945de30e803f15ed2e2e5c5935aa2db153401f4dab8c3636ac71a512f8c3e1ee27ebc65f06593e761dd89331f3a1ff27d8ccd526b53eb60fd8a0a877b07a41de8cd51cae3ea67438da18eb60e94018802501361b8c36e836306ca197c12480d71b4245140758ed18d96119266ac6b9066233548bb4e5786aa1b8a71cd12f1239380611185e099d3046c25f4ce38b464c9a66ec66f1bae33562a4803e99a3213436a4c8f8c4238e25dcc5591fc52e2e3388b598ab2375a36ac6210cfe1b5258ec29f25412bbe2af8caa957f13d4659460f823623f21dec1e90c1e3b441de85ef26b61bdc2f8854f023a3f5c67043bd9da2183c0f483bd023a153c57786f7157e3352577c6f719c50ef6307854f086607a472b8ed1023a2bbc743875b006200bc00f820d024e3a1c3ad83a5072a1aac08e854f22924c645518b130c3e07ec3c98fad1f563ea47d891670fa211b403483bd0572192c15282a3097e1ba426e87ab24452afe3558abf16252bbe6688ce916421abc55fc1fb0c3e3e32307c6ad0a9e07a4219803f15de1bdc3078abf0bc617bc6728b150c3a20ec3f88e3519b92afe2a78abf26a610cc55f861d0a9e1ab441d87f10f26459c08e8cd726562e2a55fcb0f0866153c96a822d1cd61ab430d883b0fe21e4c3fc9167157d183e37b811d0d5a153c219860f0bc617c458e8b590c3a20ec96787f109fe38d462e4b59991e2b9a58ec11d0d5a153c58b861d0f262ee48b3882d045a2d147358b91233e2d6237bc32f013615648ea8fe30b1e03540698657071245b41928179005a0922307c11d0d5a153c219860f163a18743c991671d7e1bda58ec11d0d5a153c587861b25aa46049778793045a18848b38e6b168a4c7c55a460f823a1ab42a78b170c3a1e4c41d916722f22d1475f8b8d1996183c48d4aef8a9e00fc0f4935b1c02153c01f81e915de4c6458e535f8b1e3a1c3ad935f1af12c7608e86ad0a9e10cc9b0861b23021e4c41d862122ce1fe43f88ebf08662c742f48b10a6c31ab42198cd7161e187441d87f11c6a17a46694aef9c02153c01f81e915de336498cce8726c12bbe2a786ad0c361e4c3fc9343126607ec57785f5164538060f4854f023a00fc98c935b1c014c6635693189c0304742a793631c021bda56dc61d15b51bde587861d0dee4b3a9b1c11d0a9e3364700c8fd0ab238028eac75b003e15646bc91d5014d4d862ac875b1af2163c9afc01f23e54d762ac858aa33f13fc8cf535b87664d66743875aa6ab478c262532b855239ac1a7868f05ea1d7417541e98aaa24a40f44f538a32162a618c3eb09f230c271cc61d0b2e07ec3048e392525327e5b28ab716c22d8c30e859703f619e487c4c3198621a72647c4ff11f930c641888030ba1258e14f86870de924a635c86e30dba19743278dc70a811e6e2c5858f09e2070499f41e98aaa1e6c2f88c3103d122de2cd8621265507a63cd85ef0f36258c6498a7903d22bd464784330c3a22da491c33706f122de33b85e30d3620ac40387f59c6a32323cdc9630aaa110c0f484330f3622dc4918a0f14e629dc0fd861d25261fd42f487f11c6a29d2491cc9f15fe326c4f1891f83f604546b89292916f162c278858f01364d5449488b7123e07ec9ac89231ea6301a9acc09b25261fec4188de9124e3d4c604491f8b1e247c7a98c02916f163c45b8f5315a924a604d89291ea6302a9aac1c121ce4d5499f8c9ca6ab0704507933f193207ec94992cb0ffd4cfe33b88d0a5971e741be50e7993e2bfc64d8ca103f64a4c3ff87fb0ef220c4873479b92c607a42198c930f364cfc9654e7995ee39e457c533f8d7e323c6458af503f6165c2f485b9267e3232965ca770d564b2c30e87ad0ff6201471a935526af07ec94953558bd23252965caf7230218842f48af88f3707a44b18c9325961e6a6b8cf4f05751e6e6b8879b15ea4d54355861d1f9d35c66b892cb8d7e323c6458c9115ea07ec2cb867721f135c63558d7126ae325c64e861f25954d5e6b8861d259e4d5664c935383f64d0a6b8c6ab15ee2bec6b88afca69f1fec9494c31a69e162a4b1c5551862162c4b193518be24d3e2f78518a66f0aa4619c69505dd30c62aa89630ce23f8c9a793371856153c21993510bde)))) (q (q (ReplayFast.packedGroup 6 0x116a873ce7906494236846934d1f9d423663a8c9109f230ea7e7cc6109e632c25c8c6770cfa19e45c84fb182820ba27d4c47f24593e7e23f85809efb0c9c19480991cf13af604b809906513ac675884fd0a0a3112758c9cb09f2279a73cc2af056200ca737c67d0cf62cf270cc3270cbe36ca4f9c9f31b71382e1aa83929b7720d46dd4e09850609225b5c49716d5372e33d867d16d5371e06a857a9b730d543704dab80ca48ca6d0ce090a59354e2cd86211cde44ca671c4f109b50186247864b00c1337633d84f91b4d334e24784d29983157c940406180c21362657d12b0409203624b92cc8ed720343b54ca785520d841934c9f85520d841924c9b8f320df2647cc9f0c7219147cc4c5b85c20cb24c9c36f12b343e441586491d610c6631f925a807f423434f4025807e0c64012490d995e13f44fd4319807e2f8c18c4801822a4bb218cc03f0aa60c64251854102e6264a18cc31915351fc639f874322ce1b0432282b68ecf187c4ac4319807e1d9c18c879b8aae14342c54319807e0c6401246a1892e14aa012c0250ce6156c350875b006200bc00f83b124890c663b3803f0ce6128c2a9854106321a2c64d46a19fc6375c7434319807e154c3b386731bae17bc18c861b12190c663b385e9007e1d9c25185530a821fc41ed8ca706321a8492b4319807e1d9c25189570d72154c6538be30a8219cc36683190bde1fc41ed8801076a0c546eb8173086619b470581f10946255c3cd4c0383f628523cdc14105e6316c3cd8c0315b2323c6124c038682300c4fc8c99822a070c75e4c5b93fe2c5c08a81fb19112006251867301362274400868d2359200671e8c5b1956334c1f59257184613440e789f7022a070c7cf47f18aa6128c64c8d528f372e045b58801169d1d9e01f87670f362f8c3f8495983f625622d3c6950b4e19b23cdc03f0f361d9c66092e917c63374252935899bb331c30d86ad0f261fe466e83b51b96337e0fd8a1c99bb156c26c8d1508c9330601f92e9198133562af8cb0998f15346614cc1807e2f8c3cd876726b6335a10fc6670cba087a618d145064e0a2c124479b807e1e6c5f1c6730ab63f8a58dc1fb14251fc62ad86730fe1087e10f85e08f371d9c01f86730ab61e6c3f8cdd70fe11e6e01f855b0f361d9c3398b1b1bae3ea258dc55b0ce6375c5808b1b0d5a2e2e30d8fce96374d4c58b4b018a9a2a2a3cdc767007e19cc2ad8dd70f3524be33483248f3700fc3cd87f1125e4d6c48686ad0f2620b471b915719a524be01f87f10f364d6c66c8e31121b187458747f18ab64d7a3cdc03f0ab615343f8890d26b630643cd8cbe8fe338dc9ad8cc7183219e43f8490d99962e2c6624767807e19cc2a98fe30ecd231614f811525660642400c6810b2e188471a83eb101220042e847bf821e2d123b3c03f0f7e1d9c25185530a822f8c2218673013624342a983d90946136458d8a9c8f7f1d9c01f84a30aa6150404d84330f7e110c497855307b2128c26c8b1b021e134c27886bf0a8219cc6188c9b0bc62c04415869d0cee2312580c5e3100e2a7c71a8a98925f128c2a98be30ce62436660890d26891efe3b3803f125e1ab43df874107b2128c2a984d9021e15040b18b00993f369c3c9863f261d2c060c8809d08c924be01f84a30aa615045f1876707b2178c26c810f09a613c4339892f163630c45808c9b8d72371c3704c318cb619d470a869d03ee423258dc58f16234a1c0ea4b018c3a2c5c33b869d10561dc415b8b1115ce19243108c31160124a604e81d4918b19e466f4767807e1d9c25185530a8205cc4c98a9c8ecf24a401f84a30aa615040b9892f17c61afc1818433193623142c5892f125200fc251855308660c0c2a081730d7e2f8c46284d3076a38b40878c8903f61d9c57384f9160123162a984f113261d9e3b388c503f62c6c415869e9637154c2518b1a918b165c2a984a3118a2b9c34f882b0eda1dc440385b90b6e1a0c30481f903fa0ed41db827b09b24b4c087875f056e0a943754c9b807e128c2a9854102e6264c54b4c899ae2372a58dc76d0ee2372c64482ba932734ec2c74929925e00fc4c98adb1636154c25186ad0f261fe44948c9b09e24d4c9678ae096371ab425185530a82058c3df87411846163c0e0818d022a26fa56dc61b15b5264e25185530d5a10cc4c98793105a1fe458d869f09e2326e26983b512392c6e35687b90f32154c58d858f03820df258dc6ad0f2620b425185530a82058c64d810f09aa13c46d390eb163619e471b8953170d326e35687bf0e821e4c8b3819105760adc587864904a6386258dd2cf19b1264e25185530a82058c30d861d12522c6c33b8b0f0b1e162c0e084f10d3a264c41581150e7a06325f1c3cf17c6326626c805308c932261da810f09b12f867ba82ba925f2f8401f43bd8aa6128c02e81e980b2136201fc03f077a29da01fc03f0bde335401f83bd03d2395c2f4832f0d722ccc2a48433125e326430e8e7883d3335401f83bd03d217a47438da1191210cc98c87f51cf2187464f4c899912326c57f81fb0a9a4d0a66accdd007d327e53a86ad1ef93266356892f1efa32549a98af89807188471a91d9226524be64d935315fd1bde33786b905521a3c336403f877a07a401f832f1cae1bdc3388fe30a920a5422985590bc60ecc3ad80d5125e39ac60181f70b8e) (q (ReplayFast.packedGroup 6 0x508e1c086cca8371c74301500f806e01e27c5c67d0cf62d2a313d41b030e07042ab859109a2189c2c786731fc61b347c5809d036e403c8e84f8b830e060c1c58f8aa8430a9c185541f836e05daa0ec1bb0289506e0e0855700a2164428591069e7b02440478f3ca83303b40d681d2851307b41448222a82f0134092541581da074aa09c01b0109504623e83ab07ad004e00680130dc9503e61581c313fd50362048484a81711ec31b540980ca019c1675407889636024acc5510ada150218cc9590c760c624acc9590d35501608e94038a9e23f237dc6fb1d8d50062348486a7ff017410652a78aae4a9a9fec9910a062bd29a9caf126a54fee2ad8464909f200c42753f98a9a1ee29fbc1cd03961564696414380c6050a9fac5df1a314fce0d384df1fd14fc623b9222a7df11ac2709222849711c41ce83ec83eb092c12381f50c254fb60818de2a7d70e0c3664b25834e2c929f4c397080a4f9e25c83bea7cb167c30a51b78aa646da84dd087058a426a8bbc33722ed40fe33d83e89b8716946e14fff9ffe40fc77f53e38aaa15029f0c11d16894f7e150830aa7bb0f3c26c53db8d620a8437a53d98ee21ac415086f50f72152403052199dda173c77b4db7866236da0e2c1c50b8d020e0ec808324314c862ac9320869b06841a653d78ab24c9a304c61b0c1149662ad9258a7431acc46c47f58a9e1fd248ec61b12394e7e355939ea52b1aac9d04e458aa63912422c2811089489603292249ad3019494a4825882200f403c4007829e001c2059135104a00440018d68a31b463464d53bf8aa24efa8f1c5590b1d095e12b82a123c54f560268084a7a715642c653d1823a4a7a9e7c5730b1d45a68b4929ea79b07241ad4dcf9b9e1a6a9e5c55927931acc36653c785424f1608a8f98a787110c29f53c18ae21b721adc35b06b2035a9dfc56d0b1d382e1978e0a9cdb39b49bb53bd9f8e3bf40a58ffca77718543a785e0a773025404d8462a76f188485e53b5812e026c2a253b39c7a116a9d8c65d0cbe04329d7ccbd18e213cc6504b8f845e2e3a8ffd1ff01014eb6334865b05d91dce19c8772a7570894174510b8182442a8d5c1ab23552e565ca8c36a75309cc2e3828f0b46167c127524f84e60a3c1274e47835e391a8c4c33b23124a6216ec2dd0cd949369268ed7249e3ae29cbc2a1272d4e9e1f58cbca74b0f6423253a38b06163a9d0c6b10d5a2faa9cfc6af0d622f621e6c3cd094a13629cec6b511b14e6e04b809922894e1e04d9386a73306f4193539786760c2a9cac0bb018e0a6a9c9c0f103a54e46141824aa71f0a0c30a4353805a0d4a9c6c283048d4e2e0289106a3f703448fd536da6da3a529c4c22f230d36360168d8ca70f0e940194ecf9d9e3e8c762814f1f054e1631987970f293fa607a81349d9f4e0c76781551fd14e0e0a4814b1db92dae5b58b76a7030a2c127537f8c0a08ca6a4c2ef1a920baa9beccd519851dce3b982b4a6f70a34112537989020fe25cacbed06722e529bbc33b06f54dd6223845aa6e70c1c4b743a187423b5a8e4c677239237a29afc695111a19b25a4d35f16914dc6177936f820e19b29b6c0c1017e0dc2446c2ab055a00ca066c0cd11192d265d1834516913f3e7e78c90938706e41b849bb9376270a9b5c4970abe464a9b4c33b06822caa9b3c33b0611320663a855f19014d964f893638abe279a9b0c05b02492e665cc834516754d7e1a0833b166d4d5e347935681ff03fc080866ca6af0ab4175511d835e0dc27d8c2a1053e2cba1a9c3011f610d461a883529387270c60449bba23a13d488e8503137535e66bc84f50a06279225ac6770fee12d47184be183f62f824efc9df09ea140c4f5511d97fa13f44dc4d7993ae13f46394c3f987e4d5c28084f7189932ee6bc911c9387304c27b89c298df31bc27c8cbaa6b713fc28289d4a6b34d64571850513194d6627c84fd13112bc657884f5265b140c4c64af195e213f44c549df98f613f44ef4c7da65a30f427c8c7a89870acc2614c3f98fa278427d8c3ea6af274427989eca6a72bf458284f7132d264e0fd8992a0eb4b24218506d818202fc1b95055a0aa41b430290748c13165c30451618abe45829a6c49114f94d161a08378981b124c2488c0ca2c3125c8b0533f83f6283a296c52d107535e623f8d78a65734fc3e153278a22164298fc3630dbd4c662b886e2968f124c5a34319863216e292cc3cf08b504ae095925899a70ed46695311879213623fcc61f0ff14c3e0729202909319dc42447f983f61e4c2dec7f922ce0aec15a810f0c9216f426c4b1f8c3e186c58f52f7a3ce399a899c1fb22652c7633e8b1ca5df187c30d8afaa5db140c27a89e6a5ab477c26152cf8a5a1dba92fc29f24bd1f9634084970abe1f948c550d98abe208250fc1fb143d1dae3c991850fa243622dec3b50b7909760fd876b04b938e63568e38a4b707ec439d25b10e539b673682b6a59b1dc439652b388fe15ea8f1c11b23c54a06029812490c303544305257820e4c22922c433076a116a296d1790a5948ce16983249f3f3e7c2a24e47a28a391c19344ad805a00c425651d982364c428eac0c30b0138661aa8e1899df1aac3568ceea35b076c375875f25a5183e281860ea2ef1574370516d8cbe1b7a8afc55d1c6d44ce6dd8779056a191431f8da69fbb3f74260512b8886) (ReplayFast.packedGroup 6 0x39742c8946a8f6f1b1c098842b08c904e60cc84e102711d8633994168e27008c14a94ba87e711aca06416d84fe05b2011c66f052a0c04011420b81224e6a011c20b04c6025401180b50cde19cc14782950e264a04a638e33260636741f9946b0a2e39721f9c761029600ec3638e5901c60fcc72e858b1a06449c23580711ca11d860a5803b08ce39640718d031cba0fce03185871cbe11b41f98e5f034e02443f9827b1cc91c4e38986c70b2219cc05a820b25020a543378ddb298e008c72c8ec102aa038459a942e8e27082c05a8673052a4a04a63946b1cba19bc3398516841719bc3398297052a0c041058123298d082e69e8187030a376c6e081ab0395008e67f8d97041633fc14a87610f6e33fc6cb8671239a008c05a86c7052e0a3c14a825108ca038c337867323862054389830126c2531c3e4814b090e367423385fc8f6f0a5433783011cb11d8633783011a7917fe1cc94010c0a09b63e18d3f0875008e14782950046038406d8dd3257a34ca011ccf9004610042ff826d1c0638344a8947c8bff1004363820b1c1a102c23087331c0d082e20086c729721192011c0b5051e0a5412880231c1a37ac95e87b723863532011ccf9016a19cc14a8cff0bfe008c6f08d43030e3a746ba40238cde0a543b0867100ba082c0118673016a0a5412887b71d3a470c694803900f21c2c3e48d51030234ba6a8c839090e354423381b70431365e14a85fe891711a42454cf999f233fe14a826d0bff19bc2ff4cf9876a51ca3dbc67302aa3a74a6347618602376a10cc6710d920a5c6ec8753012a474a05ac0b50ce6048a05ac021004e00b432786570cde195414b828f052a0c04a6382190ec204346ce80b501ae06d41768e4d044651ec1628e1c816b195c32a8761021a0864a6082950cde0c0433892971bf2530c72c80e301e600bc00d802d0ce60a3c67f83e101691d8633782950602531c08187b7035a1d823dbcdc10302376a3b0c295052e072a10cd4c1052a19bc18094c7052e052c0aa8d9d223e376a05ac4670ce219bc2fb8d97016a1c043b040b58cde19c42fb85c908ce1b1c90d87b70432369405a847d08b502d62e486530c9e380415e8133016a069c0d28635109236a42058cf89b5319bc5344da58b9239fc7178d730bbe3a3a10cd20f2436355410c921f10ca0af47398e711c91365e2e48db51b4a36a441285df0e02365c907921e99ff530401d8467080233fa913c66f244d531e33783011ad9530e14b82952985531608e8974a98713c436394c307ff16441ff858a9a07038c681546ba8d6516aa61d46b14fd530600d8297052a5302a35c66f28d613d454e54c1a22652eaa5fd2c3090d52f68dc91af04e552ee33783011a1d254602b8950a9731b1c338867300ba1184a5bc3a507c13a4e13d8e92a967059c6b4801180220fb2195c32b036a0c923f3d4b312f514ae24987e70a5552d619d8341165d52ce0e18a52a96304240bb54af844a0bca60acb6717820ce46054bcd979a2dd419c8c149f5b3eb452a54ad81de021aa55c3e100624ffaa54c5591665529e2cb925f8cfa497a161c11d0585529624884f5097d512e08e944a9f2b34d47ca54a38a161642a50c50311f9527e08a8c8e91bb156c1ec93b890432374410549d8d9611829cdc2792449401e197939a9f0b0ccc19781209cdb0a84736493b92763e127a6cf4d200e06147cb549b838604547cb4f558132025c154832a83c33d540f040c7818e0314090836aa9331604a4bc5510a89525604d80990c31524e26883e0a92349241f7548f8132025c19783289c9f143c727548d84c21852a0fc51b1c8907162ad83d903894c5648e87f70ffe18fc98a4d81805e12a46c0941f0a7d522e1988263050e45140da80d6a913153460b5487806605d47be5485888615ac29f54838132026c5e954818b46080470a4111854a044415b547fa3723f7c30a547d8816381a6f8c55d1be151ee3399479823a2672a3bc4450c2536be33786730a3136a66d78da91b4a038c6b954758a7a446aa39c6c708c904de07a81368433076410c51998cfa466486f547198062a5aa37c64905692b5656a8673141d2b56338867315a951b6a238af4a8d719cc53854478c3e511aa34c23f1cd5479e8f385b6a8b70454a2d5467a40e1e82a32c1a51fd1518e0718824a8c3194c30a4e398c3638e26e7c67d1b9d324608e8c9092a319c43398950a8bf140c4fc545d8a0627a2a2dc67328b304744ea53e9808e4fa2a2bd36513fd515634a82f2a8a70a84117830ea8a306ac5c9544f836206ac4f9544d86aa45f2a25c54f230951261d885390eb54dc617582ef03724dc40a041299b0204a429f544783f60c62a22cee9081a419aa21c55b07b2134aa20c47f1aed4e660db939885470a8c15b49938cee187c4c9543f8ce61adc2a986cca87b15440bc543b8cee1fdaa1cc05b09a545c68aa849122e10c261a282a7061150d611f8329064a19a40848de30c313d462d286148e9b50d43a68f50a86f03f40808540a86b061c7a852c588f24b12a19c19b01ca0b22a18c55b09b5237691f88dca017153c3dc4f959e663e540c18fa29ea33d440c08f3e8e9b061480547118e9a1c42a17c03b00f1495692a815b029e3ff2a16c229044a0b6c8d2542b81f204d2a14c0ff023d46862ab91a0a84f07cc12354258a3e05e23abc1f30ead))) (q (ReplayFast.packedGroup 6 0x7bc7918195037606f40d88f1b0fc23ca2314c6291e5120fe1628f288fdf093c3ad830319e91f868f68f1e8f1f504479746359e3e08447524601832a06e40da81bd1e363a343f78f3485e306bc0dc81b51e3e0bc478d41ef83de034473e8f2683df07bc78d80bf04223c7c6b38dd3057a3cdc78d80bf01a2180479688470b92089400e80310fc20212300c0d10c020d362ef822483df3cdc78d8ea5069a20fc78f81af1e5206c479a81ab1e3a03440f782250446172415e8f370f1e1ca43f6884483df3c7c0d78f2903563c740f781ed0c6a3c9241fcf371d4a053c6ba883f00763a0c790483f829e20fc0708195223e01dc00491b0a23f0d34031819501c220fc4a292151e3a0a040da8f28a1a3034c05f84251c933e040424dd3817e03449174d6782a2021c2178f32908f02fc6ad8f2b057a084478f8f3108f20e5c07284031ace0fbc79487af036a06f489a8e8d164a3cd23f0c2111e3e10bc6ad8e491e663cac7968f31027244dc9f74635865a4dca1a6c34d0acf3ccc751815b035a3c7a1a6c567069a3c7a2b3c0d1029e3c6c79385671cfa3c8a2b3c0d31aea053c78d8f270d4a211c79680e1032a018c0dc8f29050206cc78e808f02fe1f843c187ed249649240dd8f350da618d4a0585f90ace10042148dd307dd159e79a8f1d032a034c28d85192376159c2938f2f0eb60e942528ec2908f108c6bd913b0a3614641d6855709b118d62e485cf108e3cb21a6cd7500c606b40d581b1035e3c6c78e8f351e520d3479190d105021b4c047819501a60b2415f879709ca18d479685c9108d39f616c8e7c869b053c78f8065069a43460718f30869b06bc794828103623cd4369847b03563c74047819501a205fc16493230f2e18d42e4822923720af41a68f24907f0af41448f2504f60244068822303ca3c8400e8229017e444c752883f08f2177c7964d67832a0a0423c8d6709ca3cd40db8f1d1d1a023c9124d679ad2359c0488ff7801a3c941fa85c923713a0e75280e101a20794909915d1e5a172479b84791ae63a0c79542f185e23c727bbc28901223c9278ac2bd04453c3607181429d831854a244e8185123c9273fc3f30f921caa170cfdf08d60a14071840b05c239fc01a803b007a3c8479581e51d010b860348d2b1a521c04939920707de17248dc822504523c940f782e105ce19b479482790352068479a8d611e3939fe2058db49cfb088c01693089ccb03c42fe404980920e5c072846b00d21f143e4924927de488c1f78f1b09ba172479a91b903763c9404881db04f61bac16480f31cca051a108ce7d1e5a084479b4e7d884e465a09dc1a500ca0b14005924b24da49ec007821c80170024005813a9ccb06640cd8f1b05c23ca272fc10526dd38be7988e5f01de3a9479880f11e3e38bc79180c11cfa3cb473282249cfb03c478f80ef1d4a053c0cc809100c63cc406c840b285e1c043f98e7384f63cda732c03101860f5a72fc46908d6396679794111e5938be04882771c5e20fa4a1c14f1285394623692029c9b52642c14e49884e177c73e83f89c6701ac07780d684f3024413c924a9c5f11bc79b405180a238bc79a8d5d1e5603bc07284691f12444c799801b281a1f1492493ef260e3c6a717c0e508d212143e29249049613747c48f329c0736fc78e405188063cac0288401220d37ae0768e9f1d4a2aac01d8db49a4f0e147934943828e3c6a3d8d13b01860212108cdeb1e36357479584791a4e453479992230f6247840768211010e444c790801d12860a14700c5eb0449250e791827f0b9e076410e8f27058a0e444a18f289bd706b469d8de187223c9a6e9c3971e55349e6e98d271e35374e07684e109ca3ccc1f18f349b83006c89c4db581c601ea555c40b0812100c7528f330e4e3caa409c2d91e4d0ec613d91da815f0ec479b8f3508f60a0c14d825f1b6a02bc7908f2303b217e413f8631102649ec10e82bd05ee3c9a1d8c283053609846da80af1e46199c32e83b101a611f423f8f371e5a178479a86dd0b9e0dc479486d315550ec61d88d2b1a52460c3ad4db5847e0094417c47f289102be8dc8f310bbe02ba317c2d31e4d02be14191b91e6e11bc97e85f90b920a6c1308d2b1a523cb436684531e560e5c20183ef0f6249243f687c50c6202bc243431d88420222132c31d0d9e099441785f90c5e3cda43cc09110f136a67928e711e39369620592c49b2f14f48a44d7588de3cc26a8c5f90c6118a678d8ea30c51350e2358f309a7b06540a24d339c1e4f7a645cc8b1e1a102c8684c8b8806101c78a47138d5a1c4a461c50319151d363a688c29a5f29ec19d8a3a972b40f476b81531fcd2d265a48b9499ff43ac5c64cf996820d145cf4c0982a605640ad8f7686570cc41954bd5823a30224dbc11d13c51d8608a811d13151c4e35786b117a908667fb8ef4816b038c4db940080470a5401194bb0e261b1c3378295016a0be46ed821919f2489a10cc2950cde02d417c87131bb604fc6ce87611ada01aca2d84e109be394472f81b1043102d6337829506021c4c3638ddb016a397467cc727166b04c423240b58ec235b43898ddb00d602d4a2d93030e26376c32786571b3a0bb427084df035e394472f8219890208623b0c0b50ec11ede02884648e271c4c01182950f6e52ea389c1c1016a0a543898673282e1b1c3378301298e) (q (ReplayFast.packedGroup 6 0x3c74083848d01e600bc1eb85c9087a393479a40059e6e180479185cf004e008400783ef01ae03643768f290c023c8c0818f1d091a11c43ac81971e3e084474f8aab000a3a923acc08f10860af44b3443d80ce023c0d1884302fe0af439c8375060644a21f7c6011e461bcc3f08f2502063c7408383ef1e5a120423e8f350a8e3cbc79b81a30a4e181421e8a9087df3cc43008f230de61f847928f3703be119c0818f1d091a006c7a485cf0eb221e43d981a307de3cd41ce881388fe3cba3f0c6ed1e521f8479382d51a791f8623386011e46019c0818f1d011e12343c187ed1e6e204c23e847f1e5a173c6a8802d004a093a1f7c46701860fbc41187e09027040c78e808f091a119c3008f2300ce05fc39c8f372496492406180f3003600b4797843d049e0c0c8948f3509023cb479885cf073a35141f787e19d4a1004042443d9e5e3cdc233808f091a019c16481bf0f061fb42fc843d0a4e3cd42408f2d0b9e18c221ec46708791e3e9f1875a8ddb1bb4379c2bf1e611bb679b86f302063c74047848d0342180479180670f1e0b240df87830fda478401787e11e6a1bb42e78f2d28220fec797841f1e62149c7e88f2a8ddb1b4c19b86011e460414081848d005a003ca0585f90dda3c946838f588fc31e3c0178be91e5a50743008f230b9e040c78e808f091a068415e88428f1f11e423a8e588de7003c379869502891bce2e48f3702063c740d083370c023c8c0838105091a00b46958d290cda16943768f251aea21e2376c24f24520922300c8130c0112362468f368c5300b4112448d891a09d4016822305023ca4317848c8c0300b41114567a4521d74196448d9e460e9e13f8f3685e31b7432d861285c306a469e82d51e5109b6031846d057e1fcc3e0883c837311bc79781b90c0a0e6413642dd80620f5c1fd84670802109c20f8ea51e5600f48fc40098556087c2d34003834a019415f814f00060b843809273243604cc00482dc85c30afc6958d29104a3cac1d380790802102c79685df07f5000e0d28065057e0004001813324560b7679b821d88de0a0492542139e52069478d81a11c05074e007814080933cb420081d30b92173c791842f235e3ccc79080491071074e796839708d610041f792490f8a20e202fcf2b1e5a0e5c23580690136100415f800f08fe3cdc0e98f1f00be01ac0778e3324de1d4c1438f231e4a3ca42e7819b292209e202fc09b08fe3cdc0e98f1f1e5a3cac200800f1a5634a475282130b92173c79191af050a49bc7ef8f2100be46e493882251e4a00b47178ec120063c6a109c39708d601a415f8d7307de053c3d98f271e360b84a0e8dbf1e460b5478e827f1e52023ca1941d3801e084407884310b0e37840e941ef855a041c16e41b9857e500479741b381c2056c03c407b80f604e60d4819d1e523c7c693800f1a7501ee20582bf08f201a413d80910fe61c0409c81b30b9e3c8c8d78f21007601ea0d9c09104f611e415f840b0dd904e615f840b0b921bb209ad1b9044a3c940eb827b26fd02ce6b483ec801f02cc752800f080204e479680d3017e3922059c00f1e6204e479680d3082a10443148f32801f3cc415f800f08da3cd405987e11d4902ce798800f08d23cbc09c8f2d01663ccc2128732816707bc7918f31001e11b479a81bd1e5206ec78d81b11e3e06dc74682bf02a23554246872a801f3cc40ca82f11e3e1bcc752800f1e5206e40da81bd1e363a3479a80b303663ccc26f81350ace1caa0d9c6f30c0102ce09c8f2d02a23ccc21294ac801f3cc415f82130de63a9405982f11e3e07bc7918067032a09f40078f1b0376394479a400f83de3c8c0338f31057e02cc0ca827d249649ec09c8f2d058a087400790d1244a04ee0a88f3281673cc415f81391e5a07bc79180d30126023c0598f2f1e3a0eac0d981b5036e3c6c7948f350276137c89d84251e651bce1788f1f1e620afc0f78f230f1e023c00080091e3a06cc0da8f1b1e52053c3798d548f1f0bc478f8f31057e084c0f78f23032a1f849548f3504fa3ca4423807f0c6b1c2c2b3c7c910710bc679882bf042607bc7918195042206ac0d78ea51e3a3ca4047827d25510afe07180e50c69084e2e481391e5a084c752842702723cb406983fc8427172409c8f2d1e6207bc7918067032a084c15f8e3d1e5e024c901421383de3c8c13e82131e52211c67a82f0857f172409c8f2d01a60afc2b38d191e55159e01e8566857f04e47968195083a3cac01e814301261e3a09ccf3103de3c8c033819502723c6c0dc81b3037606b47948f1d1e6a3c7c13e808f01ca0afc752840b1ca10afe15f8d66907f100c61a42bf9e6204e478d81b31e3a023c0ca81ef1e46019c0d68f1f01ca06e4794827d03763cd42008e5082733cc423581ef1e46065409c8f33057e3c7c072883f09ca3cd40de81b71e523c74746827d058a023c912814f0c031804752483f9e620afc78f846b01ca001c75281391e66180605f9230857f3cc423581ef1e4608440d581b1035e3a9478e8f351e52038c27282be82733cc423581ef1e46138409c8f1f042206ac0d78ea51e3a3ca407182be82733cc40728e7f02a207bc79181390c0220fa6b3c0bf010d33d68f5807e908f06bc0dc8f1f029e3c6a314cd7b1e55159e2b381ef1e46019c0ca9215011e3c740d981b50c5121160f9824e8fc3) (ReplayFast.packedGroup 6 0x3c9209ac41f1e560124752813904d904ce03880d700560fe202fcf310b9246e4792800f1e6e09ec048828522a6017c79680491d4a46bc790803b044a075c2338fdf00c6000415f840b00f63cd423f86191e5e0e7430281331d0e0944a5e813506621d7c3b2925102ee1bac0df92f51e3a05ac21f4133a35e3c8414a8a67143617c48fe405f850a042c7984051a34a0892024cf37295a35747958f3104223c7c2138f2d0092014479a805f1e5d042e16e834c815b3c9c001c2bd05b20b4c16d82d11e36000c79440138b3e171a005c00103a500161688f26800300047968d431e6e3cc40008f2d02163c8c2e786f30016001478d848d0026066478f82110879002e37980011e5a001478d84e11e66002c79a80ad1e3a008401381330332069478f8f290b0e04ec8938389241504ee2c380c101aa083c1ac92dc826704cc794828703ce04ec79b41e782163c8c0998f2900023cb40f3810b1e4602b478e848d10f21b9479281d90642440c79041e78b9e3cda099c0051e36042c79182c51e6e04cc0858f2300023cb424685cf108604ee0008f2d02163c8c2e7800b1e6a02b478e802f0042009c00780910126228c7928f2f08fe14f43ad80d7046218440f3413382163c8c0058f35015a3c740008f2d005e003c06a81330122024c7928f2f0a7a1d6c79b85830c22173c0f388a28267042c79180051e360194246924b24f63cdc0008f2d091a173c10d410b850a02b478e810b005e006c0108027005a34ac6948223044a17649af412d88fe51d2005c02d00163c8c096828d1e2a002c791812d051a001478d81a700023cb427280ad1e3a042c084848d01e600b46958d29164a1cac3d986f324da0244049800d1e4a3cbc1fa83210b924bf4115861105c619b2096cf2900023cb407980051e3604b4592872b0f6648ac0058f23034e1394032848d0de649b413c8ff6825b002c1ba8f228017001478d800b058a04b4794400b80023cb479b85cf000a3c6c0d384e5091a03cc379800b24d904b60008f2d1e6e173c096855d001e0af4793838506e648b417f412d80023cb40028f1b01e60a0c1438f251e520b140998b248027364c00983f4815b3cdc09680ad1e46001478d82871e520b14379813a825b1bcc0028f1b015a3c8c09d8f27058a3ca40008f2d08f2067c246808f00ca1e0c3f6812d0b9e003c2be413b80023cb423c80051e36067c246808f015a3c8c2e78842825b00047968479015a3c8c2e780051e36067c047848d057a1bcc42140ad850a18a401680ad051a18bc11140ad8de617242ec837500023cb479b8479000a058c9d88f1b033e023c032848d01e600bc00d8021004e00b46958d29059249b43d984e509c23cd479987631f123cc4156935f05da3a9487486a51a8a1464797842900bd00063008ea50276172400082bd000a3c6c246802f0c6e3c8c1628f291e4e099405681a70332067c0968f351e3e3c7424083871ce23c940ef8217241e1c041f742658c6e3c8c0028f1b00020b14794848d0276172411b8287057a003c793838506d63cc415f837300ca21e47928e711e3a023c372878303b21fb41328f208c6f0dd40004601884e00bc00d87b0860f030c89d413b805e0f5c0028f1b091a03cc0178467090211f479a8f2f1e62069c04982bf060e059c1fd813b1e350c1e79882bf000a3c6c032846709023cd40d3848d08fa3cbc04987f30e020004017812f09be0fec799841d084a3cac4128ea48003001478d8065091a00bc0008467090211f479a8f2f1e62069c04982bf05921f2418383fb08025002183c00109023cd40028f1b08ce069c79882bf091a11f4797809300ca1e0c8f085c90bbe086c7914001846e000209dc13b1d4a108c751413b8422109409d8f1e8003001478d8065091a00bc0008285050e0a0c7918f291e4a069404883070de6492a099d1f11eb100060028f1b091a03cc0178021004e003c6958d2901ae38cc06c80f11d4a3c7c0a781990266489489a808f00021c1c78e80790212042c200884086eb0a140168f14860f49ec51b8f58846f35d479b40059e6e001414182851e4a3c8c11b8751060e17244324307846e1d4400282851e460a0c79281df060e3d247964307800a035401783d6846f040c78e8005050e3ca41418f25060e0a1479181df06ea035424680f3005e4944908823702de17e4302851f0eb63cba1f7c07f080244ea1bac00501aa040c78e8021004e065c0d08f1f21ca3ca2002c02707de00147328f1e800b3cdc6ba81031e3a065c3ac80051e5e3cdc0138021001e0fbc06b80d90c023c8c033808f091a03cc017802d02fe1e0c39c87ed06ea21e431b8f250bf21fba3acc7591e5a00143768f2e86eb040c78e81970eb23cb40028f2f0d9e0dd4376c5c928210dd63008f2300ce040c78e808f091a009c010800f07de035c06c87830fda05fc39c80051e5e3cdc3768f2901e600bc42182bd06ea0c0c0b7851f1aa21d6a3accf37004e008400783ef01ae03643768f290c023c8c0818f1d091a173c23c8758800b3cdc0138021001e0fbc06b80d90dda3ca43008f2302063c742468475000a3cb42e787598fc23c7c0cb87588fc303641088e9f087b2aac9628ea4800b00141f78107020a00bc6958d2907ae1a442eb866c800b00147968f3708ea10cc0138021001e0fbc06b80d90dda3ca43008f230206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47460548818aee0bc243cc0d70aea0bc2432cc7f0a0627ba423c84709f24d6a423c84709fa140c61c4847938a13d44e348438ab6134a412c4d10bfd208e048927e9027016ca4947ef9b1a3a723f6c12f087d1f8615082b88f8f134409147b18a1a048a267c4cf02451ea617682ef051a01423b2d02d1fe2053c776422b851a08aa3b1c1cf24991d7633e92b08eb31ac4153881e89871f3c261881e8e731eb436087fb0ef21ce23a8c61f03f61db43b88739a8de16e2384c07b0cce501a379c06500c6057a372d04d20ae0b147f5400788d6001a320c2150b5a458c8f746378b2a1a14326462f81e24fda314c6912781180633c9262844711fc11145ff80b6033c1f045df875e44ea2bec0c119f914ee08e811513b914962a7930480af015c60d44c588ca15543ad845e84fb09f4786448d8f2619042db4479866650fa21fc11502ba4b345a2443d875e0fea1f7d40f039e40f21d8d36916790e9e30c845504e50e1e9be8ce486eb1a4434585f686e7112c30b434d864214ea170c57905bb06f40f542c9847e0cc413942bfa87a4f22136c55b166509ae48d8e6b069e040c8dc82f284cb0f6c76142378b4a5232118c46508c2088e1d2875a842f153c10b421d8eba515210dc67b14f9085e08b8dec842b00bc00f811e84133ee4104850318e9084ea2f8c8c8423026c23f912084133ee465842059ff63f140a58efa83a7074c4fe41e7836e4aca0f2d3bd03ca3dec0ac8ecc83cb054c0a68eb883a74bb44ec41bf8cba19ac17641b999161044788417f8d1e36fc176416ba4aa2e520b2c29f278904ee2a7811d246a131209cc3cf286104d609784fd239104ce1178308816b06f42c040af847e1862056c0330b56091403dc44b0c31017e334865b05d5012623681a90fe500d6091924c801f03f40bc400b809a346a002d08d1f8d000e2228d768003000415e805f1e4600147398e80800300140008e731e49000603d8f2900be3c8c0058f1b00923a940078f1f029e000c06c800103da451c78e8945006a00ec790825f040901ee00282811e6d017e1d38004801f03c40014005846e017c791800500163c6c0248ea5001e053c7938f1f05a626b2007c005001e0004048808f0159017e001800b1e360124752807b00bd02b678e91471e49017e002800b1e36000c06c80491d4a03c478f81990e123c9c15e8385001e02440478da8801f002c78d800301e23c7c0cc8f3101b2030c0248ea500c61fcc90a8701007a01fc02f8f2b08163ccc6bd8f2c800b002c78d800301b201247528f29034a03c478f814f000a4a347914005815a0124752800500763c840f280030182088a002c0ad00163c6c79481a500923a94031800301b202bc3f98701000a3cac0608001001e48544a18f1f1b5a02d4790400580923a9401e800301b201247528001001e001403b8e9f02fd02be056800b1e363ca40578f23058a2202057cf77015b02bc0568f228217161c09640b58006030c6f580b4815b02b479840b5a7ea3cb2056c00300923a9407880ac815f002c78d8f29034a000c06c80491d4a4a340058f1b00060124752807b829e03c478f405f882a056c03f4005807a10446da400380063cc40028f23050a177c08540059e620afc001807100be003c793807b0ea60014233848108fa3c8479a8f2f1e6e0764049921f04fe478405a86e480f73c9c79882bf000601c402f80491d4a018c0078f25012209dc432927b23c202bc03d80d708ce12043c18f35016b0b848fb8f1a80f73c9404d88a500f63cba057cf2501220afc0248ea500c60a1c79b8f290426087203dc5d70c323cdc30288a8800b3cc4001807100923a940078753041211f47958f2f007a02d2001cf2d00be01247528f31057e102c235800302ca3cba001c003001e026c9378f231e623cb409d8f3680073cb402f80491d4a34ac694846702661b2c00181391e6e3cc409d8f231fbe52f409a85dd02d63cbc23f8f3500f63c9405780050cd905ae0248ea508160afc0b2c7a91a8904ee13f80491d4a0afc6d24139852a000a09ac28925ae09ca056c0ad1e3d000e02f8f3700923a94798840b057e3a1c23380630002003c09c8f23026a3c847938391070a3c7c794800303360a244a18f25285e49cc13c413980923a94205846704fe3c9c1c883851e3e3ca40cd81651e5e11fc79a88390da614943e341359bf646ba099cf2d1a5634a409a81331d0d04d6128805f08ce01247528d2b1a523cdc79886cd04c209ac7928f2103b601ec1d88f350c0a204a099cd091e4d02d620880b480bf3cc40998f3700be3c8c2e78f2d0b9204d471e8f2f08ea024c038827f00923a940318001001e34ac69482bf02720a0c3a9829b0902097c1308f351e421b340ec803b02763ccc0b5924b242a49ec10a8d3b057a05fe4a18f1e82d7067478f8589241504ee20a921682730afc79b805f1e46173c79685c9026a38f479780491d4a3c9409c91b51e5504e623a84110bfd04d6200805f1e463cdc13f841f1e623cac09a800f00e21d4c79285c9282206e4798413380be3c8c2e4800f05220a5479b8f3104fe173c79680710266100420f8f2b026a1d4c06b8f25013606e209ac48108fa3cd47978093026904ce15f800f1aea0ddc0248ea500c604cc71e84811e5e3cd40498d271e521b4c0d4817f05924c8c3cb83490c663a4c18185f92722) (q (ReplayFast.packedGroup 6 0xbee087887b0aa6128c40888690d7a1aec455873311a615b44ac89531b7e162c27882fb1ca639846cf84e5191e3132469c87b11561ab42258c5e915721ec2a984a310d236a42a2856d02ea146c69e4569802e15a244ec6bd0d5a1aec6478c6c912b15b42c548918ada1b72444c5550896185c18986cc90f3113443c487b8d5e297a408c01710f620442b885731111204635788910d5a315c43d8869112a197c32d881103cf079c30948959b6621a2448c01710f615dc2ba888990d20d54a47916490f7395c43442bf9b72193c19789f302ea05cc15f48698d6228e242cc65b24f914b62a6852c89372fcc2b68bfa873f1abc87f4397802e0254940803321d20f2442141e58d2a0f5a066ce5f0281005e88f801680db09fc797406b872e0efa00bc89d019a01ac24d8017073e21a444885571a5a21a4807889080d72164036806b019a227443d81e50a16222243dc89d1156033442c8017072221ec444c869112121ee036806b0a16225427e8ece90d322ac257886890df18e432191a290d345bc44888590a9e528242ad0ad210e1bee2e790bc82cb19f40b243ed822a3ada13ecd3123c610cc2ae86a0824b11b479841198aa6389a065c46b07d9005e00b911f115502f614f91d8802f4b8400b4071853e3c72037c4f50df6153c8094017819a01c4037801710d222742858557017a3d247fb40bd80de033400b83cf10d1005e08e8016804303844684017895e01bc88f8021002e02f4065886f024a13d47e340cba23e01bc43d40bd89e2500c43d406f819602f4036806b0042005c03784af024a072c926406f819a1004444807100de01b40358021002e249c84d812510aa49340e08205122643bc41588350ee21e741bd833705d2234c5a2812f067e04647fc8ecd1fe211ac13e509ba1360332493c0cd223e249c84dd09b0a16227284dc0cb017a01b403581cb02d53ff684d8ffca24313449b050cfa19e416288fc5f501991a3634686a6a1a3416482690cf8b9e417a866c491254141ee2ab858aa0eb058c4ac503f8a9a46f2818c10f09b5404e27a9154a01f155ca5150038cda0c8ca134cada83a259c97349bd937a0adc322864b19593e8635f92fe927747a422f4489891224ea7abcf57030a060c7d04f57800206047ab4f4d812e48ea244cf4d030e060479c43078746108418340b3a0061222006d4b3001a02ca7a2c08d01263d126d5c08f1b551f960b487e49c5f19ec7175003a586027a7fbc50b1fbf155c26d4209a1d213620e9c20903a53ee624b8bfe9ef71adc3368f77895612a40194f598dbe160a105c1a5041508d611a85909e9341d42c84e9d9d3a4d842e34ea989fa3aa2119c6ab0d622fb20efc1df04ee08ca79ecbef207e2fe279bc5ab047a185279ac15320613cce2a7811d1f193cc601d91f8863f06d418f94b09e5f036c9624aef95de336246bc8d70d313cb63398a2296e70cbc1924b65a60e0bca5adc0251b5126a60fd88ee8fdb2b8c4c487ed156926764ce8b5b135213d44cf4b5b89ee140c5b9499d933a2d6c27e8b64878b0f146b44f2b9d623182794c1fb0c01339e11f93e4963f11847e6845a96332c7c58c861d19cd3c9ea20857a9e4b129c08f4f23a886199c70a4f21a3be1262118c6cb04613c7e0db91d09e3b19f475b4f1b8a9a314278ac37d11a21e6431f923c9e1f0c0481e4eaf82a23aba4dbc115136d3c3610d8eb6928b05a408e8944991705a4967929e851b06fc1468c8a9e1704745944f09823a2f02752c1db03b241ea4ebc115023a275a6d0c54d031a1cfc39d916722f2368268cd1690319175e2eb8d1893c3045408e89e09d47045474040dd81ba027a74fc3392841085e08a854f042e192c8c24e938cd21ea2746d4b122d605da741c33b14893a060e18e6c9cff048c0e78c271cfe045c0e18fa29cff27dc30d89fa9cfb0eec09d4e73a3d24e2c2324c07980a18846034945a2d22512613d339184d396608e8115135d3946052811e9c9f16d401f4e4d984e070c4fd4e4983024dda719d1df057113a624b855f09d138be33e867716e909ae156826a87e703941f9452b8a9614aa6c0c4471b013866198943486b303441ac4dcd8a9e3732701c47124e92b762ab8adc9a4f194c693483f88d620fa6fdc55b262137ae2a894849bc3156c7274ddd81b6403a6e9c14d27e536b626e93f09b53154c6ee4da5811a3cf225ac61b096921ce30d88729afb153c6be49178a9e245a6c9c68122c135d630e925a90c3187c955425d8c3e09721acc35910c135ce0a693829ad315549ba4c3f908e30fa6b3c32f1c3135562aa912a8b4f0aac2d34d5181424c5a6a2c3a3075a1362165c2cb1fd1350e399846083cf14f40f34d3d823e048c02d8e4485cf067ca1542df805e4c2416f82e7075d34ae29e912499171974809490183521b4c48041b98372322c2068409080a3c2a0dcc1b91a56104c2078f0e9a57433420a8f08837306e48674d29a4d642aa693c65b0cd2198421e4d1b8ab20f4422d4d07851a08a2185c64b061533f61dd917099eb19e430f8da6991b15d436e4c758a1e392a605c2a71d752e56340833b25a22c9691f918a95bb143426a4aab8a9a05a42964a378e66116a4eec3392842060498941b98372434a4d6c05d2955251608e854f0319250e7bf83b522ae20ac9ec88289153186c30f8adc909306740cd8848914b) (ReplayFast.packedGroup 6 0x1bf48f1426b846e09ac5f78b9709fa045479e426b8a9a09ac5d38c430e8e0ce42b68337106e2d2a135c1c3061508de0a185570ce60ea411b8dd7061e2fe4576826b189a045415d876f0eee45e43a0827d076a16fa187ca4b03860c3c30f8ae30617045427e8f14846f050c11b8bf91766070c08a8e0b1a3108de18583a9046e2fbc24d8b96846f0c3c30d82371762312c24dc1151d5110d63f18530861f00840e187b9128e20ac19b90ef22ae07ac624430b87520c2c0a18bb31c16313457686730d6610d417d84a312b215b41878e3716ae1a4c24d443582862ecc7058bf90386313457686730d66316424b8731061e2d5c34990f5278208c404e84350aba406a24dc52d0dc110d634986e123c60da421a430b8752389c1854441a61a1932185c0210f7220ac8779157174e312418586911122310a1d4cbf518ce363c62381c30cf62342187c441054e1b3c5fb83a9045e125c1878bf10f0e126c3bf86e3066e302a713c7310fd9242e2b6890a9c17058c0b48e0b18b1386e6bb869107bd338e1da810f19c530762ab84a31c5a25642b68c1c9c17128c4ac4dd9845e1a0a6ddc10d04ca00ca69cc6e3035e34e26dcc0c301a6072a063c357018e0d6a6d9c5730dc1367e5d9826b1039363e63389cd09fa311a58ec061163934f662c89c909fa310a31bc63723ce1de41da9031253d1df60fd8a0c88830ce474f877d181509ae0fd8aec8287050c220835522fa11040a1835503d634f4a27826b1c1534f622081431a7a0d540f5948f04d6382c89e86a884d70d5417e8693055239ac472826b23722d9269ec4410286363c1aa81eb1a7a0bf26c7c355291e382c14c8291038e4c6406b4d3d857e1a4c48d88e504d615cc0bc4c65a6321aa215fc56d057d050e0a18a5a84134b2c3eb4017802e082261ec0171e9930ee00b8f7a97f7005c7bb4211802e08425aac01729152d4600b935e95d7005c873435b802e0d6a569c01727992aae00b938686a3005c1a8488d802e22324f9c0171cf1271e00b8f7c8583005c16048e3802e238a3a9c0170ea526b600b9126925f005c7484927802e438a489c01721c9220600b8dd88f27005c6c746a9802e459206bc01701ad00ce00b803282eb005c874414394c2292c0a1844102ea190e1b0917c82eb11040a1922d0cde15646eb81230c861a2c75084f102ea161c35489c703864d22354c11d0a9e124425f87cd0fae45e43a1877904fa26b435493e113351aa60e181fb1f2d09f60ea809d032607040e193bf04fa2722321c4410286153c34589cd188e476414f8b5105870d8436f42178f721e4c41591670585050e2a7814313a2047499789c68287153c0a180210c1e13ac5768c3f046e085c30d86a889d7187c275414398ce190c2a5814318a513ae0fd8f32888313ac2208a610ada48b2296c1b502ee12ac746444189d611040a18c3a888313ac43c8143211a14b42a786a90c36110243cc017201a112c43c828b11023762145c44b06e649f40fa865b0515243e39985e090f3005c06a80c301a621e217dc56d11220bec371865d0d26185473889588e8f070c08a87468883153c0108c45023a1102455cd4b0a8513ae52d8a3914be152c275489d802e0b342b98dd8912b1de431b48898b2608b430a487ba5362d3a296cc3f280a319a185c54d107649a40b48e3703d6157419b830b0a5921a62198d769023457c555480b849e0a2e14586de8fdb187c30d8aea8e63156487e87310ae244ec2fb83750b4a4eea398c58f0dfb1b8c36e869321e51aa620d8c6c846f1acc01185f7046e43d2321c60f139913ae52e825712e50f7e39993ba87530a9c0108597045e0c3c3c3880b0d122fba1d2c0172782376203dc671074a197403d43a5802e112c2cf8619048a501c19e915906360f741e59486867f128c8ac83c907b602b2010c6ab004229aa19ed40708960c8430b4317847e24bc057415f89ea313a010c0210d5a057c61e86bd0c8a312c8ec89ce82bf21a40af868b0cde21ec354833e80f7005ca41859f230601ec8ac415f80421ab40af8c6d18fa1ab40af8021187a047444e407b80f60f7412283171ef5057e0af8021211a057c010851310d233c443d86a9067a196c19fc8890dbd0cf693e887a82bf21ec0af82fb8cb622420afc87b10d215442b686e30c2a2244189864f2791050e2a8856d1ea5008643d855309460bec26c83db002e21ec251855305f6136444c867310d21ab435483a507520f3473c802118da1a2c089c5c10cd9008635689cf10222fdc487887b05f638b427886bd0c8a190c31c86bb1b761a7439886fd10520f7c3ec869316aa312c0978ebb067e070c0ae84eb09da057c19e811308ee00840a143a9915621ec17d8e2d0a1a22521d2c6a910d221ec33984a31132154c17d84d91c5a375c05683a5075236a42a2856d0a361a2c98f90030c2d05d6569898903861fb2056c017280e05d405648e18aa6386a469c55d0dc50f7e2a9889909460f7a44ac6ad18ca31b443d855305f638b4278867310d21af435d8dd722662baa1efc01710561db441684d9076a19cc43486bd0d5a1aa435d848d18ca0f341ef85c11cf219b217dc87b05f6225446984d11226014c47088aa922721ec17d889510d2128c08f8175280e22aa469c87b0aa6128c43482fb112a22ac225854502ea34f2455c6ad18bd22562a9850d1129))) (q (ReplayFast.packedGroup 6 0x1a6441587711bea25f22d9c67d0d3220ac3b885b317e237d44ba45b38cfa1a64415876d123a186c3b886ad0b65310e6fa89be97e3186c87588290d5a19f414f8bf11b4d1e4e2be8792934339144d04c419ef2362c41792a6985b37d44f445b38eba15242d94b1d83ee043c0e245b39ac60ed42d98b1c98474cc46114c2787f60eb42694171804e05c22b7c5510add159e1af8566818f0d5406344e98d0213a260ec47f1d81001e0708006862f0cc418b4c0b8aaa36025aac08f1e890bd62528dfa82ff0bd40bf408380ce020a575c09516a91d5e8f2875691df1ac447745999d7a2baa1dbc3b70b3216da5fbce4d0c364cc46134bb38c3624745d983b50a92136a4d8c115134926be4d784f50a0626c24d7c9af09fa2ed25fac50509f227aa5f9c73301012fc62cb87f709621bd20afc15f09f213fc63f4bd98a9a2f625aec54f0a9a2d725bcc54d16f1249e1b28363124d2fbe2a78bbc97d33ee45fe4bb39b964ac25d8c11d29490d461a88392975f2db427e89a4971319ec33e8b6c957f0f3c2ad87810272129c7288464878f047c01983c7002d271e33e8679170d08e655f8c9282e30cc4017801b15d6271c11c817101ad2dbe012854295b719e45b749a39346140c5af4ac18a9e2d7a2b7c1c70add240623d8900957b2b6c55e861b15812b6e30e861f171122a64548adb18591d9e1978766975b4bbc57b861d192d2eae2a78a7096df19ec33e8b6e9753153c08e9354974f0a7ca254b97825238b25c7c67d053e046c2818f9896cb03446e34b5b97d21b725abc69316ca23921b3c36724090dfe1bf86cc96a736e42c7456f8ade163a5a7d1b90c2927e60e189f8969b3bf47e3815520792c9e142942c95df31dc2a58ca495db1a4c1b48db295d320d4573c79d25a12046408945d18ed2b960df805095c72bbc65f4ac78c8250a2461c8c312f907d60fa86168253128c2a981288e4302fc8ea422189f22a0210ec2a9069e246c7359247043904f634a82eb05da088409e8720956b19cc35b84a30cd9278e02684d893b719cc0ba8b50939b4bb453849a986ce035a4c4c35d06be035a4a1c2eb05de0d74688491188560752487c26f04610b0647482c092173fec0a78efa80af116c02b846091fb008c8fd48e9a872135246bc4ff14e5234e8ba8590913b1414627486590ca13d427e89e29113153c307487b8abe49da41dc2a9069e4a8c48d481d892e205e2a68c8a8fcb15343f2481189fa13d44ed48018a9e4cea3f6c4af22e623f23f1cdbf05e51e1e07d82ee8eff124408e8e33097d1d9e1a88aea8c9b063431381908c870704654415f82be310231bc1bd23c51806628855f188909b61a290f124d2205c2ae942102c646da117c90f1aed050e0a1822f04da29842ab850d221a18041c685908c031acc59944418dbe19cc359855b284509b6117826d0c8611022b3c2a9037606dc2b382f28b7b491c1794441845e1a2c0a18ea1054f1434530426d854e050c11786b3066a09b2153c143045e2984187879a84d70c3c91642378dbe1b8c32f865b03ce0c9a117c23702862f8c1178c61045e2ecc6338911046e050c4008c4d16ae382c13582a718b20c2e2b686e2854f07ac63585950d12125c46990a684d719cc2ab9141066e367a117c237045e0cbc135422f8c9a08bc3bf87ed0fc617da117c237045e0a9c15e887a854f1104117864d046e050c3008bab15ce31441508b4f054e07ec251855302c616f4185854510121f8c2198dd918bd18060a18673004211e48a08b4d0a921d72220c237253628e432680210efe05a42a68441107649a4a10833703d64b04010876715d10a9e1538ae703f60c2c431881c888300844d48ab486172b9c7948c5c845f193411b8787045e0c2c472890b10010c2e0a1830b088218dc15381fb056a18043b7926910221a440f58891066e2e3c62b481198d23154a2984a320e918de339855722821f8c15381fb0c0218dc62a47e38d220f7e2d283df1aed18de251856d12b21b8c0b18337103911067c58b4d03f6307427888d686173e2c339855722822b9460e84f1278e2622117c237045e0b34400422f8c9a1e1c0a18673046e155c8a08f8b088218dc1858169045e125c62581fb271108be0b482a7004220441178f2918d10c2e3c3864d0286155c33982372282110431b82a702d21f8c24b81fb0c020c2c40e47e382d200840fd925f1112461a31bcf8b00422d2c15081fb092e20445a9859525ed11067c5802115c62ad424b881115d2165431b896309e21f8a117c597045e11023f1c8290d311e1e0a18673046e155c8a0864d158e07ec3c38ba90ada38dc4728baf164e0a7c300478782862e9c4748673046e155c8a0864d0a3e125c3f1878710031a4c47293c10ae61aa23f1cac703f6008494d8b27053e497c30085931c362eba3c3c021174e2b1c5d48bb1164e125c0fd94a68eff1acc0a186fd046d1cc635986fd86663cb2326cbad188e19ec15089cd1b1e4f12135c26b028518de33d82a10b2a18da170ce3705c23c9a296c3350d990ea62ca867912850c3e2b8889c846f08dc4b9430b90c6312213ec693058509ae3598f2c846f08dc5f981c3039e3cac28d8f0e846f050c11b854d04d60c2c13e8c588617050c339855704d6375c11b854d04fa314c572821b1a7a07ec400427d85f615b45ad426b846e15341358c590ada) (q (ReplayFast.packedGroup 6 0x19847494e339cd6246c8dc924705d1389e21485909c3710a42c54a91823a4b549f04711865e0d5411b40b381be02ca1d3c331047e0e9a0ffc1ff0e222052469d38f11a516f62de9228826728ac5488a95142604cc51f4e0ba37248ca697cd2f149912f627f84bc9bf715442a04b0fa71a4f92165c1a7059510ae589861b161d0fde21583f6966b15549e449a986d226a21fbc6cb1669077e1fb925303bd2d1e71e861695f31a442f5822f8b4a08ba57bc44501ad1d6657b8af315f22d1c3ac480b8d6607cc4054bd3845a10cc5e948e189264d321e6c8e10799376653f84fd12f5089e2a6854f14dd07c6113828903e218526e7c44b1be5372e8bf886c98e34e9c6384d7f9afe1b7a6e3c6af0d622e726d9c69305da4c1c370422b84561b7a6cfd1cf0dbd363e28e908d1d9d36060d786e09aff333c36e4d6981d6029a69ec09b01762c7a694c6970442363a68cc42d09a534462a7854d15e502e605c816e8f7f1efc22d4b2b965213d4595498f9d3e344486247598b2a1d624c5c98f0932262a67cc1c303190ce619c94b519f1344611681630e112e661e793fa9693016c02981d49223488448843b1864a06d48a2406f97320ec40378b489947156c71146038c063ab264ec1d5296e2c7a5cdce3d1736327260aced7194640da5e6c0d522f50ce65ef8c2b06722e125cdc5a90c250ec65e683b1068a4da45cd4afb8a9e2bea5cccc1517320cec1a08b2899a7070c61449698d6e25a265cd0c71e0e102c8614ca3880e40e264ec3f91c7a03540fa4bd18d5e1ac45e84c9388921862645c47f0c2d31f67cf854098bb101c833460398ba3dca0ccc1970332180c8e5865098ef0a149004c6d9c7a37ca635c02f07c131a62d185c698bb10542058f709883310462e4c5798ae3bb2623cc471e55210e42188dd02e9311e7588c4688c7156c2314c67a10e054c7f847ad9d921eb2631c01f07f5317e7a893e50bed31768568e771df9315e840840b2109315630a8617013615a25b9c291070a09245b94c539dd641bc205906898a34164205905a84ef09dc13f8ef2989f31f465c8c9d09e631b22efcadb1b4d176e2ed85de989b3b9c77484031dc918063008c62989700e401b8000976734a45d992891df5311e4fe84fb196131066208efb08123bda620c40d1afd30b627290b0981b2f9c91647ad8f5a428a5f4ca27025e29b25d9d26508063bd23d6cefd080e42b2323c7ad0ff60eec2db8647238122fe45f8edc879b0f340e24baf861e163a1e6c8dd07b2156c1e6846500aa005ca4080a701861d6c8ad4b718ab24d74698823524112d2e2cd86210daa13742e84b3d8aae136c9538f49046a46a2588c69311212bee2a68bfe8c131db4403891d248a182255fc54f18ed28169cb8e49253d27d659d89f51cde1a6408e882b0f9e2ceca528b3c93f7153c5b349f5967613d459e49f1823a2bea246c69b105620b43b6848c939f07141ec94810406005a4e0d1e91dd9268630e92b8933f2c4465446839c561824341827b235926762a68cbe9337125c4b1486386723a7c0c08dce8f7f504421845b3981a2fa211dc33104750cae35685970b6e334c37a42af8d5a4cd211dc2af04764514195800e896f14f40db920887db006c0a340158b6600541f689a709fa2dc21f6c67d002a0fb44e0869b105243c42d984f113d6277c5fa89cf13f6392c25089f521b22812250c6b3079e310479640158b661a5c00a899d096e005425085b3133e13e42f8899a896f005425089a50b6613c44cf867b0c361ab43fb92b1076a15344d044a1802a16cc34b899d0b660054250850509fa17c45a544a18b6613f400a8b3d0a0a13f42788b4b038612842a68e4b16d112865d7861b0d5a4ac44a38adb10c638ba1eace2d1c8a043c1da9314802b19f434d882b0ee20f5400a86ad0b661a5c9a9861d0eba128425b8b4489430f541f6897487ab16cc1ea84f1233207dc79143d58b660fb433e83d50aae1a6c415877109e21a5c5d984f90f7e12846c747bf8f7e04e2377c54d1945128635684f10d2e186c3fb92b1076a15347228d3d09f227921eac6ad09e22a5c30d87f7076a3914958854d13e100562d983d5157e19f434d882b0ee21a5c5a2801522e60e6e2f88c3e802b19f434d882b0ee22d148cc804510521dec14f9409100e1ab430d85971c561fdc0fc900b0eba207c088854d07361bbc00a84a10f4e13e41df4abf8cfa1a6c415876d0aae13c414f8eb7021e136c1da891d07b21dc42788697185a13e455f8d8e87ab0fb433e85b30d3620ac3b883d527c227621eac55b07a92ece33e869b10561dc461687f7076a1efc26d43ed8cfa0a7c1f643d58cfa1a6c41587710eda1ab42788b45021e136c7588bb307aa2a5a58ec2010b8d16ce2d98a330b6605944c047ed879635a22d9c5b312da16cc3f6869705fe2c7434f882b0d5a281c30e8a2d18920f640ea915b0be228a42f181310e66289451883eb1a512c765179447140d1fb62d98b1d0fda16cc62386bf0c1e289a623c6710d3e20ac3b885b30d5a4ae42a48c468fdb312c35f861b0fda2d82625c69f10561ab4624d00b144d2c7633985b30d3e20ac3b88b1d0aae311e6eb923914412c7651685b3963a16ca622d12500492c7633e869910561dc458e8df527c225d24dcc11d022a26e258ec77121be2c745a24bf18a363c8a2d9c5b30cfa) (ReplayFast.packedGroup 6 0xf5e34d8829105602dc57d85b30f7210ac4fa91990b6a16c4261433f816e0cfc1eb9345152911d635a8f510046098487a4441847e51846eb442b980a2cec2ca896287af2df45028b2c867f2ffc9f08b3e867b1564225870904de1182074c0e9288e285210bc87924fa199c32d833d0dbd03a607480b7002a1a5c2d78289042e17dc1e7850b133e3fda10bc0e9016e0054144947f05f643f480686b50d2e511c17c8e8723f60f5c10b891102461d8473c862f028a3f0c7e58fb5006a173c4ca4217a3f63a1c2ac8ca926ba234c489865b1eb103a610b80e9130e085c34d882b0ee2264c4e942178cee19f42b740e981d205f407485af016e00546498335002a0b3419f8559026616946bb938f042d03a621580e90d3620ac3b8944715fe4f8456240e986de20d43ce882b016e1aac2d78697002a03a4651912f1c620be41038441195207041be8a0a888310a409187611f8216d47d240e98bd603a2215c559016e00540e483b98b4a35dc9c7927d042f11148fd9175274507262d781338d2e17da090c559079e4a9c2858f791fee1644417928708bd02de09980b70ce6156c0e482172282048433e8b848243072410b80b70ab619cc8a081330242165c35687f7076a1a6c41587710ab6018440f829f1709085e05b8be30392511c10b867d1575085e09081c9288e02dc10b8aca839302dc2ad8673024204cc0e483332282375c4b4855b0c361ab43228bd9042e153410d42178b2e186c59e869a839302dc090855b039217e425086730d2e16bc9e485f7070207aa05bc1210856126c22080b70c361ab45af8bab0eb902de12883030b2e186c35682170cfa0a7c34d90f90fee20ac41481fd03f20ee4403881f0ef638ac249849528121bac341875f0f7610e405b847525a6182a10bc61b0d5a2b0410b44418936048430d86ad0881126e2158643093604cc53d449b8856190c0908133093612ea321c32f06aa1ae487a864f0dbd10ae14a842a897727ec4d1449b8cfa186c356875d10a612ec3fb442b8242186c356842b0883511c55d829f28962bd2215c1210b2e1ab418b842b0cfa0a7c6ba8d11141e106c72f932c885710ac6ba81fb05424a4c7858d7088572d7455c8ab318062adc4a284f10c85048614a8120848f0d5470c41218856048412394471435091e5f186970b5e072443c84410cba196c348861506b2091c00e802d17b617da0e4c1330ade287c8cc412188562f8c090835108562f8c090855b0266126c9ae8ca9046a072458f847f0d51126e2788e2f0d3220ac3a88ad1160e126c4cc4759871e32a2215c7590856206c0998711130d268e5b3841b0a0626aa3acc42b0eb2206ea238b128eb304cc2d7881b0cfa268c3fa9447162e395c9fe841b0d322b243ac882a934704cc43c8987a88e2c5a40dc133158215bc43c8b770d5e268c72b841b180633d45b1456fa88e2b12215c31708550d461a881c707123192215cca3288e1d8403889870c1e2ada1a8d1e30ab24f3c2b886a885230ccc87b8f7882670a54099426d8f3e46520bec3cf0a8504ce0be813304da16bc4c98b09085638c2136c13302fa0dbc415877104da2f8c148836f10561aac805946c852316bc55e93e125dd09b61b7882b0ee220a4355829113260d448058abb04da2bd21a8c5af157a4f8413692ee8523264c565413382fa15641668299062e2c7c148836f10561e142d7856f026640fc0b4881b157904ce367813285230a440128fe306a2449432b803116e515be1b7882b0f0a1b3c35581330a9a44bc718861b15990d46012832f042211fc1a843178ade0b342ac8299163e110c35440af889602bc18b866706792c262a68b089807106c55b417d852a05f2384d2430ca649f20bec17d0e12300c18c470986de20ac3c287710c3e281c8cc8b450e1204745f18a0e82fb0a542ac86b506de20ac35585af1cfe1ee474885eb0b4a3d446bb8e8d271e0a6487e927d088a091c3a9801d005a071c11a80a702fa119464e88130ce634243a64e918d560dbc4158e7f0f721a5c2d7854d01d22c6c18c40e98ab2112c3a49159163e03a471385f69d1b1ad41978f2d24fa328a73fc61f0d2e281c7468be31cfd3a361b7882b0f0a4664384c709141139fe2ac8fe31cf31d8417e81231ad91c26184881b045a058c0b48709163512f61dd84bc8a87142c2a14ce3805e05e2576c4330d05191695c848d19c619121d2c69315da40341d24af9924636da413c11d057616d441346398b4a2d42144cf5105122be2246c48d0c7618e4804499b8b2a266a6fbce31136e19166fb86390c8a3ada651d4471a2101eea41807a975f15645d7484387b2210a437c6bd10dd324e3398ca2983b199c60e45a98b52324a73bc4af1cfd04f6156813c9b770bd46dd44358a9a10d21cbc053072d01ee35a807a92030a044804b5786ae2d5a3bfc54f0efd36ae0cf8daa95d703ac5754e718ec2187c8b94b27964e0bca737c4ff0835386611f8e192559398614f82a11441397e27a90cc9caf2be43a78f50967b1fdc4158829076a4f624f7d3990b01274e4b58df5140d150e7228b3c889b11340124097812e026c2a147e385521f8c193489d913a13f427c89d2913b22744f74bfd8d621ab45de4bb597fa20d43ce882b0f0a1dc463f8a051769394e24b93da9b0b048c35692b71b09394670582f29c9b03548d34e498cce)))) (q (q (ReplayFast.packedGroup 6 0xd3e8218ed9082a41121a3c415081a43020e4d0b91e02102c85841738a3e15e2002c51d0009017e48d8e6b04860914154900728d20d3c19786b506ee4a6c1c9805f093611ec14c86a9187a05cc0e48f2d23c61fd4a388123040e1ad429b83471f4e26dc7388e308a6f385c8158fb30d9a061c22b8f668393126c735891b065e0d3c02f82a9200e1aa40b9929b08f651a41c98207048a08b40bf86b506ee2cac0e4834720ee14dc8d083868a6f048c4f08fb2839337f46ff86cd0a9243d40e44347860617e415e844d068d11ee803832f27321aa2226c28108f635ac3699384868f0a0418186b50bf20af470986cd0a6e491c7f781a5068e1e543cb844d08de41c2226c281055218c4376844c8937111402f41c9962a072466b444d850218cc31886d30b9241ac46985cf209d017e1978e6b048a0aa46bb88d3069e184c32d87e300bd0e4e2cf861312360a641549007089a06dc35a832f11b20e4c2f88453010e178c0098c6d03ee0cbc35a8f2d0246114c48d8537248e05fc1c891e3211a14746c781b90f2235f44e2444d8b3e126a1c9c32f0b3e39ac12182450552401ca34891b069e0e4c14c81ab0d524414108844d10752cae66f8aa4965337146e643a78b3e0e9c0094b278ee21f3c59348278f9e1dc4805854f104d1f8e19787e2964f0adc3258ce88fc70aa470587e2963b0cec37c4b178aaa2cca589cc531613511420a84091dcd09a628585570ce60f3c3c084a11c4607542c58d8b066a09a460e4b0781da356a57fc2f70d1e0c0257dcc4b00f12be632d8669164e4eb257bc9f306592bd6070807e95d72964523833b15612b962f8804f809e35742e34adba4e2177463b4ad18f9211da4fcc9f918492b2e77c8eff0a4e3b4a564c733236a116a562c67121e92b06285813895772ae49958fd086d7030405f836a82bf057c9d74ab988d220f223bc4031ce9004690d920709ca11dc008892c956f00f403c946301c240ba559d309028a006c05f9112942b3b3c6048a151ae6055c7654a1598123abc7594a0b875e2d6a502cf0308123c124fdce47245127d600d8c6a93c7153c4ba487990f229524eeca2d025e29fa4e9c28722f926ae683917c92233a9c488840b03c1268e34786a68f0f085408f888d0f0d267e5f386dc93370fec8564997855236fc62d4995855a45aa4c7c42f1a31191632e8644930f3f147e084031f8525160428d5b13c5249e74383fc92233d5c8088f571e8e3e4a469d1b926f60c9245bc5a316390a3635b85551b3506fe14681be9157153c5d8484f8ab2142c9538121046a1c242c143ad97ce50441fd83ad0a7d1d5e347929c8a7319c434986df27ca1b746f9836906c21d5c23f85390af51b5634086d5109e22da3c8c9e102461e42106c6ab0d5e332a0f4c20d27fe07a2452c225095a014243dc3cb07ba223241dce330d2a20ea43cca4d0776292a431c1fb1435214e347866f15ca0ba240fc1fb12d5206e10a8d448f6f04544cb479191ca0e1c7f0417f85520d3c0bf891a8ebf085417a475d8ad6110c45547098186111458f46598a1604e45a483388c170eec30546458cce19ac9b845b38c3e16ca321c4f30add18e624884f31f39182e1f5868522e2157436e45b5855236da2d9c1fb268115be24886852259130e830906308163132220c553088112ee15483611b6d05c64c48170893f156c22d40a18142119224dc61504862bdc309449598e233b2220c4a318f90f4e2a6897883eb11140fa43798d6a18e21b2d1e90f6e021219fd1e908c900ae05283d303a9006600c802b07c24ee20dfc371037d0ce63c08f2502710bc62ba93c285c3196499942c9a1fa1854122803284b7112c5cb423983f62c220e4c61f03f6096a074c331047e0b2405280a30b5202544f98599124e111430b40b7866208fc16485a9012a02944f98599179a2baa037c0b7002a03a4037900d03920cc411f8e190c2e0d942228880839301bc07480b7002a085c0e482e115b602dc00a8fb104721a6c75b882b10521e141788863179e2f145ee86af13350bc65978b8116d616549ed42399b8e52245cf8b41182e309460781690b2a125c3c890a70fd21574298843305e107265d7830f21da1b8a037c0e9047201bc05b80150ce6156c1988e2280df02dc0e4806f06f22e1419c8bdf067e33121bcc36f106a1e7405b833906f22e7c5a08c17067f05a424f423980de02dc0e480e9002a16bc11c8331047e370c7c385a917221a6c41a879d067e2e140389199114a07dc215c2c915f202944f9433f816e2e4434d882b0ee20cfc3fa8e310d3620d43ce882b0f9e1dc4413934516bd08e60e4806f0fea02dc717869b10561e142158239170a30ac20d807113ba2f02215c0b71c5e0ce47d888571d6e0474640433f98024f845a0406f816e07240748015015e112c6bb8b910d3620ac3c2806f094636a4a03855d02c6185c1168db117be0ce442b406f816e1a5c0e48015089635dc5c8869b10561e1407480af22b20ed4037833f24fa215c3338df0867f00546158b8500e2263c78441c9867e05f407480b7002a11d40e443d787d613e4274433f816e00540748475172202dc00a80e908ea0cf42ac8441273e1a6c41588350ee21e143ce833f07ae10ac9a28a4927a229ea215c69b105243c405b842b176a2ca443d8b66885710ac27a8b2b15d22dd2215cb5d0835) (q (ReplayFast.packedGroup 6 0x10c842800b210e15942b589ca838f010ca31870b0f922ae40e3456b806e103c20a907f1dda016c04245658016421c84283cf20fe15ac84082910ac915ae02184271dda518c38587c9211611bc41e456580160f3c83f8401210e421425780430ad642042138eed28c61594383456b879e41fc200800b210e42142578043107e1ebc2b2c7cb0a0d133ea089258864711b4681429189ba1384844930b1fe1002e84284af006e134483f829100160c1647c8eec8017002c021803d28c61c0c3d1806b08464202148d08509a241fc00584af008600dc9ea8eed007a518c38187a300d60efc8408399038f1ccc841400b806e100c208908100163bb20d0c03711f1010e0219084809b048c08f810109a5010e021804d02623bb2026c1c7009a40b401b8565008601348168e21035a06847f881cf029635047da41c7806e013481682910342071c0e541a1808604c40d09081009a40b40d68ff1036242242728eed18ae319c0a58fb50246142c52e41c78522010c026902d006e387471081c7060a3bb4191928723e63ed400d814b02823fc2191ce211c3a00dc026902d0522071c7db43059f6e4882148c043026201348168037039a06b47f881cf00863bb40a58fb5052a4a1a0d0c0430262010c77681a106463ed41488d1f18ce1ccc18242918086013481683231f6a4a1c0298eed034200dc26781ad2246443c14881cc899f3bb42118c66860b014c182845a864701348168eed02963fc40d68159210e068483f84231b7e40643998c2121061204844852715750686021804d205a00dc70e8e2103423ed40a581591fe2421c0d6826d083a051432291312369068694384591f6e06b43e38c6680870c8c0d08ff1008641fc7768c6702961f1c7da4323808641fc01b8d5a8343013481693011f6a3da46df8278809303ec8904043806e010c2008411010e3bb2021cf69076a010c19180bb01be012412894bf1a9d0126026902d19f641f405d8eed00c6037c9a584870f82133c0e380bb01be0234354908b05021fcc02481a5034242247f890190ad6491a267c04d205a4d2c1c78e1d1dda38845c99451035a406463381851f6a133c36643238136117a021cf69006e021c2178427210e010c84040bb88de422a026c037009a3bb405d8ff1029223e47da40bb9b7e02ec18fd01903023ed2118c1311ed106a601b8086817701347768037101d013603981c10eca01347b48dbf0bf9013603981c102aa3ed468f8764806f02ec05f80370cbe03c481681a91ed2039c776804d02aa08c47da80530f0d01360d48f6901ce3bb4026908901e240b484286230c6a2bd20d4c31f1f6a03c481681a9017e060c411431f81e20c1e0c3902c84f3061480c41a9809a00dc33593e30e0a00dc18f907d021202fc0bb832320f2013484481a9210a11b406c80f101de40b477680630afe09e2136c105260501363328f690bb640b4026901903023ed4029914b006d0136136907f0c46176c02686051dda2adc380879f006e421405f810902f2378c183466584da41fc31185db009a18147768ab70e021e7c8168037210a02fc0c187172032420c08481790a3e3f42026c5db205a00dc05f80e71ed2060c0c390191f6a52c40268b0a84db19942ed902d017e01cc302826d0e161f2437890830e2e11547b44717830e1f8a378d08508d21c5a368c181203118162ed80370cd2197c05f8e1d1c4203343b245db8176030c06089ac860f147c7e8908284db3bb43118af4806f1c1405d80c30e3203043fa826d1dda00dc2ed90870e32188c0d9870b0f92188c84280d9017e061c2428fb508d21b42136c7190c46421406c80bf01ce03b47b4902d060e41fc0c381831f6a4064302800f2106147c234826d1fa10c1e378830721011bc684280ed205a176c843871907e61f0c69f80e71ed203b481681871f6a02fc37881830a3e208e00790188bb703bc2ed47e38c0a3ed22edc0eb0bb6420438c80c3018202ec3f187f5935a40b23f1cf691dda4214235862301b215fc6ef46f1817e061c70186f08f2f2b4438545db8e32030c70e8e210bb51c7ea0090828bb7108c2ed8be68e33422407587191ed115fe03981c10c4602fc2bf471981de3bb4078902d0c46421405f88390f8a15fe939857e8e2f188c84280d909091c160758f688c47421406184010c46421c207840920fe2ce484046f19f6a1b4630290828c47188c06186d11af641fa368d085082219960778eec8c4703bc62b46058306406407e8eb48aff37743b281550afd17f60c190188aff212c7da43f19b7e3fc2133c1871f6908c68168eed0eca05542bf8fb483471a2c9168ccf0dbd066608e8115138905b608a8974821b36e42be8c3d0bfa0432058c6cb19762d4c118408189e6499a033c6c30102019c2e2826680cf1ae435a808125fa198412885c707963574a0d86d10de2019c13186230162010407b87190e3e068c0b640818cc21b1435986b904a2199413985c708aa35748ff808101621c1438b86d10dce066419b8dc903b60fc471286510c0a09ec03288228ccb1b0c2e291f508c906660cc86648f2b4f443b7917924d236645e98db08f230c0432246ed865e2b12319d0bf185a4002318c11b1f42252a29bd17300de27821a3ccb9068e281224dc0391a0511ee352900487270074686434f869e0e4c76d84091db90e4e205840d208d) (ReplayFast.packedGroup 6 0x3ed403f8eed00c600e4070920d036501fe03f907f00fa41f414090890afe42040349085001a420c04980e528661f242ed407f80fa41f4140819b0022421c00690830126002c7da84b900fe3bb405480651fe2061c7b480ab001a420c1cc800b1f6a011c1df87a10f3e10e428f8181248e4062054c00d2106024c008908700fa41f40cd828100fe3bb40058fb501520a44055c40123d102a6008908700fa41f405480e5210902a600690830126066c140839900163ed425c804724961e941df407f80c6104c070920d00fd01f6008908700163ed4021908500fa126c776407d84ce3da40089087210a42240058fb500fa4204054907f01564fa2054c42d04ce02a203ec037012a06f4240828701ad01de8438401081e102483f8bc321010046844801100ee01f41338c57015347a47b4407da112421400890810086002c7da807d1dda00e407080790e161f24006908308e2121a03ec07d00ee00dc044409b80160a447da407d801a420c008908108e20e7403b907f00fa026c3e1908501ca500204dc7a31a7e002c7da8047001a420c21c83c10a3e16bc0a1857880ef10a403b407d801a34c203bd07f00224204021908501ca10bc776879728c50046006908300864ad483f908501ca004420084251dda122ca314011890244ec00582f500ee1452006c00b1f6a01f48168291002242040d0800c802301f48169085015241fc06d9019011e065c08580bb0022026c01b827501ae06f483e82812115042e201846b00d24c3a06dc011006e026c06d80bba10a02a483f840308d601f481680e500163ed4844848503021f1480c9249017620fa008d085015241fc201846b00fa40b4072800b1f6a010c23f8443211212140c087c1203200449238ff081bf02ec18f407d801a421403e81a1210101f602180a920fe01f477694630e161f2407180a908ee41fa03ec23100163ed413c800d00963fc40859089034e002c7da80f500ca0234054907f008e010c01b908501be0434236908108fa1ccc61e8401084a09d4906807c821b100c235892d09ca1cac3d98c34815300340058fb5008611547b483052102421406f8187030a40b480c87271dda315c57d870100963fc4008810b2111012e0819302801b059c0068f69025a012c84480a92032421c0058fb500861154a18908520fe103c25c810d0a0e137c03b8ff1222e0fc2086c00b1f6a1f7490d8dd3030204320b3c00d1ed2012c844908700163ed484084dd08aa421483f883f28ce4fa2096c04b06464222086cff108a240b2025c00d1ed2012c22b80a92032002c7da80371c3a38840c0902d03623eda025c00b001a3da422a943120fe00dc84280a700163ed484384b9008e103c021804b00aa3bb482694630e061e8c99f83c2815300347b4809b006e02a4844847f01b714f40db80d71bc6474400d802f0212029c69582871b6d02ae3d287c507e502a60068f69210a0c8c025908708da026c0058fb5008600dc22a907f008e12e420780a9090a1f14924922b0f4a1f7c6d68dd3077e0f0c28490811fe20e54037847d1aca0794446894281534214843800d1ed210cc191845520fe103c0058fb5008e48842368163008602ac05480e5205a107413191f51fe241e482684df03b60b2c24e8434801b002c7da830700163ed413c812d0646422429e8eed210e0434840840d08fe036c84293ed223600347f8410d825a0c8c84481b1006e084423f809b00160eac0b390190a7a365c3a2817923a2006c08482430ece04320b3c00b030a3ed2096c12d035211f404e908700163ed48428185203210747f88167211214f40ea911a82cf037c23684df02cd06a601b831c825b06a42009081210e002c7da8043210a037c0c29019083a3fc4006812d08424222006c4e108d6010c01b8e1d0842422429e82111bc6161478f8275005e003489281a51c460c5483e442188d600448ca441d83564fb488b8103287a162a1f8c18120590c8e843800b1f6a3bb401c804306464212182c41d0e65059e046800b1f6a010c01b80f5034e059c13a8c3d060d099e00582668523061c7b440bb89ca0fc203bc03701760c7484280bb083e1ccc8418eed01c6002c7da8039008644643e2927300ed02ee05d907f210a010c1488eed038e06848414291884a1ccc69841c7a8c648dc55c41a188461cca05dcca920fe421402181a1084e02ec7f8907f210a421c207800b1f6a12e43998c3909be42242c2845a817702ec0d6875520fe421402181a19dda518c0e3870b0f922ae484185eb282102ee816800b1f6a36fc368400ba10a0684776800b20fe02ec2b5407f807a06ca005d08500fe42040059087008600dc20484210f8a49cc148908308aa3da46ee8304884301fc840800b210e102423581a11dda038c24242918016421c20492490522092a03fc05b006e01fc2108eec80ff421403f8f690086002c84384151bba1c2c3e480db0c0b02ec242407f8016421c02190850c463bb4071841500fe1812311c05b006e108621080848c0b4214005908701c610542ed45fd808610042108eed01c601fc2ed400b801615642fe81230a16134451b45fd806e23e42b2ceed2102421462b846b01c612142b287c48ad7010c2b545db88aa1c7a2bfc421178501f6776804300f901fe03f87c48ad7518c38587c910791596776804300ff49cc03f400b8246))) (q (ReplayFast.packedGroup 6 0x171c2328443004a34ac32d856701d6262406b8283230102ae04086b70bc6026c06591b90ce20ecc0128d2b105e46041ae80aa81031adc06d83730196111c0128d2b105e037c040812d05524604171835d01561764336412d81be00944178ada81c3281c0fd8a2e8103036c1b980cb004a026c07080810ada51c2040c09b01b60dcc0708555019600942238d2b01be3f8c096801516563eb409b855d088603e42fa85e90b02059c040850d0b2203c428683fe81031aac410808082cf070c0854081957a31245128a29144e28c43ed8080825b155406d8373019600942238d2b01be026c09b882f0aba46040bd833706c2119407c885703362caa07cca1f154d038609b855502ce026c06d8373025a03e40658025088e34ac8c0835d08ca110c4c4836101be3f8c0c38b991aa203842c041878aaa036c1b9809b0196110c22380251a5620bc06f813701f246041b0816708ca066c7f18d230b0232a44098301204a3d7c0c38fa483370aa435b85f50d1e1bdc2f485ad003a306c63e864115b906068df902481f315540b3846501b60dcc06586b7004a111c69580df1fc6005409b86cd105e110c04d812d1aba03e42b6818101e2065c36d83110cda175c0cd819d0852204c244419da21a05140b589fc83370be42fa86a51626050a0cbd16d0659060606b8e951fae4c7a07cc55501b60dcc0658025088e34ac06f8fe3013603e48368e9481f315540b38465026e036c1b980cb004a111c69580df1fc6026c096832d15ee0ac402d855508ca35740a382f70dca405482d905720a2417c7f58ee31f4a03e4071846f0296082a0b3c137013605ec0b380eb07da029a0bdc0cb01b60dcc01284471a56110c04d812d230203ac4c441678136036c1b99221019604dc2aa8025088e34ac06f8fe301d63a5468a832d053a072c17b86e5249a269c43989a4826f155406d8373019600942238d2b01be3f8c04d91fa825b155469e410d965637e2085c81f12f903d62aa80bb8176118206fc6c90cae451206dc0df065e1b24065844b0aaa036c012882f0136111c22180990d6e03d408582831c1226b48fd92eb03e611941ba85811952204c28683010e99042e2aa8b991a2a4f7207ac0df065e026c8fd80df065e1b24065844b01b60094417809b088e110c14180990d6e092400e802d03e6049c06b8555135a03ac23283e11c4e17d42c0869305f21d3206fc0cb0896155406d8025105e1adc04d8b330d9a037c4ac8d67194e0be4a388df881bf1adc79685550196112c04d80db0d9a195c6188241004a4e642218327125e111c06f83170cae30c400e8e9b01c30f848ba8e2681bf195c4f740db8a7a0092065c7490136155405dc0eb163d02ae1718050815329a442b8a6a81370cc42aa86b700461b3203fc1d31f8d01f62858e4b109d01e62858b49027101de0298c848097012c1f589d103862fe2025c9ed0386304a023ce8723f61d4a022d2191e01010e33c8b1c80733cd476a40379cf6507492b85408023107c8da400d955214ec1098fc68017010c0228eed001a10040058fb50072421407180790e161f24302400da10a0034841801120fe01147768043038d004601b83a3227646d4008902d1c3a3884023826d0a5219148984047a10a422c01b84812112011477680e30b92018c008902d001a420c0498047120241f2023c0d3071238dc8ee93371799011601b81a9006e109c006893a806f00448168045035a00dc0e68047002240b402281ad1c3a38840a28645001649048438011205a06b40068fb5006e072c0a28dbf1236463c80c949713c235e40b489ae808f00448168045035a0034841800b1f6a010c01b93030096006c08383e3039a40648448547222a149c62b89c90a16275a022d081002240b401b8ff1008a1394270908907c6421a022c5651fe20034841908100ee092c02387231a7e380c28f80452112149c80c8011205a06ac2008dc102f10116840800d21060e742388ff100ee0fd402387231a7e10ec2cd8e030e5205ec12584010aca002c7da80f500d2024c01b8e1f211622d431285cd0bf61884291904d008a1ba40ee807d086e406203ec069001a420c049800b1f6a03d41ce80450dd2075c008902d036211c469f843b0bf2380c28f8401006e01f483e81a500fe07442c390850812421a03fc37706920c0ca0991aa80fb0c849c04047801a420c8408ff100ee092c200839d08e215940058fb501ea01a4008902d0126010c01b8fe9026e24b41739465032a0af4844901920fa148c8268045008e10ec3dd86eb03b641e44718d95064215d48e84047801a38742fc804680ef002c7da80f5001a420c1ce8471008638743d587af1a7e44d421d8137125a0b9ca3285f9057a422480c907d008f22d41a68d9506421b6c405401184ce3da4023801100c62702008c011210a0394006908308e6067404984e704ce3da403b907f211609ec6e8907880ef011c1338f69210a00348418043038e2702023c011210a0394006908308e6002c7da8043080201dc840807d20fe011c1cc81c7090a3bb43e284250f4a4f9c843407d80ee42041338f690bfa421203bc401001a420c1ce8011210a039423984850f8a01dc92480ca80ef004400580de80230034841801108d24212008d08b01360044844807d00ee421203ec07d20fa0a040cd8011210e003484180930016) (q (ReplayFast.packedGroup 6 0xf5413ac3d30085091e02189751756152c13c41dd8086169493e83d28087091c0ee8983051625f4a23896b008625bc35c83311e5a25d4a628123280a531c5ac89cc808707744c1828b12fa091c35882a10086123495c9185076a13c408794312989010e4b8897b051625f430d898100de511c4b58475074a25fc021898483bb091c4b8828b12fa19bc4bd855903ba261435582911bae25bc57386c10c36260423a897f04ea25da148c1dd130a1aac145897d12d6042c146c61f0e7107764bd802512f21564345866f051a375c4b781dd12ea1434187858a851b0a2c103810b12f615644bb868b048e25f42f485f512fe249c0108e731612182c589850d12e9091e145897d054e260c14889850d661a2c15f896b06664a6c1468f2d12da25e44ba82cb03ba186c4b7824713010b2e3578ba6857f0a9c4c18291130a0afca26896e857f0a2c4be81fb0c3e23ba148c6ab054e260c145897d052a25ac085861f0d821de414890e112d90a460bf8290854f0a2c4be82a7130a1aac1b78e31132620ac30d896b104e26041998c9312e90a9e145897d253601ba148c8ef12dd0a2e022897a84b7096c4bd4267a1fa0fea12dc9770bea00842f4897f07d61a142f7897d0ce6156c711885d04b61434133875904da4d7213dcdd712dd09e6012897884b7096c3cd89e284b715744f183d30bea143401a80250042096c4c286d5130109d642e837704ea278c13bc50d20f609b4654427584ea0fac2fa802084eb0ddc355885d0d0a099c136932126ba1e6c01084f112ea18e432383bb1302187c8b8896b0abe0cf44bc426d8afa36e44d642678ab24c9c2c891e3004213c4286855d19fa25d2131c6a52089092e6c692be848306ac3c942318ab21c22108c65b042108a601a828a833723740cd42238aaa0bc210ec61b0655084e33f8b4a8423194c724420b8a9e2a42104c2d11c1507ce02f821c83bb04742498169102e45dc699402194c225cc0f98a6b03ba292c0108c99144900861048a5b0aae079428681dd1496070c0f98a6b0cde223c34781151cda28e415480211c8239142518ab5042a0ed402d85c114c602b46eb877d1912299a010c1f314d6077452581e50412296c08a81c31cda28e41548a5d0aae19bc52f854d0abe36840b180211bae283430f8212804307cc53581dd149604540e18e6d147200844a387f1066e082c0c9420984122972105d18d041508260ee8a4b03860824436420ba45228320eec1e503ba296c2a78a5d12e602f412b8a2502fe28e20eec1dd054e07920eeca6103ca463c51289731bea1dd43fd80450bd2298c532859503ba0a543be85b883bb0114531861f03b907960f28a6914c207cc53582110415084e0228a62842329a40f98a6b06de20ac5258a6100422ba451c86b90662011453188272342296a105ca0d008a264c53141f383e6050a0f2c1e514c607ce0228a6083cb29a4a2381dd852a28320edd29702f1075e3109188839b166c2b741c99e5a29c20e3cbab1cde29c20d9c9890b6906a649186de834b314477141a1a7ca4e846f984532206004a0cec6712281066e2ad89ce804b4efc588819b05f615b42a8830b035e224432e853f004a0dac0e5419b917615b40cd93bf15a61b8a0cdc0d3057e15443ae419985422cda0c3d18d0325060e94d8882830339a44da417b806a31120b3c50b12f504de02f806e825b075409887be81eb2b9c36040dfa5ca0bf206cc1990a760faca2c40bb88362712055c2a90b7902a61d99124808b17bc02291e30ab202ac33880d9015225a4366866100ce171c11180ba8153011406c80f501be03ac2f8921d038a02a207ac26f01bf17c40ea83d9008a02a206cd1f50b8a0752022c67101b217142ac81d504e21b34033804481b317bc06c40db8b42171a06cd2f301b203c42f88db90afa072c9a58c3d0362037c36580db07fe46dc28c40df8ce203c42f88087049a43d206dc0ab121d036606c80f11ab60e3c1268ac481b30e3c2e386611589032e11491b9230102ae06580ab0ab21ad43388d2d0b3e4e3c8ba40ab8b3e19c42ac8e23015609bc8fa80eb0b8e0f7405340cb8ce21564711859f291902ae65481d507b24d42054c5191951026e0b487948103034c05f80d1036230f43c7407b959e2c8c19d8ade80972aa454383eb14d100d604d80350aaa081c022c5c508ca01546b44035810201ec2aa809b006a011401280ba808b14f407a40358aaa02043388fe3006a00542f885e316de17bc17c804500e6012c2d093790b822ecc534404b8bc615543388fe3002a17bc55485f11c2a171c1da8a35155a29a453c86ad0b360a7c2a78643150d011604085e3006a15543388fe3002a2dbc2f78aa905f217c402587ed26f249c405485c7160e0112054c5c1067e0112025c555010219c47f1803505f2012c055808101522b92055ced71da6060c75540a98aaa1704232404b8102178c2aa86711fc60054554809b0102488476b85550ce23f8c2f885e3075a012c77b40358aaa026c05d808101960f741ec87ed0aaa253405582a9057a1adc46c86711fc617c42f1809b0886009471e8d2b08aa1574417827d0bde17046ae866d01b60cdc18982d705ca262400580d91a4600d406f81811a4202a413f81c881bf3bdc7668ed31df609dc2358daa81b72bdc70491fb06a5032e04087ed0aaa253435b88d91b16) (ReplayFast.packedGroup 6 0x27847cd42e599a627f2167c06f118509c608b810a843b50c41e7938a838335b46b786cc825f35844748c8509a9038638d865109c21c5203cc21d231e010c16780e109f600842f985ed060a392c19c8079145a0a7c5458a99152e04545a286af092e16544d940e1859e0384199812f1e5a198c38d895712b904be167918f03820b3c021918f022a3e0c0978a151f4604c400089dd0c4e3f7a097c39104e103861678043043a463c07081c1025e045417d85e50be628c401082e5263904be8c7821d059e03840e08043025e04547c141c1a4ae2dea070c2cf008608748c792a50726206479180e1025e3fb421f94710382155c2c840e1a31e0b3c1c988191e46043c5038a2f01c2187c15d87750ff60c1c2f68e6714610c1e138918f021e010c16792a50726206479180e105761dd43fd8a2f12ba40a41c69293192628ca167c2cf043a010c8c78a2d175602f453842cfa31e087416783070246010c08b8d870ab2366c185854f10da095c3eb8a210ef20cbc15d8ac501c10c2e021812f017a3e0c01b8226860f010c08b812317d2289c21f8f83038250749e942cf8086045c091821d231e19bc27d84f700422fa451385ed168a1a2414f8a750ede1dec1678ebb066e0c1c53d8345177228ea183ca2700862fa401292e714de125c3ec86890aba50742778d590b96258a182c6850d1228c217dc2071f063ebc09780e0843b09c4021821d14da29fc17d850114ba0e449eb42fb94fe156417d8a81043a048c0218a6d0236361c6cd8207142207ec7d742fb94fe0874091804314da046c2ac85f305f508762f78a81231e28a42f48a830d0e010c08a8b450eea1fec3b7829f0ab608745428c930eb229fa17dc043004214048c78e7325be3b147308ba908223f6a178cf4f251d0b9e8349065080641ba172c3fb236a135a171d38b12ba136a138c5f505c609c4353865d0042010c172850109f629b47318a7e85cb3f1c4ae911085c71a342fa8d5d004246d462042cba1a643742e7909284e31a9c087865d16f605b608e816c84b70454a3c42138d960ccc0e782130a1a08d436286cb0ce603c47db423b903644ea109c333039e0114109423992261b7a109c0b10666073c0afc4750bed02c6199857d1b72057c0588899135a46da058c33304de02c40e7415f81e230f2096c12d047601140af812d047208840be821282bf04b40af823b952e17c4758415f825a057c11d412d847204b44868bf5042605f40968bf5042624340afc4a1047104b66ec861b0d5a08e4096815f09e238c471c92b1076a19d473184a504b6150c44e425ba7821d6c6984239825a057c6bc89df0d5e08e4408861b2562096c33d850314d9096e958863f0cf6512c4ea42398d2e0e6a096c4f1047213c434b812d1c96311c012825a825b1554278869703a630fc012886504e220441e885e7025909c6356815f1715096e27884a31c8a392ca2183b504262274a1d82208473277c5fa8e4b0427010c27e8a5c82bf057c113815f0472096c2a684f909fa084c4e4425b82be08e4138850504b509c652e8213894205f20afc23909e21a5c012821302be313c7228c6f04e20b2c27c83d919690b2e1ec8a6284e313c434b821302be313c72283b51c5a043c35f867706de20ac3b685b70c923ada0afc21309e209c40af86770fee0ed4722884682bf08e401284f10d2e0f540af42718472084c11dc0451a51084e2788e4b047613d411c802514f608ec10984f504e208e416580450bd63252165c2390a921afc27886210b36162c408855d1a3610cc8cf42718472011464b4213847613d453b836f105243c44188803105608e433d84f50a9213c43fb8213076a0b349ae85eb006a08d46aa86090aba2eec3548b95180d08ee11c80250d7e13c4725823b157e09c433b836f1056201c16584b50fee0ed469885eb086638d463c42cb8a9e31ea138c54f18fd08ee02282399756152427882710dde19ec27c8f1b0f020f3c09c8101021e1a6c75b882b05421dc452082bb03ee11947918397133a08ec11c427189e21a5c6238e4b1755051694f8a40824b128c08c84550a8903b62ac80ed0b1e15c41658693279e05142c8868b05fa196c7138423085e0b349388baf03aa4934354800b040e4bac9c7810b002a433c55440ed85961a2c34982fd0c9e2b0420085590d6643d407682e31c36075413885371d723f147d281251f910b8e16685730ae21aa469d42cba78215644a682cb05a20afc16bc4291a6d0b462b98d81279d0b2e2ac8ca90b1608d42b8894d01e20afe06b82870dbd03b609880ed1ab6075201cc0391fc90a9e4c881c315b10a461dd86308517046c4de427ba5322902120cdb9048109e62ca85b284eb1d7c1ec817b093d013602684da84b715344f24117822e05b2123c16b0087091c4c2804312f600941e9424783ba010c2a4828b12fa0a9c12d85e9130225fc4bd86210a1a4d74304855d19a1077602189e304f213c44c18247130a37a4415876d105219dc02186bf051625f40ee89810b2e24741da93d907a600d44b741dd851625f402186bf13060c6408586730a9207744bf83a904f5091e13c824702ce09d4012851a84f3260c02186bf051625f413c897f1efe0ed414882a793c6010a13cc98300860a2c4be81dd130209e44c286770fee0ed44f18291808639141e94279851625f44c18981048e))))) (q (q (q (ReplayFast.packedGroup 6 0x724057877100020f6c00980610116112c36c8769011e024c0468091000d022e2ad877107b6018436c8769011e024c046809108c6014c08c8007800e21846ea88c0800f023c0498dd51281000612081c9000211241e4849e8003022c120855b015e1e1495d86d90eda07242fc808f0126023400386490c960a7c0ed824502ea03f40e28017076a02b40cd8001056616ec79c8941064214cc7b3844d1ec1066e2ad808b0392076c1228017011e024c0cd84551f220acc80b40fd83b6345404581c9048a00cc07e86730d6a0b0c1bb818f0d2e023c0468b551e7e184417f8f4b13b603fc45182db0645076e04581ef053a09746d280fd03b600ca14ec1c90116023c0498091203a186407e856884bb0724045844503b600cc07e80a7238a030419541ef8ab6022c0f7825d08aa076c00b425d8126024482982b31f7907be04680911eba0acc00041db8392022c01681038b560b22003c2410392022c0038667094e0b22003c2410ee20adc08781c50ab602bc26c80071ba2040a0cdc19b0391040e0e4808f011a040c79f819b8636324a081c08b0392091401987710586063c15b810f033619cc35a83770d2e040c6dd8b550c2207bc17f41038116072412280330ee2066c339831b0642040c12e837903b6394212ec2c306ee063c34b82fe83b7063c36c87850d260ca4a23887e800f09042ad8771056e043c26c83cf015e20a40038091011a3dac161837725c2063a003c1c9031e022c04780930122115471f901d0c3242648f985930b4a15a481988a3168e040c33c909524423fd437a8ef109c6001a0cdc66b053a0adc08782f504ca27ca057c2c3048220d43ce87710392022c11f85a90856072419880af033608fc0fb82b5053a38141d881da83370e9c0fb82bb021e066a120c31311250726186818f04820724715424192b60974415824084bb1b643c28559061a063c047809304ba511c01a88cb1292375c6cc867312490c361868961008a256a186c18f061a0726404882d03910c360c7831d063e228c186863b0c921a6c41587850db2178c194c2c3011e024c048896526ce23dc01a89411c5224d2186c18f063a0c7c45180930122183430e85e312ca2324443832d0586023c04980910f0a1b6418688f7066200d44a08d99124246844aa431f812602449948965008a257a18ec2c3048220d43ce8923031e0b0c1bb920500290c561a8871085870b0c0c78315063a011444f431d831e01bc450431586de22c494d888a85870b0c44543138e7a0c72161c2c310560cbc35c873d011e02347968312860f0ecc0bd42c3910a20ac3c292ba84ef1e1495d888484bb4aec47d4241831e0726096869e831f063c18f888a831f07240c7887e839322b42f781c903f622820e4c8ad039217a40c78207115a024c0468091114609047ae8f6523723d6c7b385cf1ec617d471e4241831e081c18f808f012609dc12e901700ee0904a4d885a84bb063c910825c84ef17d4456425d811a024422a8e3d060e219c531811504b907262f788ac831f063c0e4893d063e063c483818f011e024c0468931092e0d2421a418f8392063c13b854d0a9e246213bc8ad031e1524286858b0aba072433782771bae15344794277915a023c04992bb062a1e2c08787e915ba123c29982c2831f22b40e4866f011e024c0c785570a1a375c2c5855d04ee1fac29788f3062a0b0e08a887084ef063c456866f0aae375c18f87430f1a0ca4047808d0671063e0478093031e1cfc39d916722f249a41a688ad04ee1a2c0e4866f12324aec08e88f3168a0cc446d8ca7193e12ec4a98d610585063e0c7831f011e02346e68902831f023c046818f063a070c435434d9b3214c424b891484ef09dc18f89090392253c0478093011a24e424b8435038621f213bc1c9011e024c13b893d069a1cec8bc8e2912610d3613b831f120e023c04681c9127a15340c78349838621d213bc1c9113622b4196831f011e024c13b94a906620d24482878b0fd238a213bc54d011e023413b87eb0e860ce60c781c3008509de456808f01263664714852f0aba1e6c48a41c984ee00941b5834d065a023c0468a4106620ce43bb87411b9a072219cc35d168909de13b833886d709dc1b5833992be0d3413b88ff066222b4196833886d70d34456866f004a290446f83311bae329c29a8952869b09dc456834d06d6257c720810f06290dae18a835d804a045443a434d811e02341ae8025069a29c21aec277011e0234495834d96524aea19cc551166509de13b833d113d09de453834d06721aac456831f0116023c04692bb06ba23dc30d891711da09dc520435d86720d3495d8352869b024c0488789100a4ca41a688a286a70114520434d8bd222b21a4c31f06510ce619888ad065a2c5a195c08b01ae03ac6d24329a576239a191cf3b0b9e50447a1431f913e22b4191832d063e0cac047808d10be0ca445e432d8e3a36f2195c5591b350ca66e58dcc8647227c45680790a1a0c7c047808d10d622e408a831511da1ae40bf88d5118a15246cd431f80f21434047808d0122094418f886b02460454000825d062a488449088ed28361bb218fc07909e2153c18e873f22ce1f4408e92d8863b023c0468dcc862b383c95d43139b9a224a188c3e50f790c2e2cc8ce306510b0e161880a860f130c626841118b90c16a118af885f7) (q (ReplayFast.packedGroup 6 0x2ac19b915b08be47a402a8301011e147484683ef169a4d9442b4055800a171c00683a70b4205ec8ad8122800b0f6402a81230009015602283d9175600341da85ef052a0e9c2f885e304fa00548468058800b003419891d707ba0f2c4f98d5d07b217bc14a82970be201140208301073614740028b4d023a2762020c3312216482c61e81d113f60d7c193400d8be201042f185ef031e0114846851b00aa31a40d082950b4600b474e830107de01fc00693b7256d010608980411da24ea2020c5ef0226063c2f88045211a146c2f18fd3052a01542d78251076a17041e583dd236a068492786cb15ca09844a684610306110c5fd8881010200843018b13069e0104752874b01b9060e846875b224a034c9058e4d23a2060c69a8aeb1a5e23847ee41a18be217bc0d0939d039b098462f41a188a637ca0c7c5f10bde063a089c5f10bc606842e38d27034217c48f485ef008a044a0d0c5f123d217bc2f18295008a146c8da81a0830743241a3860080ab01540e682970be209442d785ef052a015417c81391e46011484685e324e23dbc0ec81830d9607fe6ad846483b3417400581d9008207fc77e41cd8bde04e479185f1008a423414a82f90bc6028c8f481cd01a60ff46208020839b0be477e81d1207a048c03f815503b904e62f885ef027101562f885ef008a146c2f880550d9639cc34985f10bc6267c2f78295034300841808c4080ab17c479186930bc6267c1b380670ce2460c0d08183041609cc9418054830735748f493a88227146c02a40c5818a01145c040c5818a011461240c583ee437c3b7926906a6431411693e5002a17bc5544027852a009a05dc1fb051901b630d91bc80b32aa45438a3514f22ab414f86ad0399009e2f78243004d01560dc8020804f01641b385e300aa009c349800704fa367c04480c306ce011434980070d6619c435492eb0dba15ec3f68749098a307408940278052009c1128b572729015634980c50b8a19c4335806d00aa46cc02c827d0176022406180070989031613e8669060e02ee0c1939481130d9c06b929b1d0d016634980450be2178c4cf81e1211a0d9c5d586b30ce2031405f8369106e15dc0d881bb114a0bcc49b866901120c2c2e28059037208a450a80ba861719a4183c87b0b8d022629180890b8d090e02281e1061908a60dc8a6883c3024c00386b307b23cb424f83070669024e1ec8092824f07847538f95015310340104093808a024c72285f10bde146a02cc05900d9024e35980930dc60e047964093800e02a424f406d8d6632ba003c0450b3e4f94003806d0e22024c2e392f921f60ef41ac409387b2001a036c00707b2001c9f2859f0b8e4be41de830b0ab6090c050829a800f167c00380930b8d001e00385ef1be6178c9f280450a7250449a887250b3e01142f882f908aa4234572800b1dfa3dbc85e90ad188201b2003c0450e222c3c00e802d024e001a049c7ef000f4d449f2859f008a001c38880930b8e43ec6e78358812701142f793511be6001c2f8908d27ca178c29c872528221acc33883b50452114c68490bd215a002c2e78092861b17c42894007808a14e42f782f927ca178c392800b1be650441868aa90be24234003430d8bde011418683138be24232186d3e50bc6011429c87251be6504434b82f9001642b485e85cf00190c2e02293e5034243ec1ac833485ff0bfc34f869b0cf219ec1b78cb70bd6227217fc2ff01061a7a17fc69f1d621a6c33c867b0bd62a0a041c693278213c4096900d0dbe244c65440018002020a17dc00109cd0b7600091f685b7000492542c980021e0a161c0010dd50ae6000926c856b49344c142a7808a17da14ec2e5054e511c611427787b605d2134c6711445097608e8f210571095e65e877f194104a60948118837b06f42f48b1b151e06f4509861f0b2a095c7338a2b0ffe1de494c827d147d08764ae821c84af187c0fd8f7521bd090616e8e36837b0a54135868b127e090436f81bd2459090636781431102030c135920b245a12047d486b30482117c6ad949d0d9e050c20086b30b5e3cb44fa936102f22442120c4010cde47a494181b90d4a2eca105c845095a093a0f2c6a51e21066e286807882872a540cd81e5028617d454941ef94fa29bc4bc8257147d07962f885ef18b1066e0cd869703c9066e0cd85f103de32fc14a9447142507be166835083b703b425081228337076c0cd814303de09a465f806f06ce1acc7969279173107be51f82a114de047478641db833609f40e4c06f1519066e2f88020831f3c8c09cc0450a3503f608d8b2680ff145c03f40af9f620ad2056c5750aee1aa2049ca75146223841054091a3a205e400d830a811f0c04045408d804a074a045c123039e0b9417d401382ce04e2003c6fb215900060c7800110561a6c33d88968003004c00081c9031e09dc04584bb06de001c34d408b811607dc009827703920b0c1bb80e9016d022e000818f01161a6a009c0130481022e3b890ca802700040c7801322ae228a009c0010026063c46394470bc62552009c1c90d6a063c16183772342011419a80130116228c2f58a63126a13e4763408ba2ae063a009c18f00de0dbc34d827d000f19ec49c400184ee02bc1208001000e0f64103400784821dc400081f70576043c15a864b0232226c36c808f01263752000c2410ab6) (ReplayFast.packedGroup 6 0x45442c88bab211a33c4708825925722caa073c0e7015e00846fc8e5d09fe2b5206fc0af1b5d031636380af013a037c6a180c500424e2c076840b1c86094c70640ed9a16094c68240df813a51ca062ce0704a638ea057c0af0d8e2532057c64f0cae02bc06f80ed07220e2406282eb05da0a140a0802d1c01037e07888fd039502be05780d98ce6048c3638043022e33dc077813103fd02be06c80430ce6048c36386c90cde02bc6af81c1029e0bf416c8d56815f19c433786730a6e052c0aa80af1bb5036602180730ce6048c33780df01b2145c0e98def02aa360a06fc64f0cae19bc92680df06010366363858f1c4e19bc0dd930701b2006c18080230532029c0ea40d99bb61b1c3648d0f01b2055442581c081db034c068864f0cae0e441c48e6505da031206cc0d91b39039e338866f040e0432062c6c70ce21b2433786730246031206ec6c706c90366687814f1bb5031629b81c0815f0b646c840ada3c20b22055c1151f19025e0d384e50571020e0418097025a5012041c08314e1025e003809714e6001c04192f1012f020c03782ff10561dc413e809194e24f4452040838006002c04882ff106a1e7404181a91499020e0488083280902460058697012e0b3404882310127156416882bf047232a414482d7054d0246005830f0db9002e0468045011a002c04880250d2601bc0498aef0c1e27a2049c0911002002e04680450d161a44554809301220234349865b0c9e02ac30a86130e4a10cca0893cb291a0a9c8068351004a1b3c200814305f22cac103905903ba0bf408d84f7001614ac2e7855d1f964a9431940ab8d162a1a049c0930d221a2c2fb86910126076c046409780060052049c0450119024604680450d1629e4349806f14e502365388693012201bc0468bab0cea024c2498da281271a4c0018015000e1a4c001801510b232fa003c005000d02463458a9c811b1a2c0e94003852a000a020c6af27f100fe95782fe8007000c0228003000e04b400181e1007d000e94d8027000640341a8402780de2a5a001c003004e010417f8295009f20ac3b880808083000c020802700de271c046873128e2013a046c06f0d2e0b3c29b869910561dc499e4081a8e209ea027c12d0d3220ac3b88058800701040ed8002808317ac001402786aa07ac14a8355065e000c013804f1ace01040488179001e00b412480ed06b101060138295009e04b46b3832f0d9e000c20081430d5e1acc0d581b711ca478c796806f133a01042ef404f86aa523c18a400382661a4494d81eb06aa220c0338629004e4a6c037899d026607ac1aa8bd111061a443598067052a000c1c091c71e5a023201bcdf51661009e0278027113202b2013c0251756013c2ba8035004e155410b812d006e020494d808d80de2e240208da681030ccc7c382e100cf015436f4059a532358c598405585320d6a027c04f0aaa450404b86550c9e088c370829306b5013e37186dd0532197411180c680832af48cd8bac807f501453840378d5a2ff495b886e804f010401286970a2e010401381f7004a19c434b8555228202346e78d85007e2eac3b089a1256d009e35986712306009c32e866b09560e2c1c08db30dc23e140564027804e170402080250d2e0f4428e83dd0246155404686b30ce2460c1118b39009e1a44349803707160e3c883816b00fe0364856404f8ce21acc3368041004a1a5c01383d10a3a15549da83dd0ce23f8c605888d006e1acc8c182fd071e441c12340278ce215540208697011a1acc8c180250b8e199c32d8223009e01543708059004e507202cc059004e4b8a02cc5c70cb616742d181230d2e4eb41158ffd04b601fa02ad1410d660d5c1c1837f018e259c12380e708c9013e01285168083154c0ce8092801b011454e4005800a097c00680050b861852006c04f008a00140fb800d05fe20ac3b8827b001a013c17f882b0ee2019c00281f70be217bc14a8045066200d413e82a9052e04b4291804100aa09a428940558af2015415d810f06022d34a2b4055860242ea027c00d00ce17c42f78295008a013c198803504fa0aa4134908d0a260a5c2bc838700820b94825404f808a29042f78295008a30a42f7800503ee4a643b782a10bc62aa400685c50b86080410185f1008a19c4670859b00b22a1c027868500aa4f6c24b8cc280b319fc0eb40558aaa302ca0f93b9111a095c3498c3a809f13c4421908c801b17bc14a800503ee0114006804f002a0b9451a829f14b21dcc523404f801a013c14a85e3018a0012027c005001a013c02281f70cf21a6c4158771015d013e00285c522b200342f781f70be20114549804f00aa0a7c0cc404f808a0a542f185ef000a0be417285c50b8617c42ad81cf009e31849d98c1480ab3f3c12e8a78801b0cc42f7829500ce01143388ce7002a288c0474005801a0cc41d380670be217bc2f18295008a19c400288b70b8e3f4c334865b00aa09f409c8a0b1e5a0be400a908d10aa2aa202ac00d074e17c42f78295008a015400a805909e23c8c7e74059808a0a542f185ef00aa00341d38015000a22dc7e982f900160b9414b85c70cd201042d08667006a019c2f880592452491c7f39035058a2e0a02cc015155219c45e688410a36215202ac045052a003414b80050b8e19a402083a70b4205ec32d85e3116e3f4c2f780350be2))) (q (ReplayFast.packedGroup 6 0x30c069809501120f3c062806b0bea136432e866301be00f4a11929105d900f618081be802700f42ad83cf0026039c26c401380462e6401e805f0026156c35a805318aa18547a8810101f60c1202fc0e712ad004e011803d079e156c5cc81310d6a017c0538ac109b2004c1808645132e1d8a053c03d014e039e3338614814f008c5cc8053079e156c9dc845b08920de462a861501f60c04108405f8ab61ad4011852c807b00f405380230ab60f3c26c8de10d6a017c3a792910c89029e2ad83cf09b237849dc80a7002e354402340a780461ad40f68790807b008c1e7855b08b618449dc8b99089201ac35a805301ce1e044ab8f7906f219b4267855b079e47140628053014e059c9438131095e100497d931b05322bfc14e8219007a40e2073cb99079e156c09884c90bd61efa035c66b111a014c761403d9dae00f403587a70e1636d481d40b58946464405a91b7286e05da06fc17b24b103164258141094e136205cc08305fe20d434b89af13762b9c43240719eaa08fc64581b280b31554039401580b200540108045038d005602c80150bc6167c70a8c6d0b8a1a5c022855b067e008417e851b0f59005602c8071002a156c1e6921d2749005614c801480e3001402cc06f006f00dc02c807116850166011803700b2008405c80c501be155c5b684f91d8e20ac3b880e71bae03c2073c023279602cc19a40df96fe031601b8070817300dc0388037002a00845c680b916da13e4763882b10521b643ec803500e62de49b5855f0d4221a45c340b996622ba40768de880b3008446b808300b100de010803700de235c001805980b220ac3b891732806031201bc06f0042088401b806f0006039a01bc02301be155c01b807300de0a546f4882b10521dc43c287d9021a437c0928fe30172364c2af818081732c0c05c8bc6824b00dc6f4882b022f0104039411380463f8a086c77100de008c2ab8fe301e326c499e40df80de471c06f89b100de00dc03991c70006016441487d913ee33646c98caa81bf078c0378b7e806f01bc0018037238e0164415877101be4a7c0f180351661037e2518553021e135434b80370a3501666f48cfe806f01bc01a811310561dc499e810f00de00d4089882b0ee200dc001805913620d1406f4059806a044c415806f00b204340b180f0822701bc0108221000638bc34c410d8ee21e149ef8037806e010a078c4a30aa613546f580031bf604941078f4080b3008c251855309aa37ac03780350042088435b800300b237ec092820f06fe1d3202cce2f02c61a7441587710f0a01649ef82b317ca010c5988135178d03b627c8b6c81cf2e340b28a0281bf045450140c5968a2d8205ac0b5036a150205ecbb3004102e612a830880fb0eec0104073808601f403981430d9e0084545888902fa29ba03ec073004217d4011807302862a2c05e8c1f038604547368bd70ab2375c0628cc900e6050c36786ab00422a2c586807d09d6321a039c0731526086c28280b901be070c46840df951602f40228c188173008c2828a8b0436045406f8557017a01bc17f83e9105620cc3b6873d0ee21d44945872f02220a8c0fe809f03862e746eb8ad6813f1bcc0b0815d00ea039c16183b70d7e064c0c6809f033e02e438640e78e1e1cdc40a818b033e05ba072c0231bad037e0398a9300462a2c10d850501062a543558de9278e20ac2ac80df104e1d445db8dd715e5037e2828a8b280a0114641407380e62a2c073855701be2b7425385ef01ca4c1c2c540e5817a037c20080e700e62a2c2ab82e3142a36e49ae80e50695037e54580df152a06f40228a8c81bf1b3c2f780df038604547368a3f01ce2a2c08a807301da016c5b840ed951a2a2c2ab804d076a03642df8a1281cf17bc5458a6f151a14041488e7d1636036451f4073817a01cc0e18a5080e702f4545850d0246045435284011f3636e40398eb90e4e44e47c0898680e71004039910916723e3a072c1bd1519037e52880bd95160a5405e8a9300062a540228a1313262a3206cc02316b102f654580bd00f214340bf822703dd02f606281c9152601e4545850d01b2008427880bd16d231cc14f85ef17520eec65240bd8086037c05e8a2a81bf01e4545850d14dd02f62a780bc81bb045402140d980f2144454540c5808a2a2a059c27d00e201bc5174071857a01c40378c43057a01c40378c110ef220d487789be80e302cc04182bd002a03142e4869700e2043c2fb80230ab64f245cc93dd0cce4e3c93c40c5857a01bc33e869b10561dc40628df51401031633e869b106a1e740598691035102ce15e867d00de1a6c4158771016637d450140b3868219f437c40af823a29c201dc40f0041008e06c80af00461ccc36380df1a85008e062867101ba3a1401182071d1e381c073846f007602ca06ec0af004219bc339840b021903163388251040e02bc06280ef01b9031612880c501ce02bc338866f0bee0084329864f0ce633cc68e8d051a4a2cac237808301f2343c07685e11a2e0a14034840925d645441c28d011a260394424828105f5039e05780210d8e039c6a6840b1a86351a073c0af0d8e03c407380af004219bc3398e85021b103428c8e9881e302bc010866f0ce6102c20a80ed0a323a22076c0af0d8e039e39980df92a2116a062c0df04a2031414180af0d8e19c4337867301ce) (q (ReplayFast.packedGroup 6 0x20ac3e7802b0042009435c8331007e017c01a8073097a29c201fc02525d2000a012c07f0056008403782ff10521f6441588070ee21db40018251007e155401286bf076e0c640fe8041123a0ed4036804f023204a4030812d021e10cc15b863f054a1a0c032806909da23c2027c06d008201bc17f882b100e009435f800306321db448e83b50056008449981fd076e1dc41288bab11d60444027406d808201bc17f882b004a000c3b6891d076a00ac0108933007e1adc3b8929f021e04640418bab026629345748a7a8083009403782ff10561af403f808100de0bfc415877100824a7c08780030eda1e1403f80250d7e00fc35b882921e20ea408b86930d2a33ac0b58cdb026630ba020c03f000601bc17f882b0eda1dc403f80250d7e0c640fc81fd0d6e00ac01088330e5e1cf412885af0d2e2fbc0888a41025a04cc5d085f70a3e1a5408b810f0086070c04f40258082009403f806f05fe20ac3b88bc9253e04544f5404180de0bfc157882a804b01bc17f882b0f9e00ac0109325007e155435b807f106a000c0208025171601b45de8ae700ee2932036c07f008200945c5803f00de0bfc41587710006037494f804308f2059c5d0404180de0bfc41587cf0056008499284f9007e01fc3b686bb252a2ff46478693021e045a012c03f00fe01bc17f882b00821ee430d8beb004a2902020c06f05fe20ac036803f00fe01040128a9a808301fc557403f80fe00ac010806f05fe20ac3b8882900e61c4c01f9299008203dc09a85b119b903de020803f00de0bfc4158771253e045403f806d13d500fe03f87130082291430d803f00dd02be19882a9006a08fc9a38e0480ff02bc07b86b50056000c34b807f039a017a07bc697015e0c0401580030ab61d7c73980b90d6a008462081cd2342146a05cc3fb0e6635da038cf551b8608fc0d98071168e03da057c295000502064138a768057004c001802b052a01fe05781230d2e0c0403f402b80561ad4009806f05fe20ac3e7877100061564072833d026601cc05c8081253e126451d4081810626e44db80f91cb100ae009806f05fe20ac3b680030d2e04dc2ac802b01ca0a541808171123a0ed48a78081049a017a0b8c771256e4a7c522413780060a54009869701062eac1808df7039e048c2d7861b17ee4adc7cd40f995d20bfa040c26f03a9000ea2380028083153403940038006010403782ff10561dc4040886325324a2c5668be313e10206020806f05fe20ac3b881371412037494f4003808201bc17f882b0eda000c2d7929301f2511c040804100de0bfc415861b105243c44038171065e0aa46a981f3143105c6040807300de0bfc415861b207e2822040c04100de0bfc41587710b5e00d418b808081db198c076416f8a7e01ca0b5d39724ee058c2ae852102cb46dc03941358cf6394a08bc4a31132046417a8265076a223409a85b6809f2bb46984041808201bc17f8835009e0cd42ac8117016a186c30f85af009a22a45908ae71599045e020833500de0bfc41580cd022d013e2d7804100de013c17f40418b5e02cc01a816f02d601cc03782ff105601040099359004201bc17f86bf0c3605c44cc8165131905c630d86bf05fe059c527816515c1059e17f88350f3a059a0b2c8290fb243c441586d91982157c0b28281233905be01a806f05fe20ac30f811682d701bc17f882b006a1d44039806f05fe20d43ce882b0f9e2bc43b08499131629340b3c1c306f9059624b84e923260c443504161866a005a0a1c4f3004104f60e18115030d04e601a8072826b164c55a41338ab201da092c5d90bba009a090d0a5213e149c80f410d8bde0434352922d0a220084286826b024204942f48be6824b081c09181a504e23e3a090c3f7016904368be826b1a4632a2080c2e70202418c202906682031024207906081ff06e4218802081ef1114241402380462cd2079c023158d03c6011929081db008c32240e780462652028c02300a1015e011805681bf008c21e40cd804625a2062c023019902d601193ca814f008c16f400980460022052c02327d5028e011862e812f008c07f4077804644fa035c023075d017e01190f480a7008c696403d80461b32013c0230cd9004e2fa85f10026196401386591539005e01193c88027008c1e7855b00264ee45cc875f00d604c401e87bf0a16059c28784f1014a116c002805302ea005c1e3810f00ee03ec14a8301039e09343d482190d26017c2218035088202d406893aa80bf2c042bc8fff070e2b8c727949e80a7004c5cc8131079e156c01e87bf0a16059c28780a508b600b41c98bdb0232198c37e8393005a1d7c0988301039e49340a080d31e6e1d6a026c0231c4500f601e8013173202941e7855b08b64ee43af806b009a1ad42d28f3713b50136026850b0a1e04c48a4875b01aa034c233913d018a025c264807700be014c48d8300812f136410f801680bf008c21982bd09920e4c08f824f01e6014c1809291070a03dc37387350c0e025c32840538046093461985d916a100f601180131732028c052855b079e4ee422d86b71c9604642518c75078a110c28585a7006605c437e8301027a26a405a4013879e17c400981191732456409086b700ee00f48e28440807b008c02986930bd62b1a009c0130ebe2e6492c875b01864874011855b00262e6492c875f0eb6) (ReplayFast.packedGroup 6 0x3f120cbcffb216a054c0a88efb24ba40ea0c7c0c91ded06368508efb020242aa033cd77008100fe8d9803e80ab0154033808c82e305c4859418980123e3203fc07f103a01a20bcc00906d9008e2ca802304f103a60b6819b01d105267fd8149207505c685b8527204505be01a816e82d700dc01a84d482c305c404140218832008209cc417004104ce1f38020823f100c010410988120082080c407004103c6205802081b71044010407580ea008206bc4130041033628080208193105401040b189f60082052c3eb0041023e28f858280e71504039408d8a8a01ca045c54700e50226225807280cf113c0394055895201ca026c4ab00e500d62a9807280331adc03940179eaa06ca00ac00723b9002e4c78944801304640cf854d00e6046406685af0016004c00c8c0b094637ac89d8009004215247398015066a0c040588c4107422ecc0c488131f1d005635b811902660c5a004c6b50032002c0098017023215240268d7708ea005419a8733003a00b4004811f261252b40788053031d008e35f8be08033153409c40178232002c00982a68017153c02740078046015401a8019002e024c00385ef001601cc3578b01143202ec550400f8042081c9c594710349002e00385ef0032024ca3880070d1617d400b899f000e1a2c36e85f5003217bc1038017004626ac86886a50042024c8a18066800f00340038093004601541b1800b0032061c17c8207031a45d481240078dc6001c0058023001e1a2c3528ea080cf04046ad8b12801f002c01182f8800f003c01180550032024c03380070dbe023c11b819722fa197432d808d0d96091430981e908fe15ec0dd80890dca036a033c01901261b7c046868b03c201040b58066811306740fd810e801f002c00c801701261acc0db80c90112003c05285ef03c2022a007c0c90112008c02a81b702f20ac4016800f1ac2491c0058019012602343458b65228609240e88325031e1b2c6ae84d88193024c36f865b03cd0226011800b22fa0be2005c02300aa0d5419786b31e5a002c36f402380460064902929b06c20582033c0670339008e36580190d26481436e83690046024c2bd91430192022200cc0190d261a2c05b80548033006402185f50042024c00b8295133e073c54c87e714fe13ec1f580c784c640e205ac187034d02960bc87450212031a033c1872685015602a806700321a2c04980b480ab006406b8cad1106029402a917c81d7081c01088251aba493408581a4814b01e435280170bea303401085ef0d66030c8be9231052a2ecc10384cd104a069408580a52499035e00c85f500f2024c28a40c7a2c6009a033c555129a00643458c8d13a6019c0d140b59afe2d9436e408f802e07c200cc0930231005e00b85eb048238dc04986b30bd202d414a80191e5a023a00cc6cb0bc6006423f8460803322042bd8899003102d62f585e903d60a1c05a83810bc6061c10386cb002e0a6c07780210d66350c07881a4816b17ac2f481eb050e38dc04986b31e5a02d414c8355018e07d48e7847f0bc60104289908d040e061c82a40b58126008c0f582871c6e450c14d4095830e4d0200bc095058e17a42f581eb048238dc04986b3050e03ac06b8481016a3cb400b851308b203fa05ac28704de0e049754093816a0434030810d008a06740498041035206d60fd8ebf269e1dd20d4c10d01d304540ee4093812602d614a80d9175e0c3c1478d38812702d4022801301d20dd4806810d2782024a074d00d06a21acc05a80e9234102d6806810d00164f0405a8351012603a613e8334816f4ba406c8295011d01c614b80e900e202da089c1af02260a5406c9392822706bc14a91dd1d2e1a4c0d493c1022622020d4c295035e4e4a0d3c8ef00d9068619d874703b9067e022819c8007000c648419d80062a92047c003011d0036001800c8333000c3db418f80060ad2045c0030115063600182e480f7000c03d404b8006012a0c5c0031551061e0018b2a8307000c5754181800612520bfc003163105f6001823282f7000c4f0417780062f520bac00319dd05c60018cd482d7000c66341678006233209bc003179504d60018cb0825b000c5d14129800630a208cc0031539045e0018ab08227000c457411180062bf2087c003162903e60018ade81ef000c59140dd8006233a06dc003170502ce0018c36813f000c5f64091800632f2041c00319c902060018ca080ff000c567407780062efa037c003158501b60018a4680d3000c582406580062a1a030c0031439017e0018a58809f000c53c404180062ab201fc3cb01b500de251807280571ae41548026802b11d49c68f508007005417f882b0ee2000c0158037008a024201bc02b0006005417f882b0ee200dc0878045028900de001801500560bfc4158771038a07dc022827a8057000c00a82ff10561f3c022802b14e222ac53f402b8006011400a82ff10521f6400985e3006a09d40108a9900e6001c54f83d714fd000e00a8003152e00ac2ac80370226290a01bc2ff10561dc400180368057000c00a82ff10561dc40158a43006f4a7c08a897c8057000c54b8a550ab2005417f882b0e7a03940598035142e01cc106854d027a25f200ac0030d2e00540228037145e004c01540158006005454b402b94e62e3c0ee40158be20052012c11900e5000e001806f05fe)))) (q (q (ReplayFast.packedGroup 6 0x12e507861f14e5011e75c80f11f8500ce00180790d4a000c03c8047099a143c0cd803d236a012c8f4804d1f9a115405f92df000e1c846a581b7006501360018079008e1334199804d1665012e14a804a809b000c02380790a1e4e2c126404b8006011c03c850f271617a48da85ef049a1334268805301d5011e00181bd0006011c01285e900f21a94287819b000e05cc05e873307fa0fec069802f284a0482023c00300f2143c2f4821507f61a9405e4045812e4d82020d36313fd00fe8359073021241c201ec5e9000500862fa8002802b435486d80a91e2d00362f78002801329047518cb28007003400140058e6600ca001c005002a043c00186af007d001600380b7000a002400a808306762902002c015000a04a2004c007016e00540018083026a1f945204003800e0054041800300424ba401b80150012156c0ce86ab00061fe40874021800e008400a8082804300545208005002a008419d81288043001c0be801500120674010868102690086001803d02c64f7c3c688510d82462c30d855d009a010200ac045000a02dc00a800300421d7c18081dd0006004c02391a1022a084c65491e3174a3f0c85584d103aa47a40d9404797e6395200ac005022618dc00a4045800a002400180130042001c0ee804502ea05fc023804b01f201a40cc87b90fe202c48c287db19f24a1427481be809701140bf800702ea0774004819d03f602aa023c007008a01040ee819d123e03da022c1dd0006004c2ad8021000e0014118823b008a02cc04880f70162070c01f86af1d163794107804c808b1aac01f80690d5600fc00280f903ba06640e180090006156c64d873d0db2064c04e846108662034044403f833a07ec30f80090e710086010803f008e05fc0208007008a06742cb80090129011e00380450006004c004804f0096067430f80071aee011c219808902c244bc1cf884d0c7a125c8c58090809f000c0098069014a062c023810e807f001c022803e808f000c2ad80050771011600180130d561abc0ba81a3030100fe00280210006004c0048007033a02ec07c807b00d203dc1a080a500de062c01f817f030e1ce201fc69505521ae406e80030026156c0028f51048a08bc2d290fd024a276c13b80a1008d008605b8003002600240228021026e029401f818a8043001c02a80b702fa00240ce8021009e2b9c360861b008211d408c4055800e045a027c00500bd01160028007016e060a01fc007016e027c09b819d007e4b1c30d804108ea290201fc007013e000c09b8681000a04b40be819d007a00fc02680410c36440201fc007013e04dc340819d0aba12dc37f861b00cd00f600180370ab60594046855d01121bfc30d8040800b001c01e80e9052a00fc020800500c100fe02281a3007d011614a804f007a011407b855f01d201fc5f18002808b000c5f1803d00120114027849701d200fc02a8d77030e10cc15d876f22f220342988169013d015601e80e9008200160228004809f00f414a80690006013c5f18136809f000c022819d03f603a43f087770e8200240b481910c9a24a201ec03f00060a5401e85e317c6067430f8009016901360448032807f0a54026824b007d01360108045000617c45f8403f800600840e28003004201142e285f10a3650c2019c03702dd00862fb8013000500160da819c8007000c14a8007022e1aac0028021008a03a40c381888043013c0328491000e045c35580051756074c0bd8dec80030a9400040038006001401080f9016e04b40bb81788043000c128800701661aac002800902ee04a402281871f19000e0108033000600840228187001205ec00281a51f19000e00380830d56043c0048005000613ac3b58313033900ce0108009000e001408880810d561b043a1813d03b900860048007000a02dc0be8021010203d403b4021816e0014036811d02f1001608c803f000e00cc002819d0c3e013408880f70042050c0344021833a186c020861f0d7e067403e8167060601a48aa87cd24d200841ef8f510d2a08b4184806e8043067403e91550fa6200c3da868103161654010404d800a067430d80410066057a01fc033000a067430d8041007e057c0264021814a45c42ea85d1027200842b0856304fe038c17d403f800a067430f803f021d00ce0038033009b00140d44033816e00cc036403f816e2902019c03f026a00fc5388005033a1aec01985eb031500fe14a8005033a186c02086bb08ea062c01f80910066020201fc03f0342293a01fc005033a1aec02780338542124444a93d0800b011401980410c3a0014087403d852a043a019c0450be2144c8468007009a015401f80b90066026c2f1818b014a04d2019c59f01121864122805929061ad401e831b034e0f74019409b82c205cc86b4055809e01142f8908d00aa04dc04d80891be5015635f8491000612fc8ef8144809b520c05b806d009e013404d8058809b167c96d93d101361dbc04492690c3208b411e8db102c600ce02a808d009a00ca0dfc1630aba0592075c0eb1b7e1d32090c1710242036c56541bd9f1201e20ddc0a9208506e645f8edb02123b620dbc171159603c485790210a4e42a20d9c1b31dea03c484e41b3823e036c77b41a9833a187c03041a780b2022422d41a5800e1aac08b41a3811235da0cfc1ab284906167b69023030a) (q (ReplayFast.packedGroup 6 0x28f202bc0a501623c42011c0210086015c31086ab001a008c551405780861884016806d00fe015c02d406d8c4200b403f80571d05017677085cf1dcd016e3a38a448047286c08a802280af0034551804301ca15242ad8a7700fa033414580d9017501460528070809f1afc25984b105e20ada026c2bd0035012602e8d88801703ec005404781ee002a018c209001500be169800a805b01e4005402b85aa002a013c09b0035006602d8c85001a002c01e809d0996016c2ad80270032023404480f2804f001c00f40158172044400a401f80de015c05c40038006043a00dc0730015004602180110042012c066854f03860df407e87988023010c0b6809104a2153c01080cd001a02cc07a92fe801f002c03c80fe8017001c008800b013e00f400d800f017a007c007800b0022027c01e801b001a2094023401f8092002c075816c801f002c008809f007a006c12683fd07f6349c00780a7003d003e024800b0022027c01e801b049a026c1fe800f01bd007e024809b003e00ac06980f9004d002e01e800a804f0314174401f81da012200ec0710386279a007c2a90092035407c80e880170084024801b0022145404d800b001e0074016803105560fec6a480bd098e0142007c01b009a16bc06a83fd017a0a3c007401d8022145400580270092006c04d8225003e0bbc07482a901f200741fe81b2803f0124112801f01da004428a800b003601342d7809b1b7e013c017810501ce01b41fd8e05001e02f2027cdbf02824c1c069816507fa02f455581b6803f004428a801b003e0fec1ed80bc803b004402685af104a012400d809b019e021200dc0490136021c88380c1017e007400d82250282352404182e88017198c361824d01de002a026c00d152d0126010804d007a013c02680111566009c73d941d24ae06cc0248529011611543a6408b836e022a027c3fb07fa00bc0698146809b0134008804f012e01bc06e91e912ba021c8838025017e006ca12874c81bb00f4008804f012e037410a84d107f602f206ec04d00de02169268042809f0134091806f02da02d47cd404d807a004403b816d002201dc091809f009a004403b8123009e3efc049809f01c60ff4023404f802201dc091809f012602140268eb9009e024c0088077010a048c04f804d008f011c0134085936e096c1a080dc8023008401e8107004e0044077938b021200ec0428c632139041e01e810680230084013801101de4e2c04290a3003e047c4cd41078022009a041c2a90105004608981070022063c8564113822600ec0648ef48227428c06d8efc820f04240788efc819f0bbc17482a9019d040e08381030192042478141079e0a430405490c682073c1c07890c2805300b4014801d020500fe0068207000e0104085803e8007041c06480f10005005600a81131e26042478c4113819203c486b41118abe2a7a087cedb0376411a022c5ff0b820112086c03d00c1031e013807920dd000e0638002820f06e40014033806627e207dc1e5000503e60198e4c81ef11ec00140f5806621e2075c757000503a6429800281c700cc5e640e180660ffa06ec0331371033e019911c817700cc73b40b98f36000a05bc0330af902d601987e6816700cc7d640af80663a1a055c03326d9028e0198de6814300cc8c8409f8a22000a04ec6a30005026e3478002812f143c001409580662952048c0331499020e0198370810300cc0e5407f8066295a03dc03314a501e6352800280ef1434001407380660bda038c033149d01be01981ce80db000c01982ad005a1a3c11282ef13864d5a034ca8103f62842033c00700b1009e02180030042009c0338205032e1ec40198069039e40ea013c033000601a481d81ad00ce3bec6df9301028214a47e2810702b242d4013850d039d009e001868f1cb60ab401380692076008403385150b0e162403981710e6606342e089f480d300840338efb02b6055448590b51f8a012407d80bd260e1ccc6df884b02e2034c0b280cf2275019e033903b00d242d40a881571ff623d47e24069800601a4033850f00da05240918fc480db04c447a8dbf030901a6033895d220e021c7e2801b017e05040a440678006396c034919700da1444033406d8066000c8cb910b282a50640d785ed10a501a60018033259204fc8cb8fc51ff6053485a8511039d019e00190b51346019c7e292a51ff605440a98efb259240ea033c15702b2053481d8efb027e3fea002cbc30009016600185ef00b101962ac81d500ca116a02ccaa700b2010a032d1e91c7a03fa02cca9f0066000c459805927ae09b4990405980b229ec03e80cd00c9016600980030ab62a240588a9f0a1a0b8c38d80030a1a156c02c40658276149452480d9143d01862ad91b5184d00969c5895d0049017e0708059846a028c6544057806636e40d8808e809729c4001810d14f600cc526804b1932010a025ca27000600cc526800714f61aac2f7805702da010c7408a3b00960364538404b94e6012c99f8f8c80af010c00680330006045452681c30a9a00645d5810d0a921a3c5398a7b0bea39b451d82a901b2015c5078089036a29da02ac0030bde29ca029c033015e4a5c0384033800601e4352803302da00cc091803d0042013475c8fc5008e013e0088fc101b63f12026d38b010e441c7e08fc50186007c08f83f91f85) (ReplayFast.packedGroup 5 0x4bc0098019942a0062012c005003600741af80d10552009c012803d035a032c1794025805a156c26d800500360aa400e835f24523f340048126803b00b42ad84d5094e05ac0038009000a05040408a150b2205cc00cc0e5007d005600180150039005e049802d0ab602fc061858b011e00dc73180191951004e016855b09aa129c0b5812f033e1632004c02d0439001600380130052005c54f8a410012009401b8035005a134c00280230142040c19d807a804700d401b802d11d2008c0b54029801200b4007816a8013007c00b80290222010400480708053005c05a8173209200a4820802d0076036c2ad82e31db900a600b80b502e641249c58edf005a03248254023990a0592007c03d00c2257400c800e802f155c03b85908017006c02185c90046005c010800b0056003410380b100d200a40ac815b01ae02a47d59061204e00642ff4029802e008c0058021001a02c403485c90056081c02d947f00b9002e0108017004600b42e4800b001a016c08582071dd600a4834802b97360aa4017402981e2031a005c02300b6005c01685c900a20aa4017802b00ae002c03685cf066e00a4777402f8d6a009c03580af07f100ae03a8051002e0034011805b0d6a009c016804d0c5618b433f8053009200bc01580470b9e04047f9908f029e052c01c80451f75011e10390692122011c0598fd9029e47841bd82dd1649014e0318023002e0034103802d009a18ac31685c90d9e0cdc369805320d2435c059834305b649ec7ec90912372185c25b918080a70cdc01685c9014a03c41658029805246e40188b4f0c2e4604365866705820044508405180a2005c0068207004600b42e48a091736290c0fd9069014a28f2028c017001a081c011802d0b921b3c1818b9b00a60cec059805120d101b60058f070b9e00bc77740538b922e6c02d80ab009300b408140458032011200bc0230086005c316862b0c4201340248ea300e1012602d804300423cdc013802d0b920294058826700ae018c03a947f21220124a3b86670cd2014a024c05b04a200b40ef909701320122029c3030d9e035406980f9044a0bcc861884b06763f5408d8b7b0121005e011805b0086008479b8251004e00b402686210c5618b42e486cf00a60294058826700ae018c03a806d0cd2005c06a80d3044a42440ef9097047e028c179884b022a3f5200bc5c90c5a18ac02680230086014c01080a5005a016c133805700c601d405882510c4251fc14b9091002e077c43b8049212d01b601082670162016c01694950c2a2d3c8489477009300340078049110241a40ca80ad1fb1016e01094ac80a7008c010800d00a6))) (q (ReplayFast.packedGroup 3 0x10c08d800700021afc010807d251e1ff43ea800f0c961302003c02101990006021800700b20134010811b001619fc2ca807d019a49843e987cd0ff6200c87885bb0ba2174c0fe813326aa000436b400f80fa13040279354801302547408a42800b012c001c021005a001c001800f003e05aa001c0130006001c00280170e42008c01680090029001601680090026000c06180bf000e156c01380050d7205ac26a8591011e199c0628018802700b40864003800a006c154802700260e4c001803d199a020405b81ad295d000e004802d003a02d4001401d805a156c0704013801200b42ad800502d6007401281ab1b7e) (q (ReplayFast.packedGroup 2 0x3e8c0668042800b000c01e802d00ca27d40168ca9232e156411a800115062b240a0805e8003003c00085c9000a019c0068095001628bc04d8043000e046c004854f03860cc4154803101fa1cb43cc815d02560dea005c00d012a002c22e884d0ee24f82007c003000200340088a16800b000c02a8001800a) (ReplayFast.packedGroup 0 0x84006803d000a00b40018001009614ec091806f0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39894 : (runProg 6 (evenMask 217) (s39894,get4 s39894 0) p39894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u116 := (R (R u120 (R (R (R Z2925 u104 104) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s39894 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R (R Z7256 u28 28) u119 119),(R u1 Z4 1)⟩,⟨Z897,(R Z4889 u76 76),Z897,Z897⟩,⟨Z1818,(R Z5610 u48 48),Z1818,Z1818⟩,⟨Z2731,Z6368,Z2731,Z2731⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4131 u20 20) u84 84),(R Z7590 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5761 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),(R Z6628 u119 119),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5278 u48 48) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2257,Z5970,Z2257,Z2257⟩,⟨Z3351,(R (R Z6847 u28 28) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u88 Z1634 88),(R Z5489 u48 48),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2452 u107 107),(R Z6152 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3579,(R Z7048 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R Z7355 u28 28),(R u65 Z25 65)⟩,⟨Z961,(R (R Z5088 u20 20) u84 84),Z961,Z961⟩,⟨Z1848,Z5631,Z1848,Z1848⟩,⟨Z2836,(R Z6412 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4167 u20 20) u84 84),(R (R Z7743 u28 28) u104 104),(R u102 Z286 102)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5178 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2105,Z5788,Z2105,Z2105⟩,⟨(R u116 Z3105 116),(R Z6700 u119 119),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4567,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1487,Z5309,Z1487,Z1487⟩,⟨Z2299,Z6016,Z2299,Z2299⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R Z4805 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),Z5517,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R Z6196 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7077 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7465,(R u1 Z41 1)⟩,⟨Z1060,(R (R (R Z5108 u20 20) u48 48) u84 84),Z1060,Z1060⟩,⟨(R u102 Z1898 102),Z5671,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2942 57),Z6472,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4223,(R Z7777 u104 104),(R u71 Z321 71)⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨(R Z2160 u58 58),(R Z5819 u48 48),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6742,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4627,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1560,(R Z5436 u48 48),Z1560,Z1560⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨Z3456,Z6923,Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4834 u76 76),Z758,Z758⟩,⟨(R Z1735 u38 38),Z5550,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2589 116),(R Z6254 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3689,(R Z7129 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z3984 u76 76),Z7539,Z88⟩,⟨(R u88 Z1104 88),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5691 u48 48),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2958 121),(R Z6559 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4344 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,Z5246,Z1384,Z1384⟩,⟨Z2198,(R Z5848 u48 48),Z2198,Z2198⟩,⟨(R Z3260 u128 128),Z6793,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z572 u28 28),Z4679,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨Z2418,Z6112,Z2418,Z2418⟩,⟨Z3522,Z6950,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z825 1),(R Z4866 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,Z5572,Z1762,Z1762⟩,⟨(R Z2665 u119 119),Z6318,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3729,Z7167,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,Z7295,(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R Z5059 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,Z5615,Z1823,Z1823⟩,⟨Z2740,Z6376,Z2740,Z2740⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4138 u20 20) u84 84),(R Z7594 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z5767,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3034 57),Z6638,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4467,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5285 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2268 u48 48),Z5980,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z665 14),(R Z4772 u76 76),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u88 Z1640 88),Z5495,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2493,Z6158,Z2493,Z2493⟩,⟨Z3594,Z7056,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7407,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1858 116),(R Z5636 u48 48),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2840,Z6428,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4176 u20 20) u84 84),(R Z7748 u28 28),(R u7 Z302 7)⟩,⟨(R u121 Z1274 121),(R (R Z5185 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z5795 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,Z6716,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4586,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1497,Z5421,Z1497,Z1497⟩,⟨Z2313,Z6030,Z2313,Z2313⟩,⟨Z3428,Z6892,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R Z4811 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5524,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6206,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,Z7087,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7480 u104 104),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z5114 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u102 Z1903 102),(R Z5675 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2946 57),(R Z6490 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4231,Z7791,(R u71 Z326 71)⟩,⟨Z1360,Z5225,Z1360,Z1360⟩,⟨Z2166,Z5826,Z2166,Z2166⟩,⟨(R u126 Z3206 126),(R Z6747 u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,Z4635,Z547,Z547⟩,⟨Z1577,Z5441,Z1577,Z1577⟩,⟨Z2348,Z6076,Z2348,Z2348⟩,⟨Z3472,Z6928,Z3472,Z3472⟩⟩,⟨⟨Z804,(R Z4841 u76 76),Z804,Z804⟩,⟨(R u102 Z1743 102),(R Z5555 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2613,Z6268,Z2613,Z2613⟩,⟨Z3696,(R Z7134 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),Z7548,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R (R Z5136 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z5698,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6572,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4376,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,Z5253,Z1388,Z1388⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,⟨Z3319,(R Z6801 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z609 14),Z4720,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1598,(R Z5473 u107 107),Z1598,Z1598⟩,⟨Z2427,Z6120,Z2427,Z2427⟩,⟨Z3528,(R Z6961 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4870 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z5580,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6328,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3739,Z7198,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3820,(R Z7302 u104 104),(R u1 Z16 1)⟩,⟨Z917,(R (R (R Z5064 u20 20) u84 84) u107 107),Z917,Z917⟩,⟨Z1831,(R Z5619 u107 107),Z1831,Z1831⟩,⟨Z2764,Z6386,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4150 u20 20) u84 84),Z7614,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z5168 u20 20) u84 84),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u57 Z2086 57),(R Z5772 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),(R Z6652 u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4508,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1474,(R Z5293 u48 48),Z1474,Z1474⟩,⟨Z2285,(R Z5992 u28 28),Z2285,Z2285⟩,⟨Z3378,Z6865,Z3378,Z3378⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4777 u48 48) u76 76),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u88 Z1649 88),Z5502,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6174,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3610,Z7062,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,Z7419,(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5097 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1866 u104 104),Z5645,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2848 u56 56),(R Z6448 u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4187 u20 20) u84 84),(R (R Z7753 u28 28) u119 119),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R (R Z5192 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2141,(R (R Z5800 u48 48) u107 107),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6732,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z509,(R (R Z4595 u48 48) u107 107),Z509,Z509⟩,⟨(R u126 Z1535 126),Z5425,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2320,Z6040,Z2320,Z2320⟩,⟨Z3439,(R Z6896 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4817 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5528,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2567,(R Z6216 u104 104),Z2567,Z2567⟩,⟨Z3649,Z7092,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R Z7502 u28 28),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5119 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1923,(R Z5680 u48 48),Z1923,Z1923⟩,⟨(R u121 Z2950 121),(R Z6542 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R Z7808 u104 104),(R u71 Z330 71)⟩,⟨Z1369,Z5234,Z1369,Z1369⟩,⟨Z2177,Z5834,Z2177,Z2177⟩,⟨Z3229,Z6764,Z3229,Z3229⟩⟩,⟨⟨Z553,Z4648,Z553,Z553⟩,⟨Z1581,Z5448,Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z6090,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z6936 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z808 u78 78),(R Z4847 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u102 Z1750 102),Z5560,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2634 u52 52),(R Z6292 u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,Z7152,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4019 u76 76),(R Z7558 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R (R (R Z5150 u20 20) u48 48) u84 84),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5707,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4385 u107 107),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1392,(R Z5268 u107 107),Z1392,Z1392⟩,⟨Z2242,Z5939,Z2242,Z2242⟩,⟨Z3325,Z6823,Z3325,Z3325⟩⟩,⟨⟨Z637,(R (R (R Z4755 u20 20) u76 76) u84 84),Z637,Z637⟩,⟨Z1603,(R Z5477 u107 107),Z1603,Z1603⟩,⟨Z2435,Z6134,Z2435,Z2435⟩,⟨Z3564,Z7018,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4876 u48 48) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z5590,Z1789,Z1789⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6340,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3757,(R Z7217 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R Z7322 u28 28),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R (R Z5068 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1842 u52 52),Z5626,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2771 u119 119),(R Z6400 u119 119),(R Z2771 u119 119),(R Z2771 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7673 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u57 Z2097 57),Z5777,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6674 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z454 26),Z4559,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1479,Z5301,Z1479,Z1479⟩,⟨(R (R Z2292 u76 76) u107 107),Z6004,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3385,Z6878,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R Z4783 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5511,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6184,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7070,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7446 u28 28),(R u1 Z37 1)⟩,⟨Z1051,(R (R Z5103 u20 20) u84 84),Z1051,Z1051⟩,⟨(R Z1893 u38 38),(R Z5663 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2938 57),Z6464,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R (R (R Z7762 u28 28) u104 104) u119 119),(R u7 Z317 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5214,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2151,(R Z5812 u107 107),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z518,(R Z4619 u107 107),Z518,Z518⟩,⟨Z1554,Z5430,Z1554,Z1554⟩,⟨Z2332,Z6052,Z2332,Z2332⟩,⟨Z3446,Z6918,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R Z4828 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1720,Z5545,Z1720,Z1720⟩,⟨(R (R Z2582 u52 52) u58 58),Z6236,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3663,(R Z7102 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7524 u28 28),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5125 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u102 Z1968 102),Z5685,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2954 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R Z4336 u107 107),(R Z7831 u119 119),Z334⟩,⟨Z1375,(R Z5240 u48 48),Z1375,Z1375⟩,⟨Z2187,(R Z5842 u48 48),Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z6786,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z561,(R Z4658 u48 48),Z561,Z561⟩,⟨Z1588,Z5453,Z1588,Z1588⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6103,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3506,Z6942,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4861 u48 48) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),Z5565,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 Z2643 116),Z6304,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3716,(R Z7157 u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R Z4026 u76 76),(R Z7568 u28 28),Z163⟩,⟨(R u7 Z1143 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5756 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6612 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4405,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5272,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2250,Z5959,Z2250,Z2250⟩,⟨Z3333,(R Z6842 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5482,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),Z6144,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3570,Z7041,Z3570,Z3570⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4884 u48 48) u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1814,Z5596,Z1814,Z1814⟩,⟨Z2719,(R Z6362 u28 28),Z2719,Z2719⟩,⟨Z3778,(R Z7250 u28 28),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R Z7267 u104 104),(R u1 Z5 1)⟩,⟨Z909,(R Z4893 u76 76),Z909,Z909⟩,⟨Z1819,Z5611,Z1819,Z1819⟩,⟨Z2732,Z6370,Z2732,Z2732⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4132 u20 20) u84 84),(R Z7591 u28 28),(R Z189 u76 76)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5762,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u57 Z3031 57),Z6632,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4431,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5279 u107 107),Z1447,Z1447⟩,⟨Z2258,Z5972,Z2258,Z2258⟩,⟨Z3352,Z6849,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1635,(R Z5492 u48 48),Z1635,Z1635⟩,⟨(R Z2453 u107 107),Z6154,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3589,Z7049,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R (R Z7357 u28 28) u104 104),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5089 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1852 116),(R Z5632 u48 48),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2837,Z6416,Z2837,Z2837⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4171 u20 20) u84 84),(R Z7744 u28 28),(R u102 Z289 102)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5179 u20 20) u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2115 121),(R (R Z5789 u48 48) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3106 116),(R Z6708 u119 119),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4574,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1490,Z5312,Z1490,Z1490⟩,⟨Z2304,Z6020,Z2304,Z2304⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4806 u48 48) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5519,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6200,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7078,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7469 u104 104),(R u1 Z42 1)⟩,⟨Z1064,(R (R Z5109 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u102 Z1899 102),(R Z5672 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2943 57),(R Z6474 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,Z7778,(R u71 Z322 71)⟩,⟨Z1355,Z5220,Z1355,Z1355⟩,⟨(R Z2161 u58 58),(R Z5821 u48 48),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3198 126),(R Z6743 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4630,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1563,Z5437,Z1563,Z1563⟩,⟨Z2345,Z6070,Z2345,Z2345⟩,⟨Z3458,Z6925,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z770 14),(R Z4836 u76 76),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1738 u38 38),(R Z5551 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u116 Z2590 116),(R Z6256 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3690,(R Z7130 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3992 u76 76),(R Z7541 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1105 88),(R (R Z5132 u20 20) u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5692 u48 48),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2959 121),(R Z6560 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4356,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,(R Z5249 u107 107),Z1385,Z1385⟩,⟨Z2204,(R Z5849 u48 48),Z2204,Z2204⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6796 u28 28),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨Z1594,Z5468,Z1594,Z1594⟩,⟨Z2420,Z6115,Z2420,Z2420⟩,⟨Z3524,Z6952,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R Z4867 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6320,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3733,(R Z7178 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7297 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5060 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1825,Z5616,Z1825,Z1825⟩,⟨Z2741,Z6380,Z2741,Z2741⟩⟩,⟨⟨Z194,(R (R Z4139 u20 20) u84 84),(R (R Z7596 u28 28) u119 119),Z194⟩,⟨(R u71 Z1169 71),(R (R (R Z5165 u20 20) u48 48) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5768 u48 48),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3045 121),Z6639,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4484,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),Z5287,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2279,Z5982,Z2279,Z2279⟩,⟨Z3359,(R Z6858 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4774 u76 76),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u88 Z1643 88),Z5497,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6160,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3595,(R Z7058 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7410 u119 119),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5094 u20 20) u84 84),Z969,Z969⟩,⟨Z1859,(R Z5637 u48 48),Z1859,Z1859⟩,⟨Z2842,(R Z6432 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4182 u20 20) u84 84),(R (R Z7749 u28 28) u104 104),(R u7 Z303 7)⟩,⟨(R u121 Z1276 121),(R (R Z5186 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R (R Z5796 u48 48) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z493,Z4587,Z493,Z493⟩,⟨Z1498,(R Z5422 u107 107),Z1498,Z1498⟩,⟨Z2316,Z6032,Z2316,Z2316⟩,⟨Z3430,Z6893,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),(R Z4812 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5525 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6208,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,Z7088,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7483,(R u65 Z62 65)⟩,⟨Z1073,(R (R Z5115 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u102 Z1905 102),(R Z5676 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),(R Z6492 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4239,(R Z7795 u119 119),(R u71 Z327 71)⟩,⟨Z1361,(R Z5228 u48 48),Z1361,Z1361⟩,⟨Z2171,Z5827,Z2171,Z2171⟩,⟨(R u126 Z3209 126),Z6749,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z548,Z4636,Z548,Z548⟩,⟨Z1578,(R Z5445 u107 107),Z1578,Z1578⟩,⟨(R u62 Z2354 62),Z6080,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3491,(R Z6931 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4842 u48 48) u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u102 Z1744 102),(R Z5557 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2629,Z6272,Z2629,Z2629⟩,⟨Z3703,(R (R Z7136 u28 28) u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4011 u76 76),Z7549,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1113 88),(R (R Z5137 u20 20) u84 84),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u7 Z1984 7),Z5700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6576,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4381,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1389,Z5254,Z1389,Z1389⟩,⟨Z2212,Z5865,Z2212,Z2212⟩,⟨Z3321,Z6802,Z3321,Z3321⟩⟩,⟨⟨Z612,(R (R (R Z4751 u20 20) u76 76) u84 84),Z612,Z612⟩,⟨Z1600,(R (R Z5474 u48 48) u107 107),Z1600,Z1600⟩,⟨Z2429,Z6124,Z2429,Z2429⟩,⟨Z3530,(R Z6972 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4872 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z5583,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6330 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3741,(R Z7205 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,Z7303,(R u1 Z17 1)⟩,⟨Z935,(R (R Z5065 u20 20) u84 84),Z935,Z935⟩,⟨Z1833,(R Z5623 u107 107),Z1833,Z1833⟩,⟨(R (R Z2766 u118 118) u119 119),Z6390,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4151 u20 20) u84 84),(R Z7623 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1222 88),(R (R Z5170 u20 20) u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u57 Z2089 57),(R Z5773 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z6656 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z451 14),(R Z4554 u107 107),(R u14 Z451 14),(R u14 Z451 14)⟩,⟨Z1475,(R Z5294 u48 48),Z1475,Z1475⟩,⟨(R Z2289 u107 107),Z5994,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3380,Z6866,Z3380,Z3380⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4778 u76 76),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1655 u128 128),Z5505,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2507,Z6176,Z2507,Z2507⟩,⟨Z3611,(R Z7063 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,Z7428,(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5098 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R Z2849 u56 56),(R Z6454 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4188 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),(R u7 Z309 7)⟩,⟨(R u26 Z1296 26),Z5208,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2143,(R (R Z5801 u48 48) u107 107),Z2143,Z2143⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6733,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z514,(R (R Z4596 u48 48) u107 107),Z514,Z514⟩,⟨(R u126 Z1541 126),Z5426,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2321,Z6042,Z2321,Z2321⟩,⟨Z3441,Z6897,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),(R Z4818 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5530,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6224,Z2570,Z2570⟩,⟨Z3651,(R Z7094 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),Z7506,(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z5120 u20 20) u48 48) u84 84),Z1082,Z1082⟩,⟨(R u102 Z1955 102),Z5681,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2951 121),(R Z6543 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4330,(R Z7823 u104 104),(R u71 Z331 71)⟩,⟨Z1372,Z5235,Z1372,Z1372⟩,⟨Z2183,(R Z5838 u48 48),Z2183,Z2183⟩,⟨Z3231,(R Z6769 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z555,(R Z4650 u48 48),Z555,Z555⟩,⟨Z1582,Z5449,Z1582,Z1582⟩,⟨(R u126 Z2380 126),Z6092,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩,⟨⟨(R Z809 u76 76),(R Z4848 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1751 102),Z5561,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2635 u52 52),Z6294,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,(R Z7153 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,(R Z4020 u76 76),Z7561,Z141⟩,⟨(R Z1127 u118 118),(R (R Z5151 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5753 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6598 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z4391,Z387,Z387⟩,⟨Z1393,Z5269,Z1393,Z1393⟩,⟨Z2244,Z5954,Z2244,Z2244⟩,⟨Z3326,(R Z6828 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z641,(R (R (R Z4756 u20 20) u76 76) u84 84),Z641,Z641⟩,⟨Z1604,(R Z5479 u107 107),Z1604,Z1604⟩,⟨Z2437,Z6136,Z2437,Z2437⟩,⟨Z3566,(R Z7027 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),(R Z4877 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z5591 u48 48),Z1790,Z1790⟩,⟨(R u116 Z2706 116),(R Z6348 u119 119),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3763,Z7223,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7333 u28 28),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R (R Z5069 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1844 u52 52),Z5627,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2777 62),Z6404,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4159 u20 20) u84 84),(R Z7737 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R (R Z5174 u20 20) u48 48) u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u57 Z2099 57),Z5778,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6676 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4562 u48 48),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1481,Z5302,Z1481,Z1481⟩,⟨(R (R Z2293 u76 76) u107 107),Z6008,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R Z4801 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5512 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6188,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7072 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R (R Z7448 u28 28) u104 104),(R u1 Z38 1)⟩,⟨Z1054,(R (R Z5105 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1894 u38 38),(R Z5665 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),Z6466,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4216,(R Z7763 u28 28),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5215 u48 48),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2154,(R Z5813 u107 107),Z2154,Z2154⟩,⟨(R u62 Z3181 62),Z6739,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z519,(R Z4620 u107 107),Z519,Z519⟩,⟨Z1557,Z5433,Z1557,Z1557⟩,⟨Z2334,Z6056,Z2334,Z2334⟩,⟨Z3451,Z6919,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4829 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z5546,Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),Z6240,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3665,Z7103,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z7526 u28 28) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5128 u20 20) u84 84),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5687 u48 48),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2955 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4339,(R Z7843 u104 104),(R u7 Z335 7)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨Z2188,(R Z5843 u48 48),Z2188,Z2188⟩,⟨Z3256,(R Z6788 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z564,(R Z4659 u48 48),Z564,Z564⟩,⟨Z1589,(R Z5464 u107 107),Z1589,Z1589⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6104,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3517,Z6946,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R Z4862 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1756 102),(R Z5566 u48 48),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 Z2647 116),(R Z6310 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3718,(R Z7163 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4042 u76 76),Z7574,(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5156 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5757 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6616,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4407,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5273,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2251,Z5960,Z2251,Z2251⟩,⟨Z3337,(R (R Z6843 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5483,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z6148,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,(R Z7043 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4885 u48 48) u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1815 u107 107),Z5597,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2722,(R Z6364 u28 28),Z2722,Z2722⟩,⟨Z3780,(R (R Z7252 u28 28) u104 104),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z7274,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4900 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨Z2735,Z6372,Z2735,Z2735⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4135 u20 20) u84 84),(R (R Z7592 u28 28) u104 104),(R Z190 u84 84)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5764,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3032 57),(R Z6634 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4435 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R Z5283 u107 107),Z1459,Z1459⟩,⟨Z2262,Z5974,Z2262,Z2262⟩,⟨Z3353,(R Z6851 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u88 Z1637 88),(R Z5493 u48 48),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2484,Z6155,Z2484,Z2484⟩,⟨Z3591,Z7054,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R Z7401 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z5090 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1853,(R Z5633 u48 48),Z1853,Z1853⟩,⟨Z2838,Z6420,Z2838,Z2838⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4172 u20 20) u84 84),(R Z7745 u28 28),(R u102 Z292 102)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5181 u20 20) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2117 121),(R Z5790 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),Z6713,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4575,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1495,Z5418,Z1495,Z1495⟩,⟨Z2308,(R Z6026 u119 119),Z2308,Z2308⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R Z4807 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5520,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6202,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,(R Z7085 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7470,(R u1 Z43 1)⟩,⟨Z1067,(R (R Z5111 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u102 Z1900 102),(R (R Z5673 u48 48) u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2944 57),(R Z6476 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4225 u48 48),Z7779,(R u71 Z324 71)⟩,⟨Z1358,Z5221,Z1358,Z1358⟩,⟨(R Z2162 u58 58),(R Z5822 u48 48),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3199 126),Z6744,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4632,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1566,Z5438,Z1566,Z1566⟩,⟨Z2346,Z6072,Z2346,Z2346⟩,⟨Z3469,Z6926,Z3469,Z3469⟩⟩,⟨⟨(R Z783 u48 48),(R Z4839 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u102 Z1739 102),(R (R Z5552 u48 48) u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 Z2602 116),Z6260,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,(R (R Z7132 u28 28) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3996 u76 76),Z7542,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R (R Z5133 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5694,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R (R Z6566 u28 28) u119 119),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4364,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,Z5250,Z1386,Z1386⟩,⟨Z2207,(R Z5852 u48 48),Z2207,Z2207⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z605 14),Z4691,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1595,Z5471,Z1595,Z1595⟩,⟨(R Z2423 u48 48),Z6116,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3525,Z6953,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4868 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z5576,Z1767,Z1767⟩,⟨(R u116 Z2694 116),Z6323,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3735,Z7189,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,Z7298,(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R (R Z5061 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,(R Z5617 u107 107),Z1827,Z1827⟩,⟨Z2744,(R Z6382 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4142 u20 20) u84 84),Z7602,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5166 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z5769 u48 48),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4486 u48 48),Z436,Z436⟩,⟨(R Z1471 u30 30),Z5290,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2280,Z5984,Z2280,Z2280⟩,⟨Z3372,Z6859,Z3372,Z3372⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z4775 u76 76) u107 107),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1644,Z5498,Z1644,Z1644⟩,⟨(R Z2503 u128 128),(R Z6168 u119 119),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3596,Z7059,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7413 u28 28),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5095 u20 20) u48 48) u84 84),Z1023,Z1023⟩,⟨(R u116 Z1860 116),Z5639,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2843,Z6440,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4183 u20 20) u84 84),(R Z7750 u28 28),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R (R Z5188 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u107 107),(R (R Z5797 u48 48) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6727,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z499,(R Z4590 u107 107),Z499,Z499⟩,⟨Z1499,Z5423,Z1499,Z1499⟩,⟨Z2318,Z6036,Z2318,Z2318⟩,⟨Z3433,Z6894,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z736 71),(R Z4813 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5526,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6212,Z2556,Z2556⟩,⟨Z3645,(R Z7090 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7491 u28 28),(R u65 Z63 65)⟩,⟨Z1074,(R (R Z5117 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1911,(R Z5678 u107 107),Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6534 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z4245,(R Z7798 u104 104),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),Z5231,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2173,Z5828,Z2173,Z2173⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6754 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z550,Z4646,Z550,Z550⟩,⟨Z1579,Z5446,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6082 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3495,Z6932,Z3495,Z3495⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4843 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1746,(R Z5558 u107 107),Z1746,Z1746⟩,⟨Z2630,(R Z6276 u104 104),Z2630,Z2630⟩,⟨Z3707,Z7145,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u76 76),Z7553,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 Z1114 88),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u7 Z1986 7),Z5703,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6580,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4383,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨Z2213,Z5868,Z2213,Z2213⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z615,(R (R (R Z4753 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨Z1601,(R Z5475 u107 107),Z1601,Z1601⟩,⟨Z2430,(R Z6130 u28 28),Z2430,Z2430⟩,⟨Z3531,(R (R Z6996 u28 28) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4874 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5586,Z1787,Z1787⟩,⟨(R u116 Z2700 116),(R Z6332 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3754,Z7211,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R Z7310 u28 28),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5066 u20 20) u48 48) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,(R Z5624 u107 107),Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u119 119),Z6392,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7667,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5171 u20 20) u84 84),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u57 Z2093 57),Z5774,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4555 u107 107),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1476,(R Z5296 u48 48),Z1476,Z1476⟩,⟨(R (R Z2290 u76 76) u107 107),Z5996,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3382,(R Z6874 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z4779 u76 76),Z705,Z705⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6180,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3612,Z7064,Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7444 u28 28),Z35⟩,⟨Z1047,(R (R Z5100 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1885,Z5649,Z1885,Z1885⟩,⟨(R Z2850 u56 56),(R Z6456 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4196,(R (R Z7759 u28 28) u104 104),(R u7 Z314 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5210,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2147,(R Z5803 u107 107),Z2147,Z2147⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6734,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z515,(R Z4599 u107 107),Z515,Z515⟩,⟨(R (R Z1547 u78 78) u90 90),Z5427,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2325,Z6044,Z2325,Z2325⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R Z4820 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5542 u107 107),Z1712,Z1712⟩,⟨Z2579,(R Z6230 u119 119),Z2579,Z2579⟩,⟨Z3656,(R Z7097 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,Z7508,(R u65 Z67 65)⟩,⟨Z1083,(R (R Z5121 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u102 Z1957 102),Z5682,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2952 121),(R Z6544 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4331,(R Z7824 u104 104),(R u71 Z332 71)⟩,⟨Z1373,Z5237,Z1373,Z1373⟩,⟨Z2185,(R Z5839 u48 48),Z2185,Z2185⟩,⟨(R Z3232 u64 64),Z6780,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z557,(R Z4651 u48 48),Z557,Z557⟩,⟨Z1583,Z5450,Z1583,Z1583⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6100 u119 119),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3503,Z6939,Z3503,Z3503⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4859 u76 76) u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1752,Z5562,Z1752,Z1752⟩,⟨(R Z2637 u52 52),Z6296,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,Z7154,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4023 u48 48) u76 76),(R Z7563 u119 119),Z159⟩,⟨Z1129,(R (R Z5152 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R (R Z5754 u48 48) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6600 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,(R Z5270 u48 48),Z1427,Z1427⟩,⟨Z2245,Z5956,Z2245,Z2245⟩,⟨Z3327,(R Z6840 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z644,(R (R (R Z4758 u20 20) u76 76) u84 84),Z644,Z644⟩,⟨Z1605,(R Z5480 u107 107),Z1605,Z1605⟩,⟨Z2441,Z6138,Z2441,Z2441⟩,⟨Z3568,Z7037,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z856 65),(R Z4879 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6352,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3775,Z7232,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7337,(R u65 Z22 65)⟩,⟨Z943,(R (R Z5071 u20 20) u84 84),Z943,Z943⟩,⟨Z1846,Z5628,Z1846,Z1846⟩,⟨(R u62 Z2781 62),(R Z6410 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z247,(R (R (R Z4162 u20 20) u48 48) u84 84),(R Z7741 u28 28),Z247⟩,⟨Z1235,(R (R (R Z5176 u20 20) u48 48) u84 84),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z5784,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6680 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4564 u48 48),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1484,Z5305,Z1484,Z1484⟩,⟨(R Z2294 u76 76),(R Z6010 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R Z4803 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5513,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6194 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7073,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7449 u28 28),(R u1 Z39 1)⟩,⟨Z1056,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1056,Z1056⟩,⟨(R Z1895 u38 38),Z5668,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2940 57),Z6468,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4219 u107 107),(R (R Z7765 u28 28) u119 119),(R u71 Z319 71)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R Z2157 u58 58),(R Z5816 u107 107),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 Z3182 62),Z6740,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z531,(R Z4623 u48 48),Z531,Z531⟩,⟨Z1558,(R Z5434 u107 107),Z1558,Z1558⟩,⟨Z2336,(R Z6062 u28 28),Z2336,Z2336⟩,⟨Z3452,Z6920,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4831 u48 48) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,Z5547,Z1732,Z1732⟩,⟨(R Z2585 u58 58),Z6244,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3668,Z7112,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7527 u28 28),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5688 u48 48),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2956 121),(R Z6554 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4340,(R (R Z7845 u104 104) u119 119),(R u7 Z336 7)⟩,⟨Z1377,Z5243,Z1377,Z1377⟩,⟨Z2194,(R Z5845 u48 48),Z2194,Z2194⟩,⟨(R (R Z3258 u119 119) u128 128),Z6789,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4660 u48 48),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1590,Z5465,Z1590,Z1590⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3519,Z6947,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z819 1),(R Z4863 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1757 102),(R Z5567 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2648 116),(R Z6312 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3725,(R Z7164 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4047 u76 76),(R Z7588 u28 28),(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z5759 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6620,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5275,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2252,Z5964,Z2252,Z2252⟩,⟨Z3339,(R Z6844 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5487,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R Z6150 u104 104),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3574,Z7044,Z3574,Z3574⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4887 u48 48) u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1816 u107 107),(R Z5608 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2723,Z6366,Z2723,Z2723⟩,⟨Z3782,(R Z7253 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z7293,(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5058 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,Z5613,Z1822,Z1822⟩,⟨Z2738,Z6374,Z2738,Z2738⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4136 u20 20) u84 84),(R Z7593 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5766,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3033 57),(R Z6636 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4443 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5284 u107 107),Z1461,Z1461⟩,⟨(R Z2264 u48 48),Z5976,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3355,Z6852,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z663 14),(R Z4769 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1638,Z5494,Z1638,Z1638⟩,⟨Z2487,Z6156,Z2487,Z2487⟩,⟨Z3593,Z7055,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7404,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5092 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1854 116),(R Z5634 u48 48),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2839,Z6424,Z2839,Z2839⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4175 u20 20) u84 84),(R (R Z7747 u28 28) u119 119),(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),(R (R Z5182 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5792 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z6715,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4582,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1496,Z5419,Z1496,Z1496⟩,⟨Z2310,(R Z6028 u119 119),Z2310,Z2310⟩,⟨Z3427,(R Z6891 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R Z4809 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5523 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6204,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7086,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7479 u104 104),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z5113 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u102 Z1902 102),(R Z5674 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),Z6484,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4227 u48 48),(R Z7787 u104 104),(R u71 Z325 71)⟩,⟨Z1359,Z5223,Z1359,Z1359⟩,⟨Z2164,Z5823,Z2164,Z2164⟩,⟨(R u126 Z3205 126),Z6745,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4633,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1574,Z5439,Z1574,Z1574⟩,⟨Z2347,Z6074,Z2347,Z2347⟩,⟨Z3471,(R Z6927 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z794,(R (R Z4840 u76 76) u107 107),Z794,Z794⟩,⟨Z1740,(R Z5553 u107 107),Z1740,Z1740⟩,⟨(R Z2611 u118 118),Z6264,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3694,(R Z7133 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4003 u76 76),(R Z7547 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5134 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z6568 u28 28) u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4371,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R Z5251 u48 48),Z1387,Z1387⟩,⟨Z2209,Z5858,Z2209,Z2209⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z606 14),Z4707,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1597,Z5472,Z1597,Z1597⟩,⟨(R Z2425 u48 48),Z6118,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3527,(R Z6958 u119 119),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4869 u48 48) u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,Z5577,Z1768,Z1768⟩,⟨(R u116 Z2695 116),Z6324,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3737,(R Z7192 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,Z7300,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5063 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1829,(R (R Z5618 u48 48) u107 107),Z1829,Z1829⟩,⟨Z2745,(R Z6384 u104 104),Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4144 u20 20) u84 84),Z7608,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5167 u20 20) u84 84),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2083,(R Z5770 u48 48),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6650 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4499,Z440,Z440⟩,⟨(R Z1472 u30 30),(R Z5292 u48 48),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2282,(R Z5990 u28 28),Z2282,Z2282⟩,⟨Z3375,(R Z6864 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4776 u76 76),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u88 Z1646 88),Z5499,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6172,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3609,Z7061,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7418 u104 104),(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5096 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u116 Z1864 116),Z5643,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2847 u56 56),(R Z6446 u119 119),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4184 u20 20) u84 84),(R Z7751 u28 28),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R (R Z5189 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R (R Z5798 u48 48) u107 107),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6731,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z503,(R Z4592 u107 107),Z503,Z503⟩,⟨(R u126 Z1530 126),(R Z5424 u48 48),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2319,Z6038,Z2319,Z2319⟩,⟨Z3437,Z6895,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z739 71),(R Z4816 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5527,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6214 u104 104),Z2560,Z2560⟩,⟨Z3647,Z7091,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7498,(R u65 Z64 65)⟩,⟨Z1075,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1075,Z1075⟩,⟨Z1914,(R Z5679 u107 107),Z1914,Z1914⟩,⟨(R u121 Z2949 121),(R Z6536 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4248,Z7799,(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),Z5233,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2175,Z5831,Z2175,Z2175⟩,⟨Z3211,Z6760,Z3211,Z3211⟩⟩,⟨⟨Z551,Z4647,Z551,Z551⟩,⟨Z1580,(R Z5447 u48 48),Z1580,Z1580⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6084 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3498,Z6934,Z3498,Z3498⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4845 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u102 Z1749 102),(R Z5559 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2632,Z6284,Z2632,Z2632⟩,⟨Z3708,Z7148,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4014 u76 76) u107 107),(R Z7557 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1116 88),(R (R Z5149 u20 20) u84 84),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u7 Z1987 7),Z5704,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6584 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4384,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1391,Z5257,Z1391,Z1391⟩,⟨Z2215,Z5871,Z2215,Z2215⟩,⟨Z3323,Z6814,Z3323,Z3323⟩⟩,⟨⟨Z625,(R (R (R Z4754 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨Z1602,(R Z5476 u107 107),Z1602,Z1602⟩,⟨Z2431,(R Z6132 u28 28),Z2431,Z2431⟩,⟨Z3563,(R Z6997 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4875 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5589 u107 107),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6334,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3756,Z7212,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,Z7314,(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R Z5067 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1839 u52 52),(R Z5625 u48 48),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6398 u119 119),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7669,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u57 Z2095 57),Z5775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6672 u119 119),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z453 14),(R Z4556 u107 107),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1478,(R Z5297 u48 48),Z1478,Z1478⟩,⟨(R (R Z2291 u76 76) u107 107),Z6002,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3384,(R Z6875 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R Z4782 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5509,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6182,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7068,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5101 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1888,Z5652,Z1888,Z1888⟩,⟨Z2851,Z6460,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z316 7),Z4214,(R (R Z7760 u28 28) u104 104),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5212,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2149,(R Z5810 u107 107),Z2149,Z2149⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6735,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z517,(R Z4614 u107 107),Z517,Z517⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨Z2330,Z6048,Z2330,Z2330⟩,⟨Z3445,(R Z6900 u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),(R Z4825 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1715,Z5543,Z1715,Z1715⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6232 u119 119),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3661,Z7100,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3939 u107 107),(R Z7522 u28 28),(R u65 Z68 65)⟩,⟨Z1086,(R (R Z5123 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u102 Z1959 102),Z5683,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2953 121),(R Z6548 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4332,Z7827,(R u71 Z333 71)⟩,⟨Z1374,Z5239,Z1374,Z1374⟩,⟨Z2186,(R Z5841 u48 48),Z2186,Z2186⟩,⟨(R Z3233 u64 64),(R Z6783 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z559,(R Z4652 u48 48),Z559,Z559⟩,⟨Z1586,Z5452,Z1586,Z1586⟩,⟨(R u126 Z2386 126),Z6102,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,(R Z6941 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z811,(R Z4860 u76 76),Z811,Z811⟩,⟨Z1753,Z5564,Z1753,Z1753⟩,⟨(R u116 Z2642 116),Z6300,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3715,Z7155,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4024 u48 48) u76 76),(R Z7565 u119 119),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5153 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5755 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6602,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4399,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5271,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2246,Z5958,Z2246,Z2246⟩,⟨Z3328,(R Z6841 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1606,(R Z5481 u48 48),Z1606,Z1606⟩,⟨Z2443,Z6140,Z2443,Z2443⟩,⟨Z3569,Z7038,Z3569,Z3569⟩⟩,⟨⟨Z864,(R (R Z4883 u48 48) u76 76),Z864,Z864⟩,⟨(R Z1813 u107 107),Z5594,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6356,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3776,(R Z7249 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R Z7354 u28 28),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5072 u20 20) u84 84),Z958,Z958⟩,⟨(R u116 Z1847 116),Z5630,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2790 62),(R Z6411 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4163 u20 20) u48 48) u84 84),(R Z7742 u28 28),(R Z270 u38 38)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5177 u20 20) u48 48) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2102 57),Z5785,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6688 u104 104) u119 119),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4566,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1485,Z5308,Z1485,Z1485⟩,⟨Z2295,(R Z6012 u104 104),Z2295,Z2295⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4804 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R Z5514 u48 48),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),(R Z6195 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,Z7075,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7450 u28 28),(R u1 Z40 1)⟩,⟨Z1058,(R (R Z5107 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1897,Z5670,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z6471,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4220 u107 107),(R (R Z7767 u28 28) u119 119),(R u71 Z320 71)⟩,⟨Z1352,Z5217,Z1352,Z1352⟩,⟨(R Z2159 u58 58),(R Z5817 u48 48),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 Z3191 62),Z6741,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4624 u48 48),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1559,Z5435,Z1559,Z1559⟩,⟨Z2342,(R Z6064 u28 28),Z2342,Z2342⟩,⟨Z3454,(R Z6922 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z754,(R Z4832 u76 76),Z754,Z754⟩,⟨(R Z1734 u38 38),Z5549,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6248,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3670,(R Z7128 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,(R Z3983 u76 76),(R (R Z7530 u28 28) u119 119),Z87⟩,⟨(R u88 Z1103 88),(R (R Z5130 u20 20) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5689 u48 48),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z6558 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4343 u48 48),(R Z7850 u119 119),(R u7 Z338 7)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨Z2196,(R Z5846 u48 48),Z2196,Z2196⟩,⟨(R (R Z3259 u119 119) u128 128),Z6790,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4671 u48 48),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1591,(R Z5466 u48 48),Z1591,Z1591⟩,⟨Z2413,Z6110,Z2413,Z2413⟩,⟨Z3521,(R Z6949 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z4864 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5571 u48 48),Z1758,Z1758⟩,⟨(R u116 Z2649 116),Z6316,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3727,(R (R Z7166 u104 104) u119 119),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4123 u20 20) u84 84),(R Z7589 u28 28),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z5760 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6626 u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4419,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5276,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2256,Z5968,Z2256,Z2256⟩,⟨Z3341,(R Z6845 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z651,(R (R (R Z4763 u20 20) u76 76) u84 84),Z651,Z651⟩,⟨Z1633,(R Z5488 u48 48),Z1633,Z1633⟩,⟨Z2451,(R Z6151 u104 104),Z2451,Z2451⟩,⟨Z3575,Z7046,Z3575,Z3575⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4888 u48 48) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1817 u107 107),Z5609,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2729,Z6367,Z2729,Z2729⟩,⟨Z3783,(R Z7254 u28 28),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39894 ok39894)
