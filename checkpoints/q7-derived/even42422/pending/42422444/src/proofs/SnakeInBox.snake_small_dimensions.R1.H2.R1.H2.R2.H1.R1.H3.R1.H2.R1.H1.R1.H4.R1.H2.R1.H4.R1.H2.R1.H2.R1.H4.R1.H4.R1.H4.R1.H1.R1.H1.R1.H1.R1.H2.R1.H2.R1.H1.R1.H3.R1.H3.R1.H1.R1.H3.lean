import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 136347495727144) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 1103500665089097736) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449747505) (lf 7969732107153134878732) (lf 7449747505) (lf 7449747505))) (node (node (lf 352267) (lf 9328951348) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 12885426228) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 1130517866014703642) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 792724797103849494) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 1138788) (lf 1543675923) (lf 1543675923)) (node (lf 1126003273486450842) (lf 8043681238323460374586) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224362949183415074970) (lf 1130534360165761072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 7674737337554715590692) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 1008892085149630492) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758963845) (lf 1117004865827799116) (lf 13758963845) (lf 13758963845)) (node (lf 131407277777095) (lf 1044919785072312328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408201) (lf 936859785516154954) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335429) (lf 918820095219302428) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 9150422824656682041388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832738445) (lf 1130500272888872972) (lf 14832738445) (lf 14832738445)) (node (lf 679987) (lf 7453376395475658784780) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 100064618643510) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 1053965465221333044) (lf 3959873587) (lf 3959873587)) (node (lf 16577716423) (lf 1130517866685792292) (lf 16577716423) (lf 16577716423)) (node (lf 2007229) (lf 972888576092618774) (lf 2007229) (lf 2007229))) (node (node (lf 14295474325) (lf 1008892084880736284) (lf 14295474325) (lf 14295474325)) (node (lf 11732412989545260630046) (lf 9150566947541339553850) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321435) (lf 1130522266477199422) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 94564711235624) (lf 12819095707) (lf 12819095707)) (node (lf 13893181639) (lf 1053962166686482522) (lf 13893181639) (lf 13893181639)) (node (lf 136355080093896) (lf 7305703361494888349704) (lf 136355080093896) (lf 136355080093896)) (node (lf 3227993) (lf 8191327257303536304202) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1409392645) (lf 116557292929064) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 119858310889516) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1130500273425743892) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7674593213570546450452) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (node (lf 65425170161687) (lf 102266795671606) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885013) (lf 1130517866820010022) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 936849887898239002) (lf 3449251) (lf 3449251))) (node (node (lf 14564139145) (lf 10469408796) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028272) (lf 8634058116775067467840) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 134705745313866) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 127555160375338) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 100062269456424) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 15704342628) (lf 119311039013063) (lf 119311039013063)) (node (lf 1126030764565946570) (lf 8781587002582412951560) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3514795))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1053942375476805684) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 138001460477974) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 7969930269934786052116) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 1116992771199893558) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 16443572266) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 972867685371428900) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 864776897073512476) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933595545776) (lf 119860189937736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 630578717441228808) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 7674737344151785357360) (lf 3277119) (lf 3277119))) (node (node (lf 88253503491431971867082756) (lf 12885426216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979607107) (lf 1130488177992351752) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301)) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 16643981352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 138004279656456) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385143260282928) (lf 7969741114352389636108) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1663115) (lf 425991) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 13422362676) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287650886656082) (lf 1130534358689366042) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 1007725) (lf 15569600534) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 15704342539) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 918836585276473402) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 134703463465030) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 1044949473765752868) (lf 3375389) (lf 3375389))) (node (node (lf 14832345229) (lf 1053928081826021404) (lf 14832345229) (lf 14832345229)) (node (lf 954875284611940484) (lf 136353133035596) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407143526567) (lf 7305649318299359805448) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 1071971072872398928) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 1053928084040663068) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1130514566540247052) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 7969903243938975268876) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 1116992772475125814) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 136347495727156) (lf 12550824099) (lf 12550824099)) (node (lf 135254427451590) (lf 1130534359360454692) (lf 135254427451590) (lf 135254427451590)) (node (lf 9445858999802391134396) (lf 738675004102967322) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1252017190627065862) (lf 1116978477548240924) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115691372719) (lf 1053944574500438074) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 1130534361105285182) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 1071957877524906022) (lf 3522857) (lf 3522857))) (node (node (lf 12953313437) (lf 11543085096) (lf 12953313437) (lf 12953313437)) (node (lf 15503843527) (lf 9150621008329054142554) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 909828288926007304) (lf 1925227) (lf 1925227)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 128652189450280) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1035922479141126188) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 936830094205911060) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 7674638249566820237332) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 1008911878707740736) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 8043735279319965663286) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 138004279902246) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 7969849208440028119066) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 8264961085922410414108) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 8634085138372831739968) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305049) (lf 1130525566220091472) (lf 15101305049) (lf 15101305049)) (node (lf 3424565) (lf 972891874627551274) (lf 3424565) (lf 3424565))) (node (node (lf 6644129827) (lf 954865381221548072) (lf 6644129827) (lf 6644129827)) (node (lf 14564335817) (lf 136355146301546) (lf 14564335817) (lf 14564335817)) (node (lf 893035) (lf 666609712141336588) (lf 893035) (lf 893035)) (lf 3424613))) (node (node (node (lf 1630343) (lf 1053936880133685292) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 981886979388424244) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 138003205521430) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583256) (lf 1044953870738587668) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436219409) (lf 14228217940) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 136351656640566) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002650) (lf 138001058758704) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 900805694092541980) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 126457259802696) (lf 1630403) (lf 1630403)) (node (lf 1053968771877191842) (lf 6124985639985762959368) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3408193) (lf 1044949474571059248) (lf 3408193) (lf 3408193))) (node (node (lf 94569074278532) (lf 981901273039798312) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 1130494775062216712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927759) (lf 972854491231731724) (lf 7449927759) (lf 7449927759)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 1116987273641361452) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455284244492) (lf 1103463281961631756) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 974947) (lf 127552744407052) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 837769590141796359) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 1008922871206674484) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916693) (lf 1103478676735262756) (lf 14295916693) (lf 14295916693)) (node (lf 2056413) (lf 108863999754262) (lf 2056413) (lf 2056413))) (node (node (lf 945853788618653843) (lf 16644137080) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 864795044787617948) (lf 8043735281518988918842) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101304989) (lf 134704671424600) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 972868784883056678) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 128653330300956) (lf 4228112411) (lf 4228112411)) (node (lf 116561924391044) (lf 123159530176596) (lf 116561924391044) (lf 116561924391044)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 7969930293024530235454) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 94560953106443) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 8633995055385167888428) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7674539170375017906196) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 864793392365174842) (lf 647185) (lf 647185)) (node (lf 1387172460461703188) (lf 15704342580) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332425) (lf 134702523793446) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303889002688) (lf 828753601236353050) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220745) (lf 819740897712701468) (lf 1220745) (lf 1220745)) (node (lf 864796144299327662) (lf 126456320278586) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018385) (lf 1130525565549002822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 7969903258232626429990) (lf 3260715) (lf 3260715))) (node (node (lf 1581213) (lf 119852807651368) (lf 1581213) (lf 1581213)) (node (lf 44535120453641) (lf 1053965465221365856) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1071957875511640072) (lf 61030076604459) (lf 61030076604459)) (lf 3162463))) (node (node (node (lf 11074117765) (lf 327691) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025420) (lf 8634112148975479734316) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8781650092566125297862) (lf 134705744871444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007253) (lf 936849887495585812) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 981884781036519478) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 138000520839210) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 1044953871141240858) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 7084387479601361141788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559295) (lf 9150620994035402981440) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 1130534362313244752) (lf 17248821457) (lf 17248821457)) (node (lf 3359031) (lf 891813893100847152) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 1053944574500093992) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 138002266234954) (lf 14564270217) (lf 14564270217)) (node (lf 893029) (lf 666609713483513868) (lf 893029) (lf 893029)) (lf 3359079))) (node (node (node (lf 9740205138888510980100) (lf 102263909990452) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 900825483422728244) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 1130493676758532122) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 855768595756695574) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940557) (lf 14630871130) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 8043645209526441345082) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733439179) (lf 1103492971191943216) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326229) (lf 8191147092427720228900) (lf 3326229) (lf 3326229))) (node (node (lf 1279038238836817932) (lf 112160655638556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 8634031101774372962380) (lf 13624729795) (lf 13624729795)) (node (lf 1603345246266892324) (lf 7969660047360073564168) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3522881) (lf 891817192172601406) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 1008926169741606952) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 138001058430984) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 828747003226963980) (lf 131407411994799) (lf 131407411994799)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770966990876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 100067101294636) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13758980237) (lf 1130488178260787212) (lf 13758980237) (lf 13758980237)) (node (lf 1007699) (lf 855785093665898508) (lf 1007699) (lf 1007699))) (node (node (lf 95118293082253) (lf 918834388870463542) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 1008926169741606964) (lf 1466419) (lf 1466419)) (node (lf 14564352199) (lf 138001058660388) (lf 14564352199) (lf 14564352199)) (node (lf 2105565) (lf 999903577189629974) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 864776894657396764) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244511) (lf 8265123232001670463546) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 138004682702958) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 1044931881713664038) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 837764092583575592) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 128657088397396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076843046387410583718) (lf 101164196904968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 7969930297422576746566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 102263909990440) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 954857685714108460) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 1130488178797658132) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 6493992585651732906004) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 981886982408585274) (lf 647199) (lf 647199)) (node (lf 34638307680295) (lf 8264979114614571089974) (lf 34638307680295) (lf 34638307680295)) (node (lf 1549291054346960968) (lf 1130512369261789222) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3252619) (lf 936833390257455130) (lf 3252619) (lf 3252619))) (node (node (lf 14564139157) (lf 1008892084880834588) (lf 14564139157) (lf 14564139157)) (node (lf 860289795624386718) (lf 954868680830386240) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 193520556769360) (lf 1103496271471706186) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506477) (lf 1071984265803972646) (lf 3506477) (lf 3506477))) (node (node (lf 1843345) (lf 426024) (lf 1843345) (lf 1843345)) (node (lf 14027399367) (lf 136354475212896) (lf 14027399367) (lf 14027399367)) (node (lf 131407546245323) (lf 1044943974328483848) (lf 131407546245323) (lf 131407546245323)) (lf 3342687))) (node (node (node (lf 1351813) (lf 837764098019508268) (lf 1351813) (lf 1351813)) (node (lf 3288719403) (lf 900819985864507444) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 137999849668630) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 7674737328758622568468) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 13690830859) (lf 1695919) (lf 1695919)) (node (lf 1107989974287311026) (lf 1008906378800791606) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101272265) (lf 138002265882666) (lf 15101272265) (lf 15101272265)) (node (lf 3260685) (lf 1044926384021225508) (lf 3260685) (lf 3260685))) (node (node (lf 120407194837147) (lf 9150422815860589019164) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526449) (lf 9150503904843137646664) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 134706148212846) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 127555698294832) (lf 3440955) (lf 3440955))) (node (node (lf 29140078370853) (lf 981890277923356712) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769480) (lf 1130484879457419272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693613) (lf 7305577262904345001996) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 900799099506311300) (lf 119856096297012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176731410598) (lf 1008911876090232884) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916739) (lf 138001058578458) (lf 14295916739) (lf 14295916739)) (node (lf 9187586568371679461560) (lf 792723697592205334) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1450129) (lf 136348770959460) (lf 1450129) (lf 1450129)) (node (lf 105015911276699) (lf 8633941019886220738618) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 1130525564072607792) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 936849888569327652) (lf 3277079) (lf 3277079))) (node (node (lf 156132597465100) (lf 981870487385358364) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235375299) (lf 8634085144969901506636) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 693629112224530440) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 1071961177267748926) (lf 3227975) (lf 3227975))) (node (node (lf 88859811120682653817520134) (lf 14630469672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768067) (lf 1103492968507588616) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344681134) (lf 1044919785340747788) (lf 131407344681134) (lf 131407344681134)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 819240) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 1130522262853320712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315529777) (lf 1044925282898968588) (lf 7315529777) (lf 7315529777))) (node (node (lf 614411) (lf 126452897726516) (lf 614411) (lf 614411)) (node (lf 4362477609) (lf 918844280247222324) (lf 4362477609) (lf 4362477609)) (node (lf 14698569923) (lf 1130522264061280282) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 101166210138134) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 900822186766958650) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956382669815962) (lf 134702926594110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 7969885242734605287460) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295834757) (lf 13691027532) (lf 14295834757) (lf 14295834757)) (node (lf 131407277777063) (lf 738665108498317320) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 972888582535184458) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597573) (lf 954848891969896476) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 102266124582956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480269) (lf 138001058463756) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 7674737324360576057356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552966797) (lf 100064887078966) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 15033172020) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568621060294) (lf 134705745002532) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1941725) (lf 972891874627551254) (lf 1941725) (lf 1941725))) (node (node (lf 14295408773) (lf 85768618180636) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405495) (lf 119859250413626) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 1130525565012131902) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 972878685722574886) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 1035922479140667432) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 1117012562409193562) (lf 127007486189767) (lf 127007486189767)) (node (lf 16644907238) (lf 1044931879700398088) (lf 16644907238) (lf 16644907238)) (node (lf 3277145) (lf 8781623067663315697738) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 123154362794024) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 8634085127377715462188) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 138001058529300) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 936830091722571796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 12482723851) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 105565330604086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777877) (lf 1130522264866586662) (lf 1777877) (lf 1777877)) (node (lf 3482023) (lf 972878684917268506) (lf 3482023) (lf 3482023))) (node (node (lf 118759605043336) (lf 7379517370382741323804) (lf 118759605043336) (lf 118759605043336)) (node (lf 21475369008) (lf 9150566950839874437184) (lf 21475369008) (lf 21475369008)) (node (lf 141302345490641) (lf 138004280197194) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 114361557975082) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 12214255656) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 16643981412) (lf 128107132035271) (lf 128107132035271)) (node (lf 1126029664987136202) (lf 8191327221019652587528) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3539297))) (node (node (node (lf 581639) (lf 1008900883859898412) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 12214255668) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 138001997414422) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 1044949472692011028) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 12214632502) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 16846225450) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 127554355019812) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 9150449837458353291292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 7969885249331675054128) (lf 3309887) (lf 3309887))) (node (node (lf 88255274378863047984037892) (lf 13422362664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 1103472077786349576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1044916486805815308) (lf 1957999) (lf 1957999)) (lf 3375473)))) (node (node (node (node (lf 286727) (lf 3441021) (lf 286727) (lf 286727)) (node (lf 1035927981531652230) (lf 819749693805723692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495254455284244554) (lf 1103512759717183496) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 202317522141232) (lf 101164465340428) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1155085) (lf 1105972) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 112156897542196) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486623764) (lf 1103473179177041956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915397509228) (lf 101166881308694) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14161191059) (lf 15704612970) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 8633995063081749282874) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 138001998348358) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 8191327236412815376420) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 1116978477548732444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112163609395332) (lf 981901273710936148) (lf 112163609395332) (lf 112163609395332)) (node (lf 127008828350631) (lf 1044925282630533128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 999917876880851032) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1103496267310956556) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8191327223218675843084) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 12214919222) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 819252) (lf 12550824083) (lf 12550824083)) (node (lf 135254830153926) (lf 137999849701414) (lf 135254830153926) (lf 135254830153926)) (node (lf 17249018081) (lf 6493992588950267789338) (lf 17249018081) (lf 17249018081))) (node (node (lf 1252030384766599174) (lf 10469310492) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015911309487) (lf 1116994970223149114) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070879) (lf 1130514570432561222) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 7969849215037097885734) (lf 3162411) (lf 3162411))) (node (node (lf 1581215) (lf 100059182432296) (lf 1581215) (lf 1581215)) (node (lf 8486430125394151096454) (lf 126458467762266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084331) (lf 936849886690279432) (lf 61030211084331) (lf 61030211084331)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 136348502523944) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580074636) (lf 1053936877919043628) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 936830094608564244) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 7969786154746709934100) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 12886007872) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 954863183272247350) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777865) (lf 1103512761730449446) (lf 1777865) (lf 1777865)) (node (lf 3227913) (lf 8191210137324945391642) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 819740900799725596) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575609) (lf 1053947873035321408) (lf 12953575609) (lf 12953575609)) (node (lf 15101305041) (lf 134705745363024) (lf 15101305041) (lf 15101305041)) (node (lf 3473717) (lf 999917870841004074) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 981886979388424232) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 137999045009434) (lf 15638077641) (lf 15638077641)) (node (lf 7315742821) (lf 5682263784414951669772) (lf 7315742821) (lf 7315742821)) (lf 3457381))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1008908577555300404) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 138003608223766) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 206716307161204) (lf 8781623037976501747732) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9731940489) (lf 1053962168901124186) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1130507971886301232) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 7453277329477995986980) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539877081226) (lf 9150485866255372320796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1663171) (lf 128656283091016) (lf 1663171) (lf 1663171)) (node (lf 1603345246266892386) (lf 828743704423596040) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3440961) (lf 8191327243009885143088) (lf 3440961) (lf 3440961))) (node (node (lf 11074289796) (lf 116554944118824) (lf 11074289796) (lf 11074289796)) (node (lf 113813212455107) (lf 137997836435464) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449927727) (lf 6051225687487578062860) (lf 7449927727) (lf 7449927727)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 11543150636) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432139) (lf 666609718919331852) (lf 14027432139) (lf 14027432139)) (node (lf 974931) (lf 7305703363693911605260) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 837769595577647158) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 116554944118836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368533) (lf 792723702625468452) (lf 14564368533) (lf 14564368533)) (node (lf 2056381) (lf 118759604551702) (lf 2056381) (lf 2056381))) (node (node (lf 1220629) (lf 85765396955164) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 954865382295502906) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 138003608961118) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1053958868151599188) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 7674593206973476683784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 8191327250706466537534) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 9060122664) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 9150503889449974857772) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 134705744805900) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7969687075554907602964) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 900822189384204346) (lf 253963) (lf 253963)) (node (lf 11363716796102272647188) (lf 16643981364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 138001058676774) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 7969741122048971030554) (lf 3187075) (lf 3187075))) (node (node (lf 1515669) (lf 837755296490618908) (lf 1515669) (lf 1515669)) (node (lf 864796144299327646) (lf 128655343566906) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457315920) (lf 134705745281094) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 7969930279830390702118) (lf 3309867) (lf 3309867))) (node (node (lf 1843357) (lf 123151745187880) (lf 1843357) (lf 1843357)) (node (lf 48933166964745) (lf 15033204832) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 7969849198544423469064) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3244383))) (node (node (node (lf 1155205) (lf 1138728) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 9150638997438796218412) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 138004279754772) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 972878684514615316) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 13422911560) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 8634058111277509328950) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 16845832234) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 747687700915863588) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 8043618171436002656284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557171377) (lf 126456722931776) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191888) (lf 134705745428568) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424567) (lf 909828291610361904) (lf 3424567) (lf 3424567))) (node (node (lf 15235080355) (lf 1116994970222805032) (lf 15235080355) (lf 15235080355)) (node (lf 15638012041) (lf 16443572347) (lf 15638012041) (lf 15638012041)) (node (lf 893005) (lf 6493920523659648335884) (lf 893005) (lf 893005)) (lf 3408231))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 918839882200645684) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 136904835801273) (lf 972862187813158934) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187977) (lf 1117015861950873696) (lf 1187977) (lf 1187977)) (node (lf 11585104749883086422042) (lf 8265006138411358617658) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 1130514568956166192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 1044931881579446308) (lf 3162391) (lf 3162391))) (node (node (lf 156132597514260) (lf 954848889621086236) (lf 156132597514260) (lf 156132597514260)) (node (lf 14161600707) (lf 116561923440716) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8191020976244990836744) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 119853479051304) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 1130507969201946632) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344877774) (lf 7453178237092054122508) (lf 131407344877774) (lf 131407344877774)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 774704907143184412) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 7527109346167288709164) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906513101) (lf 1130493675819008012) (lf 15906513101) (lf 15906513101)) (node (lf 1007667) (lf 891813890684928012) (lf 1007667) (lf 1007667))) (node (node (lf 112711552868493) (lf 954863185621057590) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 119853479051316) (lf 3691421747) (lf 3691421747)) (node (lf 14967054535) (lf 1130507971080994852) (lf 14967054535) (lf 14967054535)) (node (lf 2105533) (lf 127556100014102) (lf 2105533) (lf 2105533))) (node (node (lf 10182981046450943836164) (lf 900805692213231644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96111964126363120197550110) (lf 981886980059775034) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1130512370872401982) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 864785690750451752) (lf 1302683) (lf 1302683)) (node (lf 12027736546106405347334) (lf 136353669906516) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266164902) (lf 891787497708011528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 1044949476047454278) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 105557411561483) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 8634031084182186917932) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 1103473178103300116) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 7674584206371291693076) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 981886982677020730) (lf 647215) (lf 647215)) (node (lf 34638307680279) (lf 837769592960401462) (lf 34638307680279) (lf 34638307680279)) (node (lf 1549304248956297288) (lf 1103492970520854566) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3260675) (lf 972862187813290010) (lf 3260675) (lf 3260675))) (node (node (lf 1515657) (lf 85768618278940) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1130517869235929162) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 101166881308714) (lf 3522861) (lf 3522861))) (node (node (lf 1843393) (lf 837769590141796392) (lf 1843393) (lf 1843393)) (node (lf 14564270279) (lf 1053968763756265572) (lf 14564270279) (lf 14564270279)) (node (lf 130307900334283) (lf 7969903241739952013320) (lf 130307900334283) (lf 130307900334283)) (lf 3408225))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 981884780365135924) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 16844668950) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 7969885233938512265236) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 981901276059746388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107986675685277862) (lf 8634085132875273601078) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711950553) (lf 138002668585002) (lf 16711950553) (lf 16711950553)) (node (lf 3293453) (lf 855774093314965540) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197695665) (lf 112163608428616) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806339) (lf 138004683096174) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 1071957878195994672) (lf 3473723) (lf 3473723))) (node (node (lf 55528357437477) (lf 105559827677224) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 134699301388296) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 7453151215494289850380) (lf 7315497005) (lf 7315497005)) (lf 3441003))) (node (node (node (lf 1138699) (lf 123154631229492) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 105559827677236) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1130507970409906202) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 101166075904022) (lf 2056315) (lf 2056315))) (node (node (lf 1712273) (lf 819207) (lf 1712273) (lf 1712273)) (node (lf 1126004373065261234) (lf 9150449853951027707962) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675210) (lf 134705745100848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 972878685588357156) (lf 3293463) (lf 3293463))) (node (node (lf 10537361557) (lf 8486484144393913319452) (lf 10537361557) (lf 10537361557)) (node (lf 14295834819) (lf 9150593979034708475980) (lf 14295834819) (lf 14295834819)) (node (lf 13208400238163494748198) (lf 7305604282303086018568) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260743) (lf 936857586492899398) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952419553286) (lf 15033172008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478226456770) (lf 1130514566271811592) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131407076245678) (lf 828752500785184780) (lf 131407076245678) (lf 131407076245678)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 15435874344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1130525561388253192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317522370640) (lf 828753600296828940) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1155211) (lf 136348502523956) (lf 1155211) (lf 1155211)) (node (lf 3288670225) (lf 1008916274136809524) (lf 3288670225) (lf 3288670225)) (node (lf 14698569875) (lf 1130525562596212762) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 891803990382395414) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 109963645616186) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 104465953677374) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 7969903257133114802212) (lf 3277083) (lf 3277083))) (node (node (lf 10537312397) (lf 123155772080156) (lf 10537312397) (lf 10537312397)) (node (lf 14295867525) (lf 9150639015030982262860) (lf 14295867525) (lf 14295867525)) (node (lf 135805324288199) (lf 6493992579054663139336) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 972891881070067792) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204359) (lf 85771235917852) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 864785693166534700) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1130507969470382092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 7969885229540465754124) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 1035927978913873974) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 126450683117620) (lf 12282388643) (lf 12282388643)) (node (lf 122060287918278) (lf 127554355683364) (lf 122060287918278) (lf 122060287918278)) (node (lf 1941693) (lf 999917870841004054) (lf 1941693) (lf 1941693))) (node (node (lf 954848892909928580) (lf 1035913683047612444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405487) (lf 1008908577824047162) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 134705745215550) (lf 15101321423) (lf 15101321423)) (node (lf 3408169) (lf 999900283486847014) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 1053936877918584872) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 14630551642) (lf 15503794375) (lf 15503794375)) (node (lf 15638249672) (lf 855785093397463048) (lf 15638249672) (lf 15638249672)) (node (lf 3342681) (lf 1044953874765119568) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483200005) (lf 9328951336) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 9150593961442522431532) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1130507970007253012) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 972858889278406676) (lf 2007157) (lf 2007157))) (node (node (lf 1433745) (lf 12483387450) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 1130525563401519142) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 999900282681540634) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 119859653066816) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321425) (lf 1103512764146368586) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 15570763818) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 864793387331960872) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906183) (lf 128658296356966) (lf 128107668906183) (lf 128107668906183)) (node (lf 1126030764498763978) (lf 1044953869933281288) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3375461))) (node (node (node (lf 1122439) (lf 94567328940076) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 864793387331960884) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 138002265882646) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023607) (lf 8781587009179482718228) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 126456051843126) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 138004682096682) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 105563585773596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 123158724870216) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7305541231908302716936) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 7969903263730184568880) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 112156897542184) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1130493675550572552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 8781316788803793485836) (lf 7449960551) (lf 7449960551)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 864785690750517292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386380) (lf 1130534357481406472) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 202317387923504) (lf 909804095509184524) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 24740152582149) (lf 425995) (lf 24740152582149) (lf 24740152582149)) (node (lf 864788446912544912) (lf 1117004865827602484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685304852) (lf 1130494776941264932) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105595) (lf 972874282441244694) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 16644104312) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 9150503897146556252218) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 138002266783818) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 1071984265669754916) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 10469802012) (lf 1302559) (lf 1302559)) (node (lf 116561655906436) (lf 8486484175180238897236) (lf 116561655906436) (lf 116561655906436)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539277) (lf 7969885257028256448574) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335435) (lf 10469212171) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 6376005711) (lf 936825696562053132) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 8781623033578455236620) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 12214255627) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 837769598262853778) (lf 1117019159478976564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254830104774) (lf 1103478676869480486) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249018049) (lf 7969732114849716273178) (lf 17249018049) (lf 17249018049))) (node (node (lf 1252030385236402182) (lf 8633850931400998748188) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105015911309471) (lf 12483067962) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 1103496271203270726) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179))) (node (node (lf 1843359) (lf 102258474123304) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 128657491050586) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 972878683709308936) (lf 59930564976683) (lf 59930564976683)) (lf 3473755))) (node (node (node (lf 1122437) (lf 136348770959400) (lf 1122437) (lf 1122437)) (node (lf 1062952877965025444) (lf 1116987273641754668) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16040714439) (lf 1130517865612050452) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 1044931880505704468) (lf 958517) (lf 958517))) (node (node (lf 1695883) (lf 12885426187) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 116560447045686) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040025) (lf 1130534359494672422) (lf 2040025) (lf 2040025)) (node (lf 3260681) (lf 7969903251635556663322) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 9150404801462079504412) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575601) (lf 1116998268758032448) (lf 12953575601) (lf 12953575601)) (node (lf 15101272273) (lf 127557308473424) (lf 15101272273) (lf 15101272273)) (node (lf 3506485) (lf 127557845057578) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 1008908577555300392) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 134701181263908) (lf 14027399305) (lf 14027399305)) (node (lf 7315742797) (lf 6051198665889813790732) (lf 7315742797) (lf 7315742797)) (lf 3506533))) (node (node (node (lf 40134926016521) (lf 11543085067) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702695) (lf 102261292744756) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 16443572246) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583256) (lf 84665214124054) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187981) (lf 1117012563684425818) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 7527136375461634375738) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 1103490772168654896) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 7674638258362913259556) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 136352864600136) (lf 1728707) (lf 1728707)) (node (lf 13134604257418382426148) (lf 7305577260705321746440) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473729) (lf 1044953872617635888) (lf 3473729) (lf 3473729))) (node (node (lf 94569074278532) (lf 1053958868151468072) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 1103478674856214536) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 693631311247785996) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539313)))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 7084369473998944649260) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 1130484879725854732) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 7969786150348663422988) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 864791188308672523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 1117009263874179124) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832803989) (lf 1130500274499485732) (lf 14832803989) (lf 14832803989)) (node (lf 2105589) (lf 122058139484182) (lf 2105589) (lf 2105589))) (node (node (lf 29139004465171) (lf 819740897712603164) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 9150539925943575281722) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 16443572408) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 7305703377987562766374) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 94561490010152) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 14227898452) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266394278) (lf 1044926382142177288) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 1044953873557159998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 9328558120) (lf 1597603) (lf 1597603)) (node (lf 59926403915789) (lf 112161729380396) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 1130534357749841932) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 8781343814799604269076) (lf 2023603) (lf 2023603))) (node (node (lf 253959) (lf 918836587893719098) (lf 253959) (lf 253959)) (node (lf 1387172460461588500) (lf 7084387493895012302902) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426865737) (lf 1130507971215212582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 792718200034115610) (lf 3195139) (lf 3195139))) (node (node (lf 1777813) (lf 864776894657495068) (lf 1777813) (lf 1777813)) (node (lf 864796144299262110) (lf 136351925076026) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556818520) (lf 1103512763877933126) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440941) (lf 8191327237512327004198) (lf 3440941) (lf 3440941))) (node (node (lf 12953297041) (lf 6711312424) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852041) (lf 126458870415456) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 7674737322161552801800) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 94567328546860) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 128654404042796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1130534358286712852) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7674701299961603538964) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 981896878281670732) (lf 1433759) (lf 1433759)) (node (lf 855785096552530086) (lf 9150566945342316298294) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711885013) (lf 138001460477994) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 8264979100320919928860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559225) (lf 128655746220096) (lf 12953559225) (lf 12953559225)) (node (lf 1859683) (lf 1130534362850115672) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 936849889374634032) (lf 3359035) (lf 3359035))) (node (node (lf 1017911383462019235) (lf 12482723880) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 128107668971721) (lf 1130480481410842632) (lf 128107668971721) (lf 128107668971721)) (node (lf 892973) (lf 828743704692031500) (lf 892973) (lf 892973)) (lf 3457383))) (node (node (node (lf 9740205152083120300038) (lf 112159246352436) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040452263) (lf 954868679756480564) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 137999044395034) (lf 1745107) (lf 1745107)) (node (lf 9445854497302812360920) (lf 999883785980035094) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 105016045559963) (lf 864793389747929146) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 1103496269726875696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 855785095276511268) (lf 3211543) (lf 3211543))) (node (node (lf 156132597514252) (lf 9150539909450900865052) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235342531) (lf 8634058123372137234508) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 891787497707847688) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 972881985465417790) (lf 3162439) (lf 3162439))) (node (node (lf 88858040197222780681601030) (lf 1053962166686400552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 1103490769484300296) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344877742) (lf 7674539165976971395084) (lf 131407344877742) (lf 131407344877742)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 900805696441352220) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 8043618180232095678508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432077) (lf 1130494775330652172) (lf 14027432077) (lf 14027432077)) (node (lf 811091) (lf 936849886958714892) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 981884783653765174) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 14630469684) (lf 3959857203) (lf 3959857203)) (node (lf 16577667271) (lf 1103490771363348516) (lf 16577667271) (lf 16577667271)) (node (lf 2007277) (lf 936857579513495574) (lf 2007277) (lf 2007277))) (node (node (lf 14295408787) (lf 954848888546983964) (lf 14295408787) (lf 14295408787)) (node (lf 11732417495893935505438) (lf 8486484160886587736122) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1576312652513787934) (lf 1130514569895690302) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 1564831) (lf 918828887084204072) (lf 1564831) (lf 1564831)) (node (lf 12027736546106338197510) (lf 1008926170010091610) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 972852292208640008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 8191327255104513048646) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 109960491499560) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 116559775957036) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 137998641741844) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 6494001592850987663380) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 102263910334522) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8486340043499488362550) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 1130514568285077542) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 7969786158045244817434) (lf 3318163) (lf 3318163))) (node (node (lf 1777801) (lf 1035913683047710748) (lf 1777801) (lf 1777801)) (node (lf 175926223028272) (lf 116561118134336) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 1130522267282505802) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 891809487940616234) (lf 3178801) (lf 3178801))) (node (node (lf 1008911880251736208) (lf 864791188308672552) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15638012103) (lf 15435874404) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234498250) (lf 7969930263337716285448) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3440993))) (node (node (node (lf 73735) (lf 918828891312324652) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 1008906378532012084) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 138000520839190) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040055) (lf 8191246162823429537812) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 981901276328181844) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 9150593966940080570422) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885001) (lf 138003205521450) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 891802890870800420) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 7379562406379015110684) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559289) (lf 116561655005256) (lf 17248559289) (lf 17248559289)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7969849220534656024624) (lf 3522875) (lf 3522875))) (node (node (lf 55528894308389) (lf 1035933474257109032) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 137997836271624) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 7674512144379207122956) (lf 15906726093) (lf 15906726093)) (lf 3457387))) (node (node (node (lf 106507) (lf 9060515892) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1035933474257109044) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 1130512368456482842) (lf 1794259) (lf 1794259)) (node (lf 1007723) (lf 891802890870751254) (lf 1007723) (lf 1007723))) (node (node (lf 14027202705) (lf 1106020) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029082) (lf 105565599039546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 127555160989744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 127555698196516) (lf 3326231) (lf 3326231))) (node (node (lf 10537361549) (lf 9150566931048665137180) (lf 10537361549) (lf 10537361549)) (node (lf 14295867587) (lf 123158993305676) (lf 14295867587) (lf 14295867587)) (node (lf 128108608643271) (lf 7674539163777948139528) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 972886383511928902) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120685952352403462) (lf 126450683117608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 1103496267042521096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1076488969238724782) (lf 7010501415318493364236) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 15704342568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 134705744773128) (lf 1679437) (lf 1679437)) (node (lf 202317522370608) (lf 7305658327697637818380) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1269899) (lf 136348770959412) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 109957874253876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 138004279803930) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 118753161723926) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 15435874315) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 8043699252721969889338) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 138001461477438) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7969930278730879074340) (lf 3293467) (lf 3293467))) (node (node (lf 12684861581) (lf 1035913683048103964) (lf 12684861581) (lf 12684861581)) (node (lf 116561924391106) (lf 128656551526476) (lf 116561924391106) (lf 116561924391106)) (node (lf 128108608413863) (lf 828752500516749320) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 127557308973136) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335431) (lf 1035913685262712860) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 8633941012189639344172) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1130512367516958732) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 8191246158425383026700) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 1053942377691824182) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 128649974808628) (lf 12282388627) (lf 12282388627)) (node (lf 135254830153938) (lf 1103512761596231716) (lf 135254830153938) (lf 135254830153938)) (node (lf 1810621) (lf 127557845057558) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856606773254) (lf 1053928081825529884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405471) (lf 123157785346106) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 138004280098878) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 127555698212902) (lf 3457321) (lf 3457321))) (node (node (lf 1302685) (lf 1116987273641295912) (lf 1302685) (lf 1302685)) (node (lf 15503777987) (lf 8634112174264247173210) (lf 15503777987) (lf 15503777987)) (node (lf 16644907208) (lf 891813890416492552) (lf 16644907208) (lf 16644907208)) (node (lf 3359067) (lf 8781650096957661364312) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 126452897726504) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1130514567077117972) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 828759098391920660) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 954868683179196480) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 112162400469046) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843417) (lf 134705745018918) (lf 1843417) (lf 1843417)) (node (lf 3178761) (lf 127555698114586) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 8043600157037493141532) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575613) (lf 1008911876358930496) (lf 12953575613) (lf 12953575613)) (node (lf 17248821471) (lf 1130534361910591562) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 972888576092618794) (lf 3391797) (lf 3391797))) (node (node (lf 3422904355) (lf 900822184887795752) (lf 3422904355) (lf 3422904355)) (node (lf 128106595147913) (lf 136354877866086) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1071984263790706696) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 1368199) (lf 1053936877918584843) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 954865381221548084) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 138002668584982) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 8191327227616722354196) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 128655075131446) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844703002698) (lf 101166881923120) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 8265042150715703230492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570617411) (lf 13422592072) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 7969624018563054534664) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 7969930285327948841008) (lf 3375425) (lf 3375425))) (node (node (lf 11544076450) (lf 13690830888) (lf 11544076450) (lf 11544076450)) (node (lf 99740291233317385855918090) (lf 1103473177297993736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960527) (lf 891789696731103244) (lf 7449960527) (lf 7449960527)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 1008900880973856812) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495254455082893324) (lf 666609718516678668) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1007735) (lf 972854491231895564) (lf 1007735) (lf 1007735))) (node (node (lf 42334217805837) (lf 1138740) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 13690830900) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531287650886656020) (lf 137999715483684) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2056429) (lf 127555160375318) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 112162668904506) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 138002669437008) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 101166210170918) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 116561924341892) (lf 119860995244116) (lf 116561924341892) (lf 116561924341892)) (node (lf 131407143297191) (lf 828753600028393480) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 7969903271426765963326) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 10470121500) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 918828888695078956) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1130517865075179532) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 972858889278242836) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 864793392096739386) (lf 253969) (lf 253969)) (node (lf 1387172460461703204) (lf 15435874356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777753) (lf 1130500274633703462) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 747682203357724698) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 9150359765465805717532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7084410014100092207262) (lf 8634112156672061128762) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7969885243834116915238) (lf 3244331) (lf 3244331))) (node (node (lf 1286289) (lf 105557411659816) (lf 1286289) (lf 1286289)) (node (lf 48933703852103) (lf 136354072559706) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801067) (lf 127555697967112) (lf 61030076801067) (lf 61030076801067)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 1105960) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 11543543852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1130525562193559572) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 891813891221798932) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 12886040640) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 8265123229802647207990) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 134701985955882) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 8191327230915257237530) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 12885721152) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821465) (lf 1103512764549021776) (lf 17248821465) (lf 17248821465)) (node (lf 3522869) (lf 855785096081817648) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 102261292744744) (lf 15235063971) (lf 15235063971)) (node (lf 15638143177) (lf 137999850315814) (lf 15638143177) (lf 15638143177)) (node (lf 7315742765) (lf 6124985642184786214924) (lf 7315742765) (lf 7315742765)) (lf 3539301))) (node (node (node (lf 9740061023700435124228) (lf 100064886702132) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819243183) (lf 12482723892) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 138004682096662) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307144792) (lf 101165404733462) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11879456909) (lf 14630469643) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 7822284280641524072506) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350171) (lf 1130512369932877872) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 7969786163542802956324) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 918820092602056732) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 954875277900152908) (lf 1859779) (lf 1859779)) (node (lf 1603345245797105700) (lf 7674512142180183867400) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506497) (lf 1071984266475061296) (lf 3506497) (lf 3506497))) (node (node (lf 11544076420) (lf 14227767336) (lf 11544076420) (lf 11544076420)) (node (lf 129206509478091) (lf 1130500272620437512) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 6493947545257412608012) (lf 131407411994831) (lf 131407411994831)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 100064618266635) (lf 548899) (lf 548899)) (node (lf 1333091880732508196) (lf 819749696892747820) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14832738507) (lf 137998104707084) (lf 14832738507) (lf 14832738507)) (node (lf 1007715) (lf 1044931879968833548) (lf 1007715) (lf 1007715))) (node (node (lf 95117487743109) (lf 918834388602028086) (lf 95117487743109) (lf 95117487743109)) (node (lf 105564995944592) (lf 14227767348) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406036) (lf 134702523777060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105581) (lf 972881979022753814) (lf 2105581) (lf 2105581))) (node (node (lf 46731190509573) (lf 837755296490520604) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356244527) (lf 116560715481146) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 16846225592) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 7969786164642314584102) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 819749693805658152) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 126458065109076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 792708304429465608) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 1071984267414585406) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 100064886702120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 8265096202707324796972) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 137998641578004) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 6125057704176870785044) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 954865384644313146) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1103490771497566246) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 855768595756826650) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 981870486713958428) (lf 12416360585) (lf 12416360585)) (node (lf 864796144030826654) (lf 112163071557696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818512) (lf 1130534361642156102) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457325) (lf 1044953871946547238) (lf 3457325) (lf 3457325))) (node (node (lf 15101075613) (lf 136347495333928) (lf 15101075613) (lf 15101075613)) (node (lf 1477224663142154248) (lf 128657893703776) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407546245347) (lf 7969885227341442498568) (lf 131407546245347) (lf 131407546245347)) (lf 3318163))) (node (node (node (lf 1220741) (lf 819749699509993516) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 137999044263958) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 7969849205141493235732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 1053954470104891403) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 138001997414442) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 7305658340891777351716) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 837755299309240348) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559217) (lf 136352327729216) (lf 12953559217) (lf 12953559217)) (node (lf 6913040483) (lf 1130534363252768862) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 972878686393663536) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 954868679756480552) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 1103463281693196296) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693645) (lf 7010429357724455305228) (lf 7315693645) (lf 7315693645)) (lf 3359083))) (node (node (node (lf 13490004101) (lf 116557292929076) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 981890277923356724) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 9445854497302812229816) (lf 90162772344854) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14026940553) (lf 15033171979) (lf 14026940553) (lf 14026940553)) (node (lf 103916399648923) (lf 8486367067296275890234) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 1130517867491098672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 116558702215196) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 119860458373196) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 972852292208476168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 127556101013566) (lf 3211591) (lf 3211591))) (node (node (lf 88859811084653856798556166) (lf 1117012562409111592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 1130512367248523272) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 7969687071156861091852) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 900805696709787676) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 8633913990591875072044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 137998104870924) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 972878683977744396) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 1008906381149601846) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187603) (lf 1035951066443415604) (lf 3557187603) (lf 3557187603)) (node (lf 14967005383) (lf 1103496268921569316) (lf 14967005383) (lf 14967005383)) (node (lf 2007261) (lf 972886377069330454) (lf 2007261) (lf 2007261))) (node (node (lf 10537312389) (lf 981870486713860124) (lf 10537312389) (lf 10537312389)) (node (lf 11732417495893667069982) (lf 8634058113476532584506) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312102422429726) (lf 1130517868430622782) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 1826975) (lf 1008900880973791272) (lf 1826975) (lf 1826975)) (node (lf 13490512067) (lf 8634085152666482901082) (lf 13490512067) (lf 13490512067)) (node (lf 136904835915977) (lf 828759097586614280) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178841) (lf 1044953874094030918) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 112155286634507) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 8486484153190006341676) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1103478675661520916) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 1053944576715079738) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 8633913996089433210934) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 1103496269055787046) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 891813891624452122) (lf 3350935) (lf 3350935))) (node (node (lf 1777849) (lf 1116978477548339228) (lf 1777849) (lf 1777849)) (node (lf 21475369022) (lf 981890278594658368) (lf 21475369022) (lf 21475369022)) (node (lf 123710025179345) (lf 1130525565817438282) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 972874282441244714) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 981884780365135912) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 1117021358502264932) (lf 13490512009) (lf 13490512009)) (node (lf 1126030764565946594) (lf 1044949471886704648) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3490145))) (node (node (node (lf 188423) (lf 954857688062918700) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 100062269456436) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 16845832214) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 7674755343157132083220) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 138003608223786) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 936838887815594020) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 8043645193033766928412) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248559281) (lf 8634058121173113978952) (lf 17248559281) (lf 17248559281)) (node (lf 15772475619) (lf 6051162634893771505672) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 1044939578966261808) (lf 3244351) (lf 3244351))) (node (node (lf 55528894341157) (lf 1116998268757737512) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 1103466580228128776) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726061) (lf 7969660049559096819724) (lf 15906726061) (lf 15906726061)) (lf 3285391))) (node (node (node (lf 221195) (lf 6711312395) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 1116998268757737524) (lf 3288703017) (lf 3288703017)) (node (lf 1728707) (lf 1130514567479771162) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 972867685371379734) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 819211) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261210) (lf 7527172404258653405242) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 138004279984176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 1044939578160955428) (lf 3162395) (lf 3162395))) (node (node (lf 12684861595) (lf 119857237147676) (lf 12684861595) (lf 12684861595)) (node (lf 14295867593) (lf 1053954470105088076) (lf 14295867593) (lf 14295867593)) (node (lf 128108608643239) (lf 7969687068957837836296) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 999907981276201030) (lf 3342663) (lf 3342663))) (node (node (lf 100617059360931) (lf 128649974808616) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634004080183119200394) (lf 1130517864806744072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976913) (lf 7674584201973245181964) (lf 7449976913) (lf 7449976913)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p35126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a2861c6850d0610d421c909b99e6405c677400b810208a4070800a9847405c6984869a186334c86383332136430c84582730d0e067419a8339056e21a461150cd80de001409343d780960f5a434cc5f00ce43340c7810500be03841148265010221a486880db084e42da868c0fb219f180468748698d06022443485b11a19433663c90cb836241f2864c8030e7d431e8618ce8a18b022421e80daa18709cc83c50c1a17a02f285fc7f10ded42f637b90bb8fe21b8a84dd09b00a242e60e581eaa16f02f437190b58d721bdc09750b38c022ffa3a1c6bd0e8542c63008c66a15f180464050ad831e064c635473d80120e5a005c25f0d0a1a0c14390530e7a002c02f80630d66316c631872b202e087c2d88c64a14f01fc0408c74a13709cc042806706661a4c3478687049a067419a833906760b2c07680db212a426c8538cd318be33a463c8265031e01fc213808500be414c07480e51a1e2fc4023841d015142ae63b818f18b9429e67490a7193142a60428185209d429e1138cd2a13b2004379509b84e61a1c19c82cb213a011c84d50a583ba284a83ac05f20e9428e03790a1817a414682886c6a13f09cc03382cb04091c163ef8704a13b1a4c3478273010a0934343833501da06c4052509b993233a410a8bf0a1271a0c503508f8d0e086c4ea50658d0e0d24654c2cb06610cce19990831a010cce1998ca90d261a3c82fc27b049940f612d80610d0e02f482986e306761ae4198871d056e07d2199c19d0665315683287188667423c654823f1a02424c606905f18aa084c1998ccc98ab423c84a8c8920be0adc8498c0d00ba315435986f318de40f484cc18f024d315682f908f195208fc6809093181a039402e8ce504b20894343863b0c5e1b1c39e806f050e00f419d8c55066a04cc84bc27305b542560be907ca0bf1a1c82f8330a12704ec68c509190021c62847cca92106422a846c8030e01422e349868f04a142264008774a10f02f437190858d721de41ca5083833a1a1c840c26f20ff0d3419a4ca99952346283ec6870d0a41ee0438166a09318ec317806705b64122654cca920f31a1c0ce907786960cd283ac10520e702f437190718d721bdc094506b834240ea654c6871952418e1a5833099533394831826f1a02089c6548229186a09cc66681c504ae035415b8c6f00a20794018903b1912063c082906b20e204dc606507180c2084c837c12703ea41b637c87df0e3d41ae6448105031e018462a813b181a00f410980e520d3049c03790678de6419640086c68ddb200c3765063a0ca34641a48d01033a26a434381e71952083c666906305960ce2832c19d0d0e0cd4831c9a904e609bc6668d01041e079c6545061880e0f8a82fc34b1a31417620a8400a07b03fc082903c9fe702247f9505b8d7a1c8282cd0170959415e09d8c0c8fb320243ec41ef8e4202f435e86e683cf079c01081ee816b02dc05a9055838a07d2829c287017a1cf4828c8010dbd413e02780a4a09b1a1434184370866412e69b90171a8d412634380cf01a20ce2823c687208b030c821c0c50671410603382730fd3072c10246c38d861fa281fc04d1f9140f681d8c88900b2014345503b8d0e1a1481cc08702d50cce1658d1886630ccc06a83308d8b0bc43aa86c50fe619aa810d0210ea940de32884c10ced40d60e881d30c8540ce0a58172a0631fd43a3c8090e8d1b063fb86c10ed60cf2812c68b0a6e4094403502f8cbe193c35682e30ced40b67fa8036a0571b143b3833ea0531d9c3a8c8130ea1409e3cb902590121eea811c65108ea130c28a8121092d408640987449fef0ac43a4c68b1fee1d2280fc29b03e60b0a3ccc7f90f311e9e40987a685ff1a1c17f501d8e1a406e3fc87488f7b00c401985688a6714cc238c7f70ff21ef2233c467018e11c280cc1cd202515461b88550a02f022422283710809405635585a686031a1c1838300a0271a1c18050118186031c296500f8cba19e2806c30b0d5136e61d78db8a01701a433083aa80030024002800108560ebc1ca812920131dec803c7df0df14016034844520070eac2c2c57d0b0a190a800c19f0a593ffe06680d3006d3ff62e88ffb8c9215c47fcc68b0f923fde3fc880a9feb07340e78642894b19842528069088a0eaa7f9c44708093fc632e86749fdf113c06d4fed8a1e10927f5c6310c7a129a7f4c65b0cf11ec640087b09fcf030406781bc9fcb28a41838afa87af01941eb80789fc715147f0c44108dd3f7e14a8fdd81aa06f27edc6830d0e2cca7ecc06501ea01e27ebc06507a601e27eac0f906b20a527e9c45f0eea20043c74fd184e217ea2a8c089088a0ff22a5c62f094d12ae25586330949150e2a8854b0d5114ee2a1853b0d513f3e5fd84e318093f3625384a50cc23f2a7e2c08906d63f127e5c43f00d20ee41b483aa9f93019407b83cd00f13f1e0cf8545088214b27e2c413087a0ff27e1c68b067a201c40487689f83145c18786a89f7f145c3544fbd8cfe0f742e68fbb89ce3ee634587a71f6f204c4024fb58c8e19ac2b68fb38fea1f1e40487c69f631a2c39b87eb10193ebe31c862b0bc2143c3544fad8cfe0f742754fab821e0592336c647096e19ba23dc6470cae19b223cc47908f600da7d4c5d505021832177c68105420c54177440b8ba6102a334c6470cd12dee22b845b16f5) (ReplayFast.packedGroup 6 0x1b3c37d90cca09b10ec82641fba17607ea8c5c68515ad462602e812ca30f02f418f86e50fbe1d828c2c0c301aa0a528c1c225051946061308cd4a2ff33ac15e8c5ca2fb037406f8c1906b208fc14b51398d0e09bc89c517ba1ee2be28bcc7b70e6545de0e2831f0d061d7c3b187f10f6e1c7437381fd017a15cc21d904d04e217f28b9d173191145d606c846ea2e70bb4672477f8eca1dfa8b8c2710bf1437e86f80bca2df1b8405e516d99a20bb46754ca98d0e32a28b5d14b0685427e0e5909ea2d3017406f809100e2459e36586d6a2cb0414093516385da0872849c0f92125451e3439146a2a7019c3f45147834243f61378334a12718ec317908322be0b7a64ac081043929863418ab11872066c84a86830d0e2ccc84981670c7618bc64a8a55217243f453082d8a1fb1a4c31d862f0cf61a3c87e831305be094407c914586b2457a64ac19b2076007c01890950c7618bc11281e51836325484180f905b20b7c170826d0519424e61c90930d06075c0cd909521722ac40ec8a54a1731a4c34782528eaf20243ab4c4384e60cd261cd093188630e48a28c77228e2f8410a821318e231cc02a90b8a28f04dc63c5145a28e45148a381670c7618bc8a9516181f20a5236ec7950eca1b728a3d147188630e409c8c78a28f451c31786870c7209bc19a81a5094d451e07c915f228d1b6e39987b70db545766388c8f81de08fc1464c4382ce0adc849811318f20b8409d813f18ae2f84641805f007a310c63d9147032a323c37988010d8e457463b80f922bf09b414a515d81ca321c03883b50766320463e85871f95310e16590831885456e04280ef047e43a28a6d08318ed452e3fb876a988731cc1098c76979709b410247278cd61b1634587f51012201a313c74b0fd61c9a0b3cbcb0d8a43dc8a686930d1e059c61c819b212a305462183591882452c61e41678d061b1448590f7229a1a1434381670c4d452e12882292295189e3628bcb21ee453463c86910c4e1a0c31c81b1132204fc558849702322e628acc62f0c7204fc25350fb8c5e18e42565051817a41440384bcb8d0a1a1c5e58087020e05ec0b44bcb8d8a43dc8a68c57022631e4173868315ce2f2c7ed86c50d060a841608ab1179243ec15851578bf231ba3f4c26d0fd141ae23885348d8b3f6c34186c515cd29860ce908320d64254018801f2116079235cc6b9195d1ea640487a88eab0f0c23546c5854219ec34187551792191c32b86c48eab0a843418ab10c9a1a0c5308b55212619ec34382f10eaa204c3a282e71a0e31e40d0833904e609bc5588cb319d2083c1574a61a12619ec53082a122ad298634190930cf6298414e915785e21d9e3aa88130ece4556141833ca05740ac3aa4167833606c40b3515385c20b623fbc7f90fed454637380bc8f2f20243cb514f8c9a0a7415850f7867643dc7ed514d8d061a1c87b8af8a2971a0c52a514980c2415463a514798e631ec31d862f0d061a1c62b82df057a43dc55f5145869231e287bc68321ee0c545aa514384461cbc3f8871d2283434c89fc5730be544f614e82aea277347421a8d28a273068419c51378336425289ac0870d0a1a1c01d803d184a3114083818102d142a607690a8a2671a0c13b8d17888617e2511ca231351326663a85b118fd288e13d913310d20ccc5118cb3041e084c64c8bf11a2e03cc1eb90cea267288c31d862f0d0e09dc0ce833922660b6a7e7cfcf17c144ce13b86830bea18bc31c858f226312b4897c683089e17e2896c44301b544ae12c825b195544a6227852ca24f10dc2199110a24709dc83bc6830bf1288e511827b0d7209dc341912320ed413e06180c9209d41de3439076a1fb193487e51258d0617d2891c0d70bf1442621385f8a1fb0a748844c8f824e04140808c388e5720043954a238d0e26a4511820f191e286419882a105ce295c50986470cae43f2647c2e1050628aa60dcc8f1836307a890c53f0951447e342868319b2405c66b503d8d06071481e908f140d44760e2857703f9446e85d9054a2331fc438e510d824e316a882c0e501c22f52647c22f0452323a365c7f10d9543d6030821321e91ae64349105221a0ccc3428c590d72065c6628fc70c023302882c08119551ae64348c5900be0ccc889825f017a1b8c35c86f7220a445e02f8128a22b16c465e51138d0a1a0c21a8439222332f480b8cb8a21f017c85b510d81ca04ec5f4510581fe0414882510b81d202f2884c2af20420bc2883c8130ea944168358c72a207035c19c51018d0a1a0c04490170802309c20a8d2ea1ff193487ec2af21f740c433550f982762faa60dc227183543de3418ae6a1eb00f403750f38d0e18ec317819d20f20b6c19c50f1997a15dc69550ef90061b527dbc2b720a91fbe342868318e631fc2bb901718f9188e311868b1f6e1fba876c5e5175943ae07890e980a20292873c08100c20714869821f21cb1c6c871c8030e5942ee85d871ca1c3018486950df8dbe200436950dd810a011c052505d8d0e2cc239ec0470092062a38cc43d20b91afe21a84391a551af63bf80bd0d7e1ba2359c7190e421acc35e86c70efa1cf286dc6e3017943663008cda8e7b1cf403950d78fe21de286ac25f0c02330469790d308721c8435e877d0735434e0e281f6a0bb0214342868320b943461b2839ca18f1a1c15b83310696)) (q (ReplayFast.packedGroup 6 0x41c48f880d90196138c0c991bd00fe1a1434191b70ebd47d607280df18411d7e13a827104ae036402e8cd919e632f410981c50d0617cc2b981f70e3a1fc4397875f043a0a0418e5071a3e209d4138825701b2032c271819300fe1a143419071232247d21e0c3c1017947d602e86831a7633cc65e80e7085a071410991f3a27e07ba8f8c6830bf247be3178639089a12b28f6d08319e547ae02e83b10735479600a8394a31f01740df8017038a0e5c8c78cbca37b46f48f5827723ca348a8f5d1e51a4641e468951e9888641da8f3c02901b546f634286830a9646f42718d1d04ee41e468651e585da337a8f0c4490bf1477e13b85f8a37b0bb4838517784ae17e2838c4e30d0a1a0c66c854b811211248c843c18dc61b2c039400b8d06035406b819b0016037c07383c11832320438c85f923790f062a586850d0e2c8c0cf862f0c72129c0ce80d70016039c8bb907105da347c1e08d1aa0e3002c0cf8cdf18b604142a580b1031a017428f90710f65152e0cf862f0c72129c8bb80d70016037c07391010a9634ec1e08d2a8a9745dc0cf863909c634c42a5800b01ce067c6a480d70783030c1e0519d8a9a11ba8becc310e323522456d1b51a7d002e005819b01ae0354342868322ee22b463e9017231646f2456d1770336002c853818d01ae035402e917d033a067c8e7919d017a1b8437288030fbe1c0439687830f6a47848c586830d0a478480b88ad23be476c082815505da478e0d48d1ca3bf31bc8ef8d28915b22b488f51e198c6335c68d91df820a47761768154a3b73184632918723714766342868723870bb459146e98dd202f28bed1770336002c853818d01ae035406780c900ba1a14341819d033e47248e791c7233a02f437287df0ec246a48be901723aa475c176867b232e34fc5e884e11fb6470c190519785da1a0c3439196a3af31ac2718c64a3ab355c271904aa2fb471c17686850d0634c42718d2b0642101415b917ca3a731bc21a8c64a3a3335c8c591caa39f473c13182651a36462c69451cf99aa335c8c59198a39b1fc437b91c0a397447c21a8ce4a38b46648e2519d81ae0354342868320ee4134698919d22ad412e34286832095472634286831a36348c80b84e31a39471e88f84e319bd471666a82651a5110062038400a38716ac2d782baa383017409451bf84160a3415b833b063546f60cd91bb94c2326464451b98b620fa2456c8ad19bd46661319198a36f104c20051b58a3246ce1c990faa34b0adc102519ba0ca344a8cbc5b11665462e341919aa30f098c1768015002e05541f08222a2fb00d41025177872645663178639033e12b2160c6bd07350aee16082bb0c45455e80b8d3ea29309fc14089e08d7f1afc69b84311a8d43a636f80bca0b3467c12e8cd4a0a7429c63a81c503dd321667f858119dd31c6638826904d632d2638cccd04ce34a2611cc231a7d22b6271851e857f1a1433d86830d0e0bb459183211666138c27085af0b5632f45e882b9857e0ae431148958b622c7a005c00b112a316a0f7c1ef03ed225600580d701aa1a0c8ab800b033e31ac0cd8c570d0a1a0c8cb8c6509c606a62d88bac801718ec3179059115a002c18982df190a0af444a81a918e1321682c88ad00160af431d862f06260b7c44a8c71190a067c3438cdf05da26ea642c05d04ce0af444a80e5235231c403f819b031a46cc8b9843b230d31c6133819b031a452438e87f10ebe0c7a44ac2bd04ce066c0c680d700ba084c1089053190a31e463b8c7106b245f444a917718e941be1768ac0a0a7084c15e81a9a3660bb46688cd306b22b0a005d059236a002c1098d0719d60d648ac400b833646d463d905901aa067c8c588ad20de341c00581a9235234a25a0c0d50bf106a60cd8c7b234a0174342868304d206a40fb87210f6e1df48db8d1d09c62d0464dc5b119a906a634286830aee346c80b8d1d09c62762005c19b18f601fc0c680c3019201740d4835922fe039412d91a91a5210ec829822519aa002c1138c2521d2326a456c19f1159456606180d5052a33aa456c8ad236a456468351b781ae03243428683202e101468d8363086e0e72837d1a5020a063402e906f01ae035434182690bf234a28dac0d521e5462e8798d22915b0cec82c863b0c5e0c4c15e82df115a067c4e180c301aa084c14a8cf8a2bb07141768225043932160cf8c84915b43dc15e918b04ce0cec8da88ad0a32066c0c6805d0d221a14317868f0d0618e425384ad202e31fc21983dd158e46dc05e910f0dc6004c3f8871d03ea07f48ae85731f9610928dbc19b01ae030c0738c81078315341e0846ea36b462c8d9814b034e253a8d9c687158146c6342868723160c5459151af8d0a2d1282cc19f198a03548798cb50c5e066c63986850d061a1c31c8cab05da2c8c2719059197946b60828128a3570174108803f00dd2b4e2f38ad2a353035c06a90768e831b2c3a051a785da32aa850d0a100e946960e28cd4a2bb066c06a82130422457463b51a3883210028d0c6850c5e1a0c31c80810106416466c519f84c60964675519d81ae03543418431086a34c46ab919b8b1e17f2893c6850d06449a8ccc26b19c9465e06b80c9232b1a148c9c68323230dac202518f8ae6081a8c6c18d0186035418f90cd86760a52834c05d21761edc39081f50026001c83450bb80ba) (ReplayFast.packedGroup 6 0x13922a5c19100fe152a272c1c90626002c31d862f0d0e41dc69b8069241e0b7c63782bd11250726225844f1a6d071e8e5826300fe064402e80bd0dc61fc43bc86e110060bb415c851900161a1433d8d55232e2f440e3852d06ce07241ca436787660ec469e853f1a750726396807f002e0d9c11185ab1f75071e8e5826300fe064402e80bd0dc2200c3968d55232e071c03386e30fe21de417682b901b2110469d83b1231e087411291bd018e036414841c79aaa178c1c991cb04c601fc0c8805d017a1b8440187830e5a1c0417686370c5e16740e390f120b9071e2f1862f072618dc2ce82ed04c6064403f867b0d061a1c27291870b620f941118b2f0442176c0e281c9038e15d45e786229aab0ae43418d5522e2351c2279206a2e3472c131807f0322017405e86e30fe21de437088030e5a1c0415c800b0d0a461c8b880d904ea14b41ca83b3076248626aacd5523960bb43439213197a33cc10989d4a427472c131807f0322017405e86e30fe21de437088030e5a1c0418982b90d06461c9099217243609e489f839ca2e3472c131807f0322017405e86e30fe21de437088030e5a1c0415c91872426486a6aac2b90d0635546a3844f22e135568e5826300fe064402e80bd0dc61fc43bc86e110061cb438082b900161a148c39213242e486c29682711aa20e5429f83b31aa9486e005805d0d0a1a0c90b852d072a0e741d985730bfa48666a8853f1aa9485e220844f1aa1484e02e9212a41302243428683088e46428e5c2b9240a482490b84392395485e904826b032201fc02e80bd0dc61fc437b9215a35a316a66ec05d06ca4854005805d0d0a14b41ca83b30762337290ac44119b6484e1d88394a42301748d68c589987330c29f8cc0a41f112c906c0f901b5482e13591e6a4130ae467292058d06113c902920784ea17e2902c191233647e46558cd118b6480e1099201857a41a28ffc43119b147e612e8267195d479e0c8807f1956152c62d4cdd99b614fc66e519b889e42b634191708a970414190c2bd221d0ae634286830a960ae48f390171a62480c190831d1a4642b48becd572336099421c807f00ba07148fc8577240207ba18ec32100fe0644176831c8643037c073917c863b355c13286830d0a405c69884390112017405e86df10021b4c18e8cf90c02352438c843d080230c218ec6830d0a405c8ff8d571a6210e4132805d017a1b8c3f88779240a019c37287df0ec2002c13688ad1a920c748fd857304160adc190431d84da0224342868306c61014063831ca40b355c698843900ba33142bb839aa4070ae466f5201842633e28ffc6830d0a405c69883b11f8a35228fec59d0aee2cba8f3c54b0572355c69f91e71a46337c2d891fd233733148cd8868a3fb0ae434191f919f2084c50351f980161a1c13791f90669479e2a582b91aae465c66f4401845210028b2c5e523d5100620082ba8d731ae465950cd9a360cd41a48d0a9a53002c34385af996a16bc19a48c1856e0ce2456c0890d0a1a0c21e80fd23ce101215cc6830d0a0ae480b90fa8b5f0d2465944e1866634a218ed199219a0c7215dc03b01290ae6271854b209a064c03f82b919b20aec68e827304de47b48fe42bb89c6336415c82570a96351c5e884e1209a064c03f805d0cf61a0c34382ed166616ac2d788ad04da33cc07280bd0dca1f7c3b083210576475a456c4e319b20bb465e88ad062618ec317868705be2b02456c2bd23ad0ae615c854b09c6351c826819300fe002c02e868719b2099445688c11a3a0ce415b91ed017a1b8c3f886f722c947b607291ec9183336434382ed118a230407d80da915b138c15c843f115a34aa15fc0c705290ae62a584e3209a064c03f805d1a76039c15c8257017a1b943ef876119b20afc68e827304de47f665e8cf30ebf084c81e42bf89c634ec6a382bf04da46f215fc4e3057e351a15cc4e31a76039c2a58d4709c241340c9807f00160174343875f19b2099405e86e10dc61b9440187f10fbe1cb437b871d0ec20ae403391fd1a3a0ce415b9164a3fb34ec6a3868705da231406d80f9237b180467942b984ca002c3438cbd0572347419c8335056e46da15cccbd038a09945e8819300fe19ec176821d04460c842e785af05711d7e2718d3b01ce152c6a3904d032601fc005805d0d0e031c228839319b2099405e86e30dca1fc43ef871d0ec21d7c8e48339066a0adc8db8cbd059634328dbc05d20aa084c686834919e51d7e2718d4704ca34ec0c982ed063a0cec300829519e50afe0c98265057d152e34286830a961d7a8a1c6cb0e5d1d7e3af91bd00fe01743418d3f236e110c8fe825704e209d413b8cf9198a348c66f80e5038a084c0c891ff07be450a8ffc44300ba1a0c8f951fda3d246de3af8d3f00fe01743418d4901ce10a48db80d904ae09c413a827719f233146918cdf042607140c891f2a36f1a0c8db85f8a3e310a402e836523e147ee02e91f187620e5a8dbc75f1a7e35242268d3123e2348c85691b6a3ef415483886b2a36f1a1c005833907621d7c69f83650852017434191f7236d47e61a48d12a3ef0adc02e877b0fbe1be48b2d16523ad47c63af844d1a620ec41b2842901ce01fc02e86830322337c13180bd0dc61fc43bc91b7872e41c62b985f48ebf1a1434184e323e2032c06c827720e21d7c8db8d1c8ebf))) (q (q (ReplayFast.packedGroup 6 0x1dd62248191076210ac03f805d07f602f413185af84ce32aa1fdc05d0dc21b8c40187f10e021de41ca82b98322071c03f801506ca05541768cd8838f0ae40e383fb01ca039c832908323290fee15c83fb0b5e3484139912f10d116be3ba82b9038e481a1fdc77507f61a1415c85af239e48847e3807f0d0a1a0c6608cf71a5e319c1099017031e34ec21a903d19b548868e7921f8016487a8e7c5af0bc60fec0e386850d06346c9109017227516be2d781c709c2448c69050c7a2461382690c2b9038e41943bac5af038e1dd45e884e1085e431c4348ceb04be3482863c77504da420c0e385af07f61dd45e884e1085e473c69047758016071c3ba84e1085e488490f91710c0201fc0a290ab18ba0414863910ea44331c4690521f8c7618bc343917784de0cd419c90a186920b6a690c1c700fe0174661cc61020a063c83947758b5e1a0c8bb81c70b5e42b41fd86850d06448c68d8775202e10a468e477587f60ae40e3807f00ba32d468d8ceb0426126c6308d21031e0ed485043fb857216bc0e3877507f6330c5e8886920c9487605e86df0dc620043f886c70ef24406038905d80120e52661c3fb0eea16bc0e382b900fe0174342910109c210e466191710ef21fc437180bd029a3f1c31783930c6e1674660857720b941963429064a3471a0c8bb510187f616bc0e382b90d0a41dc13b90659f8e347a1fdc7750b5e071c1fd8bd1220213821fdc3b108561dd434282b9001616bc296852f038e01fc02e921909c245c48d1814d017a41941fd51a38c5e0e4c31b859d234548661d8842b00ba41dc12b827719aa32d467581c5042647f41ca836306ca46b468e51fd8d061df43db8721227e07da3bac2b9038e1dd49034d298d0a14b431786392242336a3bac5af09ca071c8fe81c700ba16bc15c8685001614b42978d2904da0ec483b84e1085601fc341868706ca0e543ba877910021fc43c786e308be10241ee9219017a053445f80f9237948663418265183e242c909c0ef237934a60e382b91a52481e3428fc72106347a661c43907261a14005852d00ba330c1b18365235a43c41b3839aa35b1a143419049811210127edd04901b5330e21c8685001614b402e8395073a0ecc2bb8cc29a53071c2d790ad09c234a42bb9083196934a602e85af05721a14005852d0a5e071c1c990ad09c20ec47ed83fb087218bc31b859d00fe34a482e50cd8aee32aa1fdc43907261a1434186df0dc620043f8878f0ef2117c1ca839b080e0d8c1fd90f09fb70ec40e385af215a138421c86850572002c296852f00fe01741b283950eea1de440087f10f1e1b8c22f83dd1fb634a60a680bd04ae09a469445af838e0ae4225844f09c216bc8c790cd21ab180467750cd8016036434381c70572112c86685af838e0ae422784e10896110431b862f0b5e347c86a8cf710d233042ce85770426281286ac00b01b21a1c0e382b9088216bc68f83350692343a2d7c1c70572113c27085af21aa4406434860119d5435615c844f088216bc0e384e1220209941d884470896109c03f805d0d061a1c84285b120ca02f40a68b32a10b01746798cbd21e2084c86a50658dc61fc43bc88c18762017446045af838e0ae422385af210a34748328d0ca10b46b42d781c70572113c270910104ca0ec421380c701b2034c03f805d06ca16c49038207037e088c842872ea40f15cc8f887770522200c112872d044146b615c8447038e46b48fed0831a3946b6213807f038e0ae422784e12202099402e814d165f02f437187f10ef20ec4460c365072916be0e382b92202111c06c800b0d0e23042d78d1d066a0d2468645af8572113c317844b0c6e16740e384e101b2002c34186870b622cbc2bb85ae9183071c15c844f09c244041328447084e036403f800b00ba1a1c0a680bd0dc61fc43bc871d1a5207142bb91f103fa230468e51018572113c2209101038e436427051a3a0ba15dc3008caea2e3097c1348caea1b343646685101838e0364005868719aa0cd41a48cd2838f0ae40058685038e037407280df01ce46548c982ed235a02148b8918f237a44047e391a2a3970af42d88abea347463c189863b0c5e1a0c3438d3b18ce330416f82bd215a2afc2d88d50a31f11042258d2ea2e30ae40e380df01ce46b404280e5232a464c17680dd00161a14341918f237a468c8b851bd80ce09b406d518f8572111c8c751ad8d0a3f1c61751718d0a42b47e38d3b1aa216c48b851958d0a3f1c67b51938d0a3f1c66d518f838e039c15c8441242e34ec8cb8cdaa2e30e4c31b862f0d061a1c8fe8cc09aab1a0c21792072095071e34282b9038e111c044919289cb02248ca41c7a3960bb415c8685038e109c69e8d551a5645c48c58d47085e13928c5c275231545c663283130c7618bc3438cbd05be43de15e8ac09aab0ae48e581c70d0a109c176843508520f7c6aa8bd11f773f1c6a84d558d0a002c213852d062618ec31786830d0e0b7c87b81bb15f134f63428431085613967e38d3a838f472c131819100fe017405e86e30fe21bdc0e39197235a31920e3c1c72396098c03f819100ba02f437187f10dee0ae40e48bcf09ca2f463419206979f01748d68c6e89cb0ae40e491cb04c601fc0c8805d017a1b8c3f886f705da1a0c90881c50a9631bc27285ab8be615d602e857303de084c64244e584e2) (ReplayFast.packedGroup 6 0x347c21f8d1a99bb0d9c6a8843f1a6d1dd666d843f19ad0d9e221844d1a5d0c763b082c104da01fc005868707260c7419c82b706ce42b41998775020a46d48ae8d2904ca443a1b3c31d0ec2071c03f805d19360ccc8da915d0882111c66d8d3b04ca0d9a3bac2c1001609b43b081c700fe01746338c5b115a09946328367817a45dc46086e0863b1d84160826d038e01fc005805d0d0a43c483b91c5017a1b8437188030fe21e0c3bc91dd0eea463c18e852d09ca33741b3836522ee486a3bac07f00ba0b0413690f120ee47143ba50f18ec201fc02e90f123a6471405e91451a3e110469151458dc2200c3c1876123a6071c03f9145063a1104223921722ee34ea8e9c44f08863522878c761038e474c8e290f0a3bb335468f84e1115a45dc68e51d38d0a1a1c2218c27984e347a8dfc8eb1a39464602e9214912b1a1434186871a62337c6ab901705da225469f518f8dc61fc43bc86e110061e0c38081c700fe017418e84e5072a337400a91dc863b071c03f8d5719be0c748bb8d3ea30302248c847618ec20b041368067038e002c34280f922fb23c406d48d5881223523b0d0830ec1342e2268d0aa2ef0d948dc515da2fa337a64dc6390c5e0e4c22784ac8ec31d8464d81911986112c68d4c9b8ec2326c0e386850d06457466a8d1b09c2405c8f1515d9936471403f805d017a1b943ef87b50ec2071c34286870a3e470c66f844b19ad1d863b091578322063c6304761993647140e3807f00ba02f487886e110061e0c3b08d2309c2111c68e836523011d861608c9b238a01fc02e80bd0dca1f7c3b086e30fe21de437088030e5a1c0487880c704da019c0e3914505da055400a801323f608742b98225237d451666f844719bb1b8c3f8877919ba3362878c07f00ba1dd605e86e50fbe1ed43ba4c9b838e1a14343844f089a330c64d903da1e2346a661c1910326348a64dc07f00ba330c05e8c9b207a098c683503d9936334a661cc9b08920ec41fd8d069937031c8a282c095a741c437187f10ef21b84401870123e247ec15c8d1c8583002c31d862f0d0e45dc16041fb83f602f21b1c26120a90b061b181c70d0a1a0c16090ad09c22b4c68d901724423472475c6850d06326c4754ad389c2476c65a42c185820d8c68f8cb5038e1a1431b862f087e110c68d859d175613821b1c2c1038e1a1431d862f0d060d8c2138cc3215a40f4880901705be474c8ab9113057a2b4a8abc6851f75440634286bf1f8a34ba81ec685072610e435f8fc51aa1330e3428683198641346ab8439086a455c8764cc3884e42b21b1c191058201fc02e8363198642b463880bd0dc61fc437b921106c60b0466190ad18e21a142a58fc718cd330e0e386850c6e18bc220844b089e485c8c7903d19810d8e0c8807f00ba0d8c8568c71017a1b943ef87b5038e1a1434391c319be06443bac1c70a3d0d8e16081c70d0a1a1c1b18c710eea440421f8c2796460bb466d4775832201fc02e80bd0dca1f7c3da81c70c6e18bc1c9859d22ba071c3428775175715dc5d54775838e1a1434391c319c90d8e06c8191058201fc02e84490886113469d8cc11a5e0d9413380bd0dc61fc43bc839d0d0641c2160c77506c632d4160807f00ba309c8568c711985476e34286370c5e0e4c81ec5770b3a2eaa613c1c700fe112c22784471a36138468e857706ca47c48c08bcf8eee2306401878286c70d8c3bac427085610bc21490ad20950d8e0c881c700fe017434286830eea42b463880bd0dc21b8c40187f10e021cb43c186f706c62f3c90890170a96476c9054363a15a01fc0c8805d017a1b8c3f8877906c632e42a58c6286c701741d883628eeb0644160807f00ba112c227844718e202f437187f10ef21dd465c88c119791dd603f819100ba02f437088030f061cb4223844b038e1dd41d881c91a56309c1f385b119ad1dd603f819100ba02f437088030f061cb4380844f0896111c0e387751a56309c81e83e28eeb01fc0c8805d017a1b8c3f887790dc2200c38081c70eea0bb48d3d1e502a91dd69058ce48583071c03f805d0d0a1a0c1608775239e469c6918d1b0326405c68e90ad18e2138405e86e10dc6200c3f887830dee460400a812918c1473e3428683085a10a461151a78eea071c3428687215a31c48e791a71645473e03f819100ba02f437287df0f6a071c8e750ed8d0a18dc31786831a6e16748768baaa447017405e86df10021b1c039800703dd1dd616081c70d0a1a0c3ba8d1b202e113468e84e1244306a466a5181a37233523bac2c100ba071c3ba842700fe064463880bd0dca1f7c3da91810322109c8e7c54b0a3e31aa8c0c191084e457628f8cc4a203071c342868721e32c8c1768cd68eeb0644213807f089211346958cb904ce02f437088030e021cb43c18c270eea0f8a613c267018e033403f84070812309c0298cd722ba02a281ec19100fe1dd68c38cd6858301fc02e842b07620b048568c71207a348c0c98774a07b0b048568c71076210ac03f805d03221dd605e86e30fe21de41b1c393072a0e6c1b18365235a43c46a342c1876210ac03f805d0eea348c65a8193207a13846388577058140f606c842b00fe017434184491a3a40f483891f0a07b1de43f886e3230202f23bac42b00fe01740c8877518e202f437187f10ef21b7c40086c7076210ac690c05d2201)) (q (ReplayFast.packedGroup 6 0x347447585b123720f9c00a8017080e054410f816d044a08a461280f10155100615c8153063a0f8c03f805d03520b0482c80bd0dc2200c3c186df10021b4c0e386850d061d8468f84e122ee34740448719087a10046124761857216ae0e391d885730c741f1807f00ba06a41609059017a1b8c3f886f72321054e18e83e300fe01740d482c10572416405e86e110061cb4380868304ea16ac0a98d1f088617f42c18d2682a709d418e81c700fe1a1434382ed117605540a98013020605b410e82250452089c8f48c4d185e32845e88055018e02922d5c2750d06336c22185fd0b06338a1fdd11519990ae618e83e300fe017415c8c71017a1b8c3f886f7242206a40e383678d0a084c4fc42b9863a0f8c160807f0d060ae41b383fb233e28fc2d58761196916ae03f805d017a1b84401872d0e020c741b381a90582071c342868705da22ec0aa8153002605b410e82250452089c58e86830b5528fe18e83e300fe0b041fd919f05720d9c341876119810fee66a8a3f063a0f8c15c83670352097488f8cab21b20eb403f805d017a1b844018783063a0d9c16081c70d0617e42f980c50aea11ac00b906087c706448328cc285730ae41f182c1233e06a40e3807f00ba1a1434380bd0dc2200c380872d07f632d417688bb02aa054c009816d043a08941148227163b30748758c8c87f71b8c3f8871d08860174341821322810f8e0d4831d038e1a143438cc107f6347a15cc1a9038e01fc02e86850d0628fc22191a319aa064405e90d90dc20eb440187010f063f1415c85f919b203141f1840708d528fe18e8cda83530c7416081c70d0a1a0c67b8b2f1756340410d86b90352334210dc869195e340434986850c6e18bc34786830d0e0e4c2bb859d174e2c7466885b1043633cc51f871904a12eae5978313063a0b0467b85e30886431a18ec1c70d0a18ec31786830d0e0c74213842b085e10a48e7904b1aaa448c64d90171a3a32f45d59204993710ac21491cf241234aa5d5c2df18ca225617682bd156d0fee10983fa8d731a14341909a863b2eac64d83330c020c7222bc2130d710c7618e82c11756326c434833321aa225403f814500ba115c85580bc88af1b84401878319a21a0c342901719e6071c03f85b107ce115c67f83bd16bd326e59786011756471403f805d038e0c745979085032202f437088030f061cb438086df10021b1c0a2904b19ca45cc8c3907708ae0f8a597c2c1038e2cba5d5c31d00161a1c5d582770672326c5e882cb1a15326e1608c9b2246002c343827706720adc03f805d089e113465c8d310426096c0c980bd2236335a64dccef089a448a5d5c31d038e1a143438bab17a2113481e4baba2ae0c745d58c9b058201fc341905d196a096c3b08cd4a0bb01fc02e831d1756097405e86e110061e0c39687010dbe20043638c9b0582071c34286830be64174176907702aa005400984570aea0f8c888505d863a2eac64d86830be6335c2c08ce2993701fc02e868301b2113c2268cc31972346c1338213017a1b8c3f8871d20e232e402e90d319ad2eae160807f0d0633ac6778191089a462c6688caf23f21d860e285aa863b0b040e386850c6e18bc1c9831d0ec221a4199859d0c022eac657476185820c740e38b2f21e20c740e382c10ec10c7618e868323be0b0418e8bd11936064490c4c9b87620b0403f805d1936467c05e86df0dc21b8c40088030fe21b1c380872d0ef2447483b82ed196a084c82e8072a23b01fc02e82c1233e02f437187f10ef21b844018701038e45b48d34c9b8582326c88e91f904b632d288ecc9b063a0ec486cc07f0d0632ac109913f2445326e1608cd0863b0b040e3831d193621a459790d921e3064484250d9838e0b0418e8c9b10d21d8659791c5076201fc02e80bd0dbe1b8440088030d8e1c04396876120ee0bb4842c60109c141de0e3807f00ba0554002801300e609fc10e4b2f8d0a1a1c8b68b228ec333443008ce4863b0ec41c984530582071c34286370c5e1a0c18e859d0ec206440c984e10c0232bc67c8cd10aee111c5d385b121091d86160831d112a036403f800b00ba1a1c05e87610dc61fc438e8b2f06720ccc15b911d0d712cbe18e876107620b0444a81c715a62cbc8ec8cb4965f01fc02e80bd0dc2200c38086df10021b1c0e381450426488c0398577000a13848b9815495a74764675489598e245c419947618582114c18e90d919c90c7606c83b10582002c02e86830d0e113c18e80b70326330c6628cf90672084c15b91f719bd0c761608761063a44ac1308cae863b1d8400580d90d0e0c7419c82b7066a112403f805d017a1b8c3f8871d112a46dc65e489580fe0174597476181b20ec4160807f0d063344655825b042641c491143fb85da272a18ec3b1063a112406c82c100fe0174341919f15a602f218ec449058201fc02e8cd119aa09741fd80bc8583071c00586850582019c136831d084e1d848c791d120ee22542708435228a43c244ad04d038e002c3428687112a0bb488088bb241d463e3b0842704da0e4c21890f1115a42b435f50f189ca34ea3b0c427085610bc214904b23161394695431d8ec20c740c89083240e330a18ed083063a1d84160826d00ce071c00590f120ee45f48ec915ca2fb347c27080fd115a46fc06d515d8d0a336c8a2c0fd22f943c63ba91d91a53) (q (ReplayFast.packedGroup 6 0x330462690f519ed07260558a610016017434286830d0e22e40e48c7b18c21384043816b226a00cc1f1808104ca16c468e9017080a346c213843d088e0d9c68f8d230762065c82843e399aa072645c800b0d0a1a0c0e4877504da0f8c8c083fa8eeb0724055800b0d0a1a0c3438775174e022480b840518fa00cc0b54ba78eea22e463881c901562984005805d0d0a1a1c1fd808702d6009401980ff16be2e9c2d88cbd1a5631940e282bd02561be43ef871f03fa15cc1d583bd1a852e9e66c8c5b032a22b25afc05d18de33946668d37032a0af40e28b5f0df21f7c38f81fd0ae60eac1de8d5a915b1a143438087001605ac07f80ab14c2017404184350b6232ac62d82bd024e1be43ef86e5017a037c84a8c1e8eeb0724342800b236614b41c9862f0c72114626384a887c71a1434383e287f702ac8dd41c983920fec06c80d3117211443428687019a002c0b580310c7618bc5e5877505b11de6040910e8eeb03647ea4451815629840058c81191222b464c43fb815607241fd81c701b2033445c8a6100161a14341868718e246cc66e845102d603fc3ba85b10ef2405c4568d2e8ef32cbc1b3843f1a551146640843f18f90fee0558a610882485c2238d3b0b62336a0e4c42701b2034c06688b90016017434286830d0e039c1fd81c9038e2e9c8cc877902d600c407f820708a20f6c80b911f18c6020405e8bcb0dc60adc85a44518156114c53084510b0e338c6ad85b11a852e9e1fd81c9038e22e46388ba68393036406980cd0156298400581c9241e111c66b85b11a552e9e0738427019a002c02e86850d061a1c3bc816b01fe2cbc1ed9017223e32e46318081057a42da597c4270156298402e8b2f010202f437187f10dee2d7c2d88cbd15a72b4c6324b5f80ba31bc5698ccc965f109c02e8cd91956316c04182bd017a42f4886477981562984342868318fa322480b8c9887f7036406980cd117202ac530800b0d0a1a1c3bc816b0062041c8cc83fb040e15cc8d98447163a0ec4073842700ba06a466c8c47010200f482843fb8d0e0334342800b02d603fc0558a610c7618bc16f91b3088e0fec58ec19518de31944fac5b118b50fee8cc80e7084e02ac530805d13ea28fc04080bd0dc61fc437b83fb00ba15dc6378ad3857a049a4fac3930c5e18dc2ce80e7084e06a465e89f518c928fe8668ce493eb0af4572477981ce109c0558a6100ba322413590a71932111c0e380bd0dc61fc43bc9164920f02ac6448c730aee0e4c31786370b3a09ac073842700ba071c48388eb817a1b8c3f8877923d522e634182710fdb02ec2fc44018d221a143478087010a022460c842511aa31fa1f1c08702d6009490643678156002c06f80e7185e425464042c1a1121b1a10dc4432159071e0ca819918d506a602e80830d7a47c2055c00b0d0a1a0c0e380ab01ba039407381a9058247d467b80850e3247b41f18333043633bc66885b113ea01b41b38b5e87c709dc22190791fb50b0684181a9815603940e383e315a60f8c00581c70156039c0d482c10d0a1a0c3f6826d115a10042708d1d0b6227d403f81c7015602c41f181a908021384073800b0fda09b4033917d1a520b044568d1d22ee1e143f8877906ca017403683948fdb0f8c0e380ab01be039c0d482c10d0a1a0c2008c2509c21c6468e85b10fda27d41f181a909c2071c05580df01ce0b0461287191a3a16c4342868300da2d7c1e18d268fdb32d427086850c6e18bc341859d1a3615dc5d345ab8fda115e3b98771068510062d583e381560394668800b038e02ac07382c123260f8c033826d22ba10fc87d43e3815632ac07381a919ca071c160868523b643b44fc80ab038e1a140368b610786338a160c6850d0e309a0d4c0ab01ca071c34286870352110c8568cd119d60bb41608cef139602ac07281c70d0a1a1c0368b0106cf0f0c67f42c18352110c85682c0863b42343bb42c1872602ac07280e7232a43ea0d4c0ab01ce037c07280dd038e002c342868719ee347c6178cdb04e20bb404288b901b602ee22791ee8157071c16080ab01760c74199886903520d9c889431d817602ac213912282a733cc2198cf88177071c342868702a6470c05580bb063a1a14341913b09c2405c21c9100817702ac05d82750d06442205dc3e3165e054c05580b9017601742008457196a346c1098c61020a470437c87df0e3e434c3c1c5731f95115e1f186851f8e115a3b0c2df0571115e22b86870d0a071c0a982ed165e331410989ca88af02ac59791270426054c1768687038e1a144e5440187c62cbc0a980ab0d0a10c42008fc51a391006055843708620b040e382ed0802482469e44018d261a1434786871a7e1c641288c31045228721f1c1530156109c18e81c70d0a18ec31786871a3e2f441768cc118ce0af416f8ab6857346c48d7415381561a140a9904d0572339421c84351f8e1a143418c22857302ac18e86850d06354421c84352202405c69d41a9a18634020a9c0ab19aa054c88f8433240a337a0a9c43723fe482466f40ab8582071c0d480ab02a621a422b868513f1054e34180ab04ee0c740058687067206a40a982591a2e0adc03f8c67020a063c8874153863a02ac8998cda815706a418e82c1038e01fc02e86850d060f8c82c80bd0dc2200c380872d0f06054c15c840123b2347c2708d1b202e) (ReplayFast.packedGroup 6 0x1a1c1768893117622fc45a91d707ba0af465e41c98c7618bc16f800b0d0a1a1c5f48bdd17e63f3c44a4153843609c431d862f05be002c34886850d1e1a0c5f58cd519b232ac62d806501ea0af405d844d01b60214453889d025310941ee8898817718bc31c919b095902d605a826304c232d205ac5af19a902ce68684e31a2502ae1388294801702cc84180ab09ca002a055c0b309c2002e059800b0d0a1a0c34380b5011202ac0b58033080a036487940ab815631d409480ab18ee31cc10986830d0a02d480b8c7d07b6054c05c80af016e02cc530805d0c6e18bc05d83330b3a1fbc84789a321a6422c35987190762320205dc0b30d0609dc8f040b58d0a1a1c05a8087001605ac00f8031025202cc0558a61039202ec84a908b1446079460d41c9816609dc87940b5825202ac6398c77042602ac63f81530166002c341868707f631d413b8339056e02d439085f90bea1edc221844d0ae61df464091f118f9054e05981c903f6054c2f386b910d107ee05983e321062eaa0a9c1c90112002c34286830d0e054c0b58033080a03640fd4153839204a43418685202e02cc055805d18e631f463b821304b6054c19984390aee414a0e4c0b303921386005868704e60cd486584e08bcf420c05944e18d061fb41fd41c9816618ec31781c907c62eac8a390a122710f8e07280b3015645320e4c0b30392095c87941c9839202cc0558a6107c6179c19943e38392109c89180b283930724040808319b107260558a61025202cc0e481fb04ee02ec199805d017a1b7c40086c7117216c43af8cbc83f743cc05941c9825202cc18980ab18ee31fc63981c9084e10d486341c9842602ac63f80830166002c02e8687017a1b8c1fd8c750fe209dc38e8fb7067104a690f80b38156002c02e86850d061a1c0e480b318f633ac630808702d62eac01980ff03f634742028427089210f42238cd5238a13846918081032e04a405e41fb815602cc6308c7b0d0a1a1c043800b02d603fc012803103922eac530808303f632d466a83e30b62138413a86f30aea065c691844f17a115d602e857501791bce21384312316346a2bac05d0dc61fc437b91a5024d07ee04180ab0166318463d86850d0e021c005816b020e311483e816d03922eac89a8ceb21ea1b2440186d503f6065c6919065212a3094204809283f707240598ceb0156318463d86850d0e021c005816b020e31145d590f50d8e200437980ff238102ce0e480b303f6139635c86830d0a405c044800b0c5e1a1c31c857509c904a602e86e30fe21bdc300812918cd139627280ab191231dc21e90ae8d7311245e841fb816607ec90481c683f707248fc86830d0a02cc80b83db03f61ae465c80e5042631020fdc0b30d061a1480b8089001618bc343863903f615d60b58033080a111c25641fb82a61394055843d088e241c640415388921392059c0ab14c202cc58e80b303f60fec3428687010e002c0b580ff03922eac8cc815300ba15d46328cd901021dd405e84271aaa413469d8fc71a7d15d605983fb0d0a1a1c043800b02d603fc0e48bab233201740418575017a10cc21a84291f76355a2bac0ab0aea29823bad1cd0dc507ee05981c90d0a07ec0ca81c718ba31bc7e390b083f70724059815318e207ec5d58775183a1ae23bac0b318e207240a981fb010e2eac3428687001605ac07f8b2f0d0a1a1c043800b02d603fc0198025115a2d7a0fdc0ab191231dc63f8c73010610d40fd819518ad07ee10980e50156298402e8c57057a17940fd46bf86d200da0a9c0b3039202ac53083fb17562c748cc83fb0d0a1a1c043800b02d603fc1c986bf0156298402e8153010602f42bac6e30fe21bdc8e0836793ea31ba0a9c05d19b231940409072817733cc66885b11a0102ce05d8bd10176072400586850d0e308c043907d02d605b40838153016606540e38c1918ba30dc62d849b007a42547e38c69182e319c11483b522d1054e0e48c23010e002c5d586850d0e05ac08380ff23f201740a985751956316465e808102521bcc37c88010fbe1b1c3728367017915d605d86830be61a14005815303921dd4611808717561a1c0b5810701fe47e402e8573187a084c61390d30102071439085750f6e1b3c37d8ad306cf072434284291f8e0d9a61ec1c91909054e05d877502a632e462385811991054e0e480bb0eea308c043800b17561a14343816b01fe47e40a98213184e311c61e920118c9311e34185f2988348046314c3d838a020402e85730aea434c219872118d61edc15e90ba82a70724679917f18ba054c041910e984f480462d4c23a3f202ac63b8c7301ca084c62b8ba7832a48023bac0bb17a202ec1c98775183207245d591f9174e33cc60eccbd2406319260cc00b0d0a18bc31c81c70a5a15042544bab801642548fa4ba786ca10c404191f90d0a1a1c043800b02d603fc02e80bd0dbe1b84371880110061fc436386b50dee1c7445c8ba7025231625d3c6850d0e021c005816b020e03fc02e81c5003200f46208c3704260af482a48b98d0a1a1c043800b02d6041c6688c3d21ea32aa3bac0bb015631fc5e88365086207240558c7704ba002c3428c73042631d40e287750a5a22e42a08c82917301741d991fd07291dd60558c73042631d40e2843101060974072805d0d06071c8f943e3a33e4164668436786ce))))) (q (q (q (ReplayFast.packedGroup 6 0xe415c8d06807300e415c819b028a18ec31782d902ce02cc3428687010e05ac0128031040a09d41b340b38072051431d862f05720b640b3868d01661a4c1b080bd0d0a066c84a86910d1e18e40948153084a3f1c270431f80fa0384117804301210ae60598039001604ec5fd8bf3017b020c0cd907d02f605b484a800b0d0a2fbc5ee910517aa2f6412e805f032a010410d80910daa200c37086e3017a2ffc2198fc71809086e005822917d502ce05980670072021c342863b0c5e1a1c0cd816b00622f2c16c8359212507ee12981c981de0a520e3c033071d04be1708294816b0cec18f40b3807218ec31782df001602d409786850d0e021c0cd816b01fe007c83e80f9212a05140b383a307f606c409481c71f9202cc348868f084a072466c8d4718ca34ec6148081032a049c21780e32181071e3428687010e05ac07f8025028a059c348868f04e2086c06d8425084e113c0e3815319b2319469d8c29010207ea0a9c153057104a60948c5e87f7002c5f843a386b204ec15c800b0d221a3c5f48bfb17ba2fac15e83dd0b622b1c606821b08490d9e66985b11a31072615c836707ba2b1c15e8cab0b6233320a9c3dd158d04a615e8cb28167017c0308c58807300e405991bb04ea44942c18c86816702cc68381290167179c01c863b0c5e054c0e4813b05b202cc1fd8d18816709d431d862f05b20ae489780b28393054c1d184e482a70e8c01c81c900162fbc3428c0d02a610120e4c1c904ea18bc31c9130874700e431d862f0d72179c36f813b05b234641d183fb87f634321d1c03900ce1b7c31d862f0d261b9434786f704a6011c07c813b05b209b41058079010a06ac8de83a30de51bde07c826d05211b7e07c826d0dbe0a52372c13b0dc91ae601c81c90d721bce3178639027a12a2373c035071d1b96033863b0c5e0b643f446b980161ae460446df80160d645f846b984da1a0c2c185f48bcf002c5f5813b19a516be1d284a88803002c60442d7817a1b943ef87b50a350726226918a807300e463c800b02762f8201cc039080104a6005813b17e50236032804b00f100e604680390d0a04a47e382d70b5e433c01c808d0d0a04a47e381c882a73f1c0a945af8b5e33a21fdc6830d0e0bb41fd42d785ae34620e4c2d70b5e04ec0a9c00b216504a6094800b039104a60a9800b0252179c60245af801604ec5f741538d1a00e434983610c7618bc16f813b02a50b5e0059056825318ec3178128811b1a0c04680d716810236005808d03932fec09d8d0c811b00e404682d7039216bc3428fc709c6179e09d8d1289cb1a4c346813b06c107263428fc703910b5e3428fc719be138c16b800b21f1087637280bc8253138c3b0408d80720234094813b196504a601c808d23f2064403f868500c204a4227852d0bce139417681c50dbe089435c821d02761ccc3db86e71a1e1b8e214910a8dbf03cc0d990dc8d7304ec67444e5a3f2334466d80e909c9179e34291f90d261a4434786830d0e094421285e705da1ae467b8c2f0452287c50e83dd14351ae621486b9184203a42a58c168d7310a4176868701c610242a58a1b045231722f3d1f919a2307c66d80e109cb10a48f3412980c247e40c8812909ca0bb40e285e71a9210a4079807f19f203a405e86e110061c04396821d044a4374854816d189e040c0a744e58bce337a094c6930d221a14347868704a2109409482ed0d72139467b8d490452138c50e46b99862179e27185af82760b5e349863b0c5e1a3416b83610571139634286870812286c583822909c633e2094c685183e337c66d84e3025102368fc819100fe002c5f48bff17d62fbc03080e908520bb40e280bd0dc2200c380872d043a0894114822717aa2f940428051215203b45ec80a5020605b40a74039807202348d491ba89c304f4253408d811a1006005812e811b18ec317808d197a0b7c63282bd19b21a1c837408d8072067c04643fb8b6245ea046c63b0c5e0b7c20083fb072602320a9c00b0d0a2fa45ee8fcf057a2b5a046c15305da023427041539956316c15e815289c31a143418687157e2adc2d891d4880b002c7e791d917d510068d4803887f7456401c43e381fa10fc06d43e181fa0cce22080da83f7038c887412988122dda05dd0df012900e601c80bb22ae46ea05dc0bb18f6466c0e340bba336330a01cd0a7001602ec8dd8129007204be5f9813b1a0d00e631d862f05be1a1c1768039197a43dc63240398c7618bc16f80b505da07ec07a803906660af48cb8c6e811b476427191d7057a331201cc2ed0d0a1a0c343889111262adc55f83df06ce16c41f08105199a07142a5812f0df21bdc3ef87f10d761cc43818019043a053c01c808d044a05b40528c348667465c66641fb80161a0c3438be917ba472c6064129817646ec31d862f05be02d43428cd519b232ac62d8ce5057a10d4094839302a6152c7e3800b17d603d40328cdb01c6307c02383bf00f1054e34291c715ad04a631b862f19ae167451f8ae4817718ec31782df00161a4434782710436054c61c8c7b18fe2f846398c571902019407a82bd0176113406d8085025210020a9c2710d06054c05d8069072611342fe858103f6483c693868705da23120fdc21b04e218ec31782df0d221a1434781c901ea036c042842503f634748e48d1f11aa30920fdc6850d06) (ReplayFast.packedGroup 6 0x1eac3cc848a990f1fdc24586130cd1103622c85d30819321623b84fa9907057c640c47d09f931fe18386a898fb452c19f4c7b8242125a11bc281046d31e63da872098ef18a42df4c758d16183c33447ad8f121eb2639c29d05e531be041808118dd1b16362866898e301fc03e817498df15642da4c6b88e613aa387c7890e1d1df6030877d21ae416c86d800f03ed31a604184350ee5319e04280ed01b53196284850098c7014c0534c6180aa07aa62fcc61031e317a630cc611ce2065c7654c61832a06440cc8e74980b03ec6024c5f8326064474c4c5da1de1dda62dc39718b30b040394333833e03ec1994c5780be1f7480481268da742743694c4f8abe16f2626c2c100e1311e02380a6988b14a423e84fa9883157c2fc4c3d809a3f5a61cc195057a049a61bc47d0a0a148427d4c35820e066c0bd8162986300fc03944e18ace1382617c5690c850dce1ba83730c8530a62a68466984f09bc612435f84de0d2461243578312309c1af83570d51309e0c38543052a0a5c06c80a308d9107e21f83aa848b091420f4c2581fa0a52611c3bd07550d4e1a986a89843459c0494c1d8bba170a60dd02906791fc621b87f098330cd419b830917fd305e1388290981b09bc8b04c0984ca436a602c5450379300e28986a897ff0a8c8094bfb869209bc14a4327864e036a1f0c26f034a0f825f4c1a517d12fde2fd85f917e7157c2e14bf18bbe094a5f7c36f07192fae2278ad297d309dc7f74be58abe16625f0cfa308763e825eec513092d2f6601d806e97ab1b1c84e824e97a300d40f54bcb855e1d1c3b4833c97573fd40f54b77a22e41b40fe4019a22e401c00c4b5f887e11a21b3c0ed06cd092612482470d512d0615b871c965f00d41c54b1d8ee61ba4363877f00e600241ca4b0782da0492569c2770bf5202e40586ea958f0714848872b03ea088c15b8a6185d60cba51fcff503d928762268a1b86d20eaa20fc41f015127d62ef824c849f063c08291168497093c352824a920f09dc19a48d586d20ef41c648b9a00e445a456c5dd0d51229e7fc856c913b0bac19d832e91331b5c365806e912b0da41c64891a2f2087a434c5df04a1204e8a1807290231a2c3b8833e86df0dbc1b6c36d0c85203e03790670e39108e0288249084602a2406c277066d202e84e9116901303ec23448078f161cc2401c47309110d9e237836708d5200633282de8ff342fc09342dd8e3e401c38e42d585aa18d416e457580ce15d23f8c19320e902ee03e80ba83df01840f747ef80d2400a0d4c43103511ace03186b2894b129425347ed86e240123f5c08122c51fa628c91a08fc3020c8bb47df8876147a2a5c2670a951f7621990d08faf01f48b447d58c9e3fc23e8c64f201d1f2e07c8fde87c701a41f147c9885647ea15dc07d05751f0613090e68f7f0ed46dc407380ba01ca037c05d00dd01c602e807080eb017403a45b58cfa16d22d9c67d0b65139e33f84e68adf19242b7414f80fe053a0fac06103e9025603e8094843f020410f415180fe05420aac07f02a90e660318398872f018c1cb409180fa02421f2c08307c90e560318394873b018c1ce439b80c60e6a0fcc06103f107f603081fc83ef01840fb412b80be04aa096c05f0259049e02f812687cf020c1f3409380fa024a205c45908150ace32682b28563193415842b58c9a0ad2247c64b091d1236325848c8917192c24542af8c9a0aba111c08104450fa604183e88cd7191c33544eb8cfe13aa274c67f09d10bce34082f285e31a04178466f8c8e19ba244c64b0911088604082208ae319242b8456b8c9215aa2b6c6490ad90ae632782b88ea71fe43a947b98ff21f22396c8090e591c2e404870a8d6f1fc435b47a18fe21e82377c7f10ddd1dce40090e88ee31dcc3b8475d8ee61d723a7c7730e9d1cee3b9873a8e531dcc39447138ee61c4a3dbc7c10f7d1e6e3e0879a8f171f043c547118f821c423dac7eb0fb91e963f587d48f131fac3c447a38fd61f2a3cac8130fad1dd640987d08ecb1d943f047638eca1ee23b0c7650f491d7e3b287948e2f1edc38b47378fbe1ed2399c7df0f451ad640186b48e2b200c38a468b90221a2a398c80f0d151cb6403868a8e43203434546bb90161a2a00cc6bb00311ade35b80188d6b1ad400c431b85da0644131831a86c701841b1471d820a017c84c471980ce2f2a380c64d22791bfe32e90368df3193c7f446f781f63f8a1fec08907f902b604280ac81530214054420580ce08121ffc08907fd100e04484028b7f1a0c2df420d80ce0832104c0670411081e03382068417019c10542fd8d0e0bf233ac64f0ce9125e328849689fb1a1427e45c38d06170a27fc68509fd1406342850089f71a1427d43ab80d20eaa053c085014d029604280a48b831a0c2e045c58d0617122dec6830b7901e603280788cf3193c33c46778c9e19da181c68706050bee34382fa8de7021c7d54165810e05920b1c08702c505a604381688a071a1428146e587b602f2371c04b1fb10f5e07b83d68017002c60146e180162ffa36fc00b17f51b560058bf68d73002c5f745e780162f92272c00b17a913862b28036880b1fac39b43a381ca43d21b3c41f0a850d862f0824c857313247f8416ba1921cb20b3c52d08fa14020a9c7b70ec504a60ca9068817b420c01c40b390021bfa01cc2b91a1a)) (q (ReplayFast.packedGroup 6 0xe5262ecc5d01253e7603480651b860ec47ce50f5891217446614bcb85362f2a879c74721e31da4876c28306853646034806700ca364476b82151e2943ae034806700ca0ebc1da8d90a1d301a425450e79aae437e43882aea1b3034c067806921b14376034847509514366254847d0a5931062cc8c410b3543562668d3101a6033c034852d0cba11f425450d3841e368a868c7470561433e06880c1052941c6838914ea19b084c1088ee4a197005c1ce50c984263d42863c01b004e07aa861c0d3018211ba690c6cd0ef60ec469050c184b607ba359c6b303ed42f6814833ea17718f432081d4a16b0704859c26903ed42c67ff83aaa15f11341d550ad8abe1712382c4190db70dac1fe4103820605bc0a844f589ea40e236cd0350409053e17682290db2053c00280130db51b66383870522f21b643f5800701213efe1848fbea157138c0aa46db84b21b6a854c0ed02fa02921bcc47f06f2190a850c0c1017e0dac02b8036a13709840fe5099832a049a1f6c50907da311284ac0eb00f1424e63e866e86470c14191508f80ce081c01680daa10b1fd43e3856aa10711d4839c6650c854036357900ca0cb15642b550378c2618548394ee78c2a19aa65ec78b0f991e2639087890821201e80d87b9197a0ac2205c807081516ce2f2855d0b653b6e18785e1014609420e3c01f038d02b602980ac9d6f02245f94e778c9a39da75acf0f1e3e16c479447e78f721f9a754c64d1d513abe08982b29d531aec80d82ae9d171ab481b4dfd9d163c4c15e8f4e97ef076c2b848a38112170406680cb01122fda311c5570c92188a432c4c91fc5218e016820490c3348c29a485d898a3f8a42cc79b0911215e28b842490ab17ec2e2481b8e5a1fd433743558996129a0f2cedb05ce24440f288591146215c0d8881b1bfa0d5415086570d02215443186af0e4e0224042802f003a171c43286a910ba194421284630719215632b80cd017e0224042852f20fa171c432885d084a39b443084b310a939b61bf846e9bfb0a8432b86811bfa2184289885d10ca1c9a6fec81b10aa12cc0dd886290ab215408c8d79856232e63a787ff0cd121962eb886491470d64449c08520a6092a440c56d10e31e8c3a5485985ce2444449865710b21fd4335485983ca216418580850f8e41940eb887106b20942438c5c70bbe22fc6a388bc90730a6c15841e585ce24440f28839112521be32b866a908b19842d748399072195c43881d9106f0a6c87f48358a1a32e20f2c2e71222089400e802d06b20d2c09d81e51102032c0168205010e39b47578eb51d6e35e415e8213106d07961a58359019600b41028225010a00740f2886f1bfa0bb441a884490df1a043238837114621bc0ec8e778e921c026fec225003a00b40f288351ced37be5fb85c0910322040f28ea891030214043822b044e37ba422cdfd04523b9a41ac83503b2077c4224835906a076c440507d8cae1c9a76dc0cb0192022419c80388e4f191c3934c878c8e12cc39886bb0f36321a769c67f0d1539de76d8e77057a3b4a83cc473091541de04480870a0e41ba839c48b056241c63a7879c9d5302140438deb1d5208a4755506f88ee1402832c08506b2092a830c51909d1417614a824aa0b30b9c7f150578e421e8c2b5505584a2032c05f8294a0a70074828c02d03d5182639086c30c114136340872ca097174c3984fd78e9e3f5a81ec473096611ec807c7f50f2e1222451c5d9114540262378424a00b0a747fb50038112021c7f8c47d0a013fbe01d807122ce0aea7f4c74d0f3612327f1c65d0ced3f7e66184889fb71f1c39686170ad93f6632e84cd0d5a19da7ebc7ff0cd53f3e1368ccc9f93014c0544fbd88ea129c254844b184508d632687470e5a08d415a4ccd8396081a5e7cccd061e029a1f4c43106ca0e745e783e898470da4611428d81f20d641464fbb886a0d942bb839c9f6f020c21987729f6703940738eec9f5714c428e4fa381f23b2e0ce80da9d330d641474e7581f239c60cf80da9b7310fc2354d5b9ea23dc40ce8ce89aaf17446714d5588e613a26a8c5711f6619aa6a4c47f09420dd43214d478ab215b26a1c0db1a7f021c8094d3d85023f0a69dc6070d861fea626cc4d072934de2e285dd07f934c603484aa9a5f03ec0768ddc98b310ac1d88c59073534ae01d840901251b6e11480910db63252694c18f020a053a693c4731f79348e3db87309a3f039c2148cfe9a3b008400f82ac9a37405c2a88d198bba16fa689cfc51bb5343613982049a1714bc25c4d07820204146e54d0184de0cda67fc05f20e533e602c81ea99ef016401b4cf38ac2198c3214cef818e03142fc416b84b20a1c0b58c9499a709640e18227043d1c3e06c80c7040e008403c4297888a334a0bbc08f08221c3c0bb428f852e03141474ceba0361daa191c32305460bea674c26f067133962278fd099c7155c2b64cdd820e058a66dc4c11981335e2678cc099ab03c42364cd386e20eaa1c8c64d0e410e1e1c380230721334639086c30c19333607880a89993014c20c836b0711331614d874f055d330e3cd87309983141c23b8496997b187c2b5461d8f2e1f1c2b5861d091132e623a84bd092d32d633284ac8f6b1c843da85b4995f11d424b4cab87ea30da650c66505b1326e28483f509f532663888730991b199426184a69913) (q (ReplayFast.packedGroup 6 0x34a40b78e1a80b701a40338f1d00b6084c12d881486cf01a474880671e3a016c16a8f7104ce0af440b90b6868300a403483ad1d2207a47278f7b095e019c78e90d508b623cc1b3834106260af416a889e868301a47a88f71069a23241a086e5a29619ba1b3c09100d200a41d681e91c9e3dec22d806710863c720f4c09100d200a41d690d31f3a430a014c0910272044c1d680d3018201a4014801b10be04fc0f48f63076a3d8444c806900ca1b541b38e1301be019c78a84070dca1b248d590c71dd11b9606f8069007a43bc04a90c71e7a3ba20f4c13f075a443409c809100d2019436a81e90dca0d9c6da821304b60e8c3639091218e35cc0e081f70ae61692372c06900ca1b541d680d30182006c4058d6d0dca11a45e78542851b104c7e28cc1071107a60f480e510be00f41d68069051a36d41d186c921de431c6478e23076a3892647c02900363594203838a851b044c06980c10052006c146889988d220d41c4428d9132431c14648998826101c072803d00de1b1c36490ef218e226412d8d650dee323a6b2c069012a44d41148edc991f01a402d8e271c42065c7db41e981ca00f403480650daa0eb4033801b004e3a1474f8213076a3a7403786c921de0d9c6f38ed7080e0254112822f03d239f21b3d10d01a6030400d8367083a2f3a5d3c197024d237e140834291b70eb472788c79f3a442a45bc21304b62e9a149c0d1018200a400d82930bc20e2a372c3ad00d21b946b6485f86b2433a411c1951e0d202e20e8d6c830f061c354435d8a121092146d10500d236441088ee8812301a403281391b4e01a40328091027e36da048c091090e3702048c06500d2044c067802511be02446b2828d1af605f40b2428d80ca01a408988df012235942578bf50daa0eb4060801b051a029c052880b0842178403484ab2226236c0a588b7060e1aa41ae85471fcd202e8898822851b01940348d750202063c88b86f50dda02446b284af022605b408d8045051a3622211c515195d0a36060842300ca01a45fa86d501a200a400d8189030e1aa41ae8c8f1b4232bc46383890146217a048c06500d235d408080911af6063c405913c8123010403280691aea040406880cf004a05940b6811b0dd61bbc84e86d7222e02bc0488d9b044a08a41468da091bf12bc0348cc10956148486a88df096e238a89ec04102de046a89dc0cf004a05fc17a8162a18300a400d850d218144e633084aca26b08bc04a4d6b8ff619ba1adc51b0ec61bf21a9c35b06a504e66b5813f027144c63a782b49ad735ac1d681391c9f15348614d6b827235ac09a8e509ad7393c0328139076204d46b5512fa22e1bf43b1851c9c9f04e403481351c9d44ae3208635095904e609c85191a61449e3359031a0620ac2892c0e50426096c3b98cff0d8e00140374fd780d23f5c869d0d30766448e1d88f84a1a73df47cfc3b51ef53cbe03285331e5e0ebc6df4533876614ca797c0651b8914ce1d88fa48273434c09c83b3076214cc7978f9f02663e1288fc1c503dd446e2ec81df21d70ad4870c8710ae104e62998f2f21a601a409c90e1076a04cc7bd50e180d204cc7be4fbd84c2438209cc1390a6615148754ed781a6030423546e581a603043724e078cca3ef2463c281118d226688280e500d2019c76b8e07007e08bc44c82baa20b09ec1098d909e7b08ac79e50eb80d204cc7bf50d39e5e14cc7cf81331fad430628783889faf01a40328da71b5a0ebc6d54f9f82723cbc7cec5451a611cfe38a873e9f37083c8604f999fae20e2372c41b08d51b7e37286de9e5f04d42994cb99972453a796c2111df13c0e1d685a69e0318541584139827223d272ec7f50e8e20e26dac06900ce3cbc8758f2c9ae73c0c1da8f009adb3e6c1da8f9e8a6714cc03480651ada35cc72c83b51b6a3e746e0c3ad221136d6299806900ca35b46b98e59076a396c2a08e5c9ae701a42998e5d0a8a442a299c53302720eb46b990c31b69210e10988429b6b0ec46da90c71c7536d60338e410422210a6b9c53307660ec46b984c71ccd35ce2a285411cc114ce0328d730a6635ac1d690c31ade0ebc09f8d708a6701942a085451ae20ebc6b7413980ca14bc22d85330272442c6b74d958ef6435c80390db001a445a09cc52f0a66116c1d680d3018201a4032813908de36d26c9c5590b9615b209cc533075a034c060846f0271240e31e86310951212e8698d948273116c86a80d301a2019c0328d93027236f425b911b120615dc2fd8dc08273019422d81391b55166e27b852c8a6744142cd813908b63e641d98533109544762ab856a9e0f099c900484b9f320ecc2cd845b075a435406980c100ce009c2378f3318c23c1c108884a9f3343547cc84b712193e6622d83ad1f31446e25b84b111c6445633090dc9f33034c060806908de3e622cdc45b075a034c060911108de398a2cbc59b0c62165a889c513195d44461d690d50b4d14ce299866ea21b00a400d86510719441622d83ad01a60304882846f1ca1441609a845b075a034c060910d00d2116c1d680d301820ecc882510d88de3e12885c3ad21854426014801b071944162378f7a9f3b034c2618f9d1982400240ac8150ee51af635e839ca0eb063c83a51018fea43fe3a382aea1f7077438050f983be17642b84c5b802e001c62d4bf78bb22fda87bc6c72112) (ReplayFast.packedGroup 6 0x47760ec916ca3b7195c8a2519b8cfe466a8ecc72d23af1da41a151d5a38e05e28e9c5e30c0d23ce3438037055223ca8e8c22f0569426e23a909aa39f195c57351cd86d6100a77bcef70c1e186c6bc50ff9f6a1fd430f90fe9aa3077c2ea8d5121f2472e30a90dea39329542ec8bc0a38f1934386871320361a2c30d82b0a137130484d51c583be33128e1c6630ac6190a8e0c1df03ba269a77bc6471ded46fe79082131b5546ee32386c4a37318fc17d506ba0d619a28dbd13503b626e28daccc106d646ce02b838a9def451435d86151ded263e8a28655131d46c6089918b1b2546be33088f29367076c4d951ab85460cac17d51a989a6125a662c64d1989469e3268b95232a28f28d2c64f0d0e0a8c32f86428d831b0433551a38bb21cb242cc1dd17951f3642c87cc9337077c0ee899aa3430ddc8d050659ff24192643c119190d468626684a29f7f1a1c7df519f80b20e328cdc4731fbd46660ed8fb4a32f12cc56c519583be44d28c9c1d913d546460ee89a8a31f155c32a8fb4a31721c415a47d5899a1f528c3c4f90c853f7e3258fdea203440423d517f8e2205ca8bec665094d45ee33083a5094545de32a866aa2e712cc8a2517183be45b614d82aea26344c4345516ba2ca2eca8b4c5cb22d13316662868a96ff112406d4a3196fe17642eb8a3096ff292c2ed8b7ea2d3173c2e68a2ea2cb12cc727c1191c9d458e02880a6a2bb077450451598966393a81bc43d0aa5393e81b8e4ea2af1884246514d8116095230cc74d0e9e1e6c34586190919452e2eb8818a28f0464713848ca28b1934362514186e211141ff513f8336067417f513d85460cb417d513b85f606840b251358cfa15642e588a6a2030a6c88051118cc2190a63fc68718fd44368a782b105362aea55fc29b157d442e06b8336900f201c35d51098c8e1924554510580522342869c1a10669433e07b8078a18f12cc861c5d11035430632786ab0d5142de13d8342a16745ac33450af834e036a855c6610b39426e32e84a2a12b1a04802c64d2009421624080369c9f19a43fa87470f2e393a841c0fb08dd4086880866e9fcf118c2a94fd98e5a1aec3fa901b1e033c043354fd78aae3ede2e890569987330c2464fab88b615227d1c65b0b253e76141892a9f3700dc1558f7f8902190a7b8c48102213d8e08c8f61907233ae67583429ea3008c0f54f3d85160952238c4710cdd3cbe63990210e013a2e2e48e8a9cbb397423d4f1598fa11ea77bd01b05613b76323864b15293b5e0cd80da9d7f187c1794873805221ca74fc4b1096625aa74ec7f50cd13a4680e82b4903b00a440e47b58c921ed2745c45b19a13a1608381249c4b17247124e7d833606f23dac67d0b961ed2727c48b1c4f18841584e258ba226223dac5590f69388e32b8a629c4319f45584aa78ba21724553414f84ba053a690c0e71a4105de2ed81769c3710b47d54c5981ce3162703c4c31c0d315e0cb8c568353039c0d44dbf8ba236fa6bdc0f91af5384e02191349bcf064c8554dc18ca2420a6c4c0fd1b71320e1378fa28fd7098c3f547e188621f823efc1990fbd1f7603187dc8faf00ec3eb4c7983a236222cdc1a30b3515060d18540827320d409c42e785ce3a2a2d9c5c90b6531be0d2880c980b142c64148d7833e3012122c0f104890aee06f82ba913f1a14343816900661a0c83d80d72092068401c44f5834613d2433c57f113d2176355885c90b7011c84a47db85ce3f623c6c36b07fd1cd62bb86b2881f01fc0408c72847322342e387350f1a177c041807d0472103a3c6c7db121108e63c6873b047120fe33f88ee906319343408720847301f4040886d11fe077c11c47db8b8e1f6c63788fe8fb7171c33e864d18f11cd647f85c70e6a20c42ef85e111ae31bc2ac87db0f7236fc41f47358b8e020403e81df04721cd480d873b0c9a0abc30d868a9063171c42d85dd10ce31bc2ac87db0f7220c46dfc1dd0ad936de7e685529b6b132c2554da184da082a6cdc7c70e493646018801f03d5313690e8003002231326c4c2c9041135ee1ac81bc9aeb072c1044d738ba215aa69bcd370b7d35b607286b29acb190416d4c5ba0ce01c2359cc5b0d65356e0d2852c9a53071484d4d2380aa0492684c5c90ba617445bf4c478a1a125a5b4cb690bca2daa3dfc0f5052914ce2998dbf0f7e3712299c5331ad913d608784f481d703ac6234c8f88ee13f25e7c1a319b923ce321836f11b7158c01b48c98b0242ba463c10f09f240e22cdc4470b3517d633085928be717cc06c85f4913f18c431486370c7a40d444cc26d040d217e86b83949087175c2b548198caa155c842866a902f15dc85948158d8e01ba405c17d014d153e0e08f9a83d3044c41a4029805204fc0f445499a4614e22a0c4f702c90a4e4208819023220ca09cc0690956034c0678cc10a5900a61d68029218204e40898292805300a446391111e5d0d9e1a185390f6e1dba1a0c6330c820b7a149ccaf221107a61d688db1fae130c88440918202445a02dc197222d00a60f48069005202440338f1d075a006c0138e4f1ef6039c02d86c7235607ac77b405b8052024409c80691d2204041d681e91c9e3dec07383410a823dfc0cb842d06ce0c4c2a785491a12019436a80c1003642740598127056e016c7a88d5b069a0bac14986a922760c241838ebf014a)))) (q (q (ReplayFast.packedGroup 6 0x38041148ee0a4ff0c54531527da4b241ca911c15d244541ce23e9072a4f7059c27f527984e216fa511c27d0431086e10d8a22a4ef3cc46dd82131ec949d61b58036a4e716c410f5271a35a00e2937c37707f949b66d68f5704263c8a76ec64d1db949ae9298ca104e6081a2fec2770bf949a622583aaa4cf0b7c1745265966a0c545745263807e3162930c66324b2190a92fc03d00e1493e4e189d5062a2782866c1d91e5d361e9278d87219a3b5292ec1d9042d496e0d284aa9eff19947bf46c58c8e47cc3625259854a496a915c06701a248aa91ec47d2479493e92c924ea4b70a9c01b4469888211a27cac275040d3d367a68f9505da3b42892c061224912263098488a4b308541078d8ea4af36bc7ac925584263c9a928c66509020a9c32151fda3fa4942929c66505b5215e0518856a4a32db45cd84b11771493e78990cd1b3d4936156836e989b018c626524b8a224302924c1090216190a857c1af215d491e0ce8334a48b0a0c540523d8a1613ea55cc29d05362ae291ac29d09664082916c283137148ae067833505a9488e24284fca41f12d454b51f7a3ee19aa902c4490db50c9e1928326a397177c34185112019460618780990516094252acd5115610fae7f6918107d63fca507d1cb2392283c52a51cb813e472463a91e3141e2ac40ef8ffaa38b19842ca50e1a1c20aba8dbc15f0a01469e06280c3066d437e33e8b9898eb14846024adba45a201226bc65b0d56135c232c59f0ce91186232846101b5173e28a8496813f2b6c5d98adb1782408c04f8adb0b9e31ec3238aab149e31d40ec8a028b9f173c5274c7b89662e525a4c29b234e476a56dcb49176e437c56d8a4716932d2432091b70a2a47142578c7aa36f46dc04f91c509662e628e2cb49236e027c8e282a314aa077c8808ae6a38b2ac48dbd02321be027c5a482a3236e12cc51e85cb0cfa471456651b7a1be027c5a482a30532472c8db8a18a397172c91e50df94262d241518a63013e195c86f89b8a36f172c90751a7895e45a424b519989662a5a8cad1cb0ad9236e2b088da96932d245db91951692466256dc5cb0cfa2b6a8ccc5cb0cfa192452386bb0f7246da8cacb491545437e2ac85cb2331430e32490c2933f267c2b650c7a1be364a5a4d023169135ae35d87b920360abc30f856c998b12fc6574a3f80b228fa5a4c09f0c8e294c8f190c70c8e28f45cc9195152d294e1848b48813f027c5298bc29693057c8094a53813e295c04f8bc9013e294c90d8ab315b7077c91a4aa18c261232529c5d90b96294a507c649023d26ce3248fc28beb18fc2fa499f8f4635aa39dc113166d027e04f873b1765027e3ed809f0e76267c5a48a4315420c2490281df0bb2192466291a715b5267e39d89b3141e15642e5867d0c92267a4d9c73b226a077c4d9499f8e421e8c6df899ea3231ee46ab473b8fb61cea8b4c1131fed28d60ef8a34975b21c46df4b37898232ba520c59f057128d68c88a128e77027c8f1873b146a2d3c5188b831556193439687e5149e11647d44a358e76027c59b8a410c9228c48f18bad146a48ac52a4bad8c9228c48f18281175a45a45c34bad8c92478c51887210f462eb48dbc1df1b252eb632491e324562a3a520c09f175a290259bca310c92478c59b8b4524562d5239dc73b2392027c8f18b4f149e2aac3269222a36313048d88caea34f0a8c17d83131a793abe14186069aab132433c473b8c92472404f91e3248a1cec52a8a130ab21c843d18dbf13511cee81184cd0c92197428b91c923c60a045d6868b100a1c8439d874f0f4e1e8c8d391b703be08ec8b68d5701163abc0a28d550a3248d45e28ae705460b9416d86790b0e12aa91ac64924693abe184901303160a6475751b78c9246dc55851a7952e469c5cc4bad975a2a72922c64914562d548ca8a80975b19248ca8baca4870a0c22d85aaa483048426a8496a00707746a3409f82be142c04f865d08fa14048a084cd0951027e285815f0612400c23e8c6521aa0fc4809809f23d127f60ec89fca47f0b9433b411f8cfa419204fc11f013e062a6a3d16d10e2351a91ec1df21be351a2d5c5ab0c1948ee3f3860ca47319fc33e8ba08abb157432c85e503e615e2837c51502be41ba91bc29b21cd45a622c8cd0946345a451851358c9244d291acff91b2548ce25384a9089614b2918c2750db148be361876ca45b1e9c274522b87ba102a910c65f244148a622c860ca44f111c3c652258502181a3f1c7750fc5488e396876911bd4886264921f85ca19e290ec4b310c1486e33e8bc8a433111c1ff47fb80a6062a3d2c7fb0f4a15e290bc3a507b1485614d8ff6a4230b84650520f8cfa476a905c79710054826259919a9f733ee46aa5207a0462a5a054c18b01da02a2902c67f0cfa2e7a7efc6131fbd478e33e91e298eb31d43a782af0c36185436252038c360aba251d017094547fe8f49012a3fb47f45c884b716b947f625984b516c9403e807866ea3f70a6c32b82c2a3f318fc80951f78caa2aba804c085011202fc0669008a3eb47a417d412984ce0af40728128a3e7195c32a8ae49507116422d8a829037191c40d51ef810e0bfa8f6c15b202547a615482ab006d479e04380850315347e0418d1e9fef19347fb4c758ffe31d28e4c5c92391389e71384e8a3cb04640b951e38cfe2eb28f0c4dd0df1) (ReplayFast.packedGroup 6 0x459c15d4d2587624cac6994bd3876234ca373cbd3095e044c312862b24ce1b9c0a18d15078e12a25e9c4af21d11b9e93386e7095e044c312862b17a64c5c25483a123cd2f4e5e99267095e1894327862b266612a2636c0e701ca33d25e9c13b17a6193c6038c6d19f600f408080e51a49499e781813b266e4d1c60351e78d3e1a846bd80f923ce499a9a3c03d0c9e1b9c7818bd318da04049a38d4b01ce349603886c7213a4c740958d25056e0d2c17453478c4a12bc31584a70952112c84152678c4a18b43278c8306b246f49334bd38dce12bc312862b075a12a4253844b1e0604ec5e98c07076a420c6a55343a37a165299ec101025507e60e0821103f13c0e32785a71a292f4e3278f028dcf19449a18b9517a64d0c9a386e726864cf29a3c651268e07745ca53478ca227ba9a1cbd3036604649a19345931a0774495534383662f4c08c932f131920de32b883697a706e40dd84af0226193c5e982e90286345425786250c5612a41e39341809a01e25e9c1b9035a06ec540864f1566194454b8625095e18ac25384a9089612d45448bd3074a47dc3fa87ff0ee218a4312862d0c8a1a74396833f06260b7c84782750b7e2a9a5e8c05917a20e3299fc1dd125132f62eb8411197a15c230fc61f055d4cf6327865117354cee32785a2a6730efc25453378c9e169a99ac85b0dc60942999c3a50b454cc60ee932f8ba215c43e7874f24063ff2373c5d10dcd4cb616092c4a657016498c532983824c9e12d81f69fa73f4c962532588320e3a991c41d18c5317607192c508123172990d0ef01254c7e1de8c06a63b0654048531b8aae415a5e9c3bd17a5047e2e5811e98fb195c63e53198ca2225298bc6250c56067c25350e98c4a18ac87447898bae1e2298ac6250c5616ba331c66305bd49768e290ab074a169a313c62724b94c4e18a905f06794c4618a86811f854c3e1bb84f320914c366328e9d979e13ea30ec61d1d39182e2f1860a965f0084597530b80ae32ba94ec1dd0dcd4a5e94b8036a477113c94e4ed9a47615c270ac1a31c29362e23e926e90973b644258d8a9db33b6410982111de53b6676c82151e311cfe0728259038600fc1138215050e1cfc0f0530980ba039412c821ca60f00d4016802700420c248fa4741a5ca08543a0530588ea4a32981c6510d0a141c35453018d461a9c12852ffa4e20dac01c4c8d88ea323297ec0571069461e343918720254bee2ef82ff05f618fc08685410b85156e117801700121c6c38a81e30ba2156c82b473588721cd297cc0df00e54ac632c81f325614bde77e8f59041e3c9a97ac0fb0aa54bce325872c97cb17e45f285faa5e328044db81df134d285e0ec81db1551282e5058a5f03b2285a505c1dd03b6282a435c8f910d6077c443486390c6036a972c03f25c94bbe01f8070a5db084c95252eb805e0e2a630cff518c14ba622386daa5cf137c0b247418e820a1a972c21500dd4b8e1b28431072d4b8601d80708f1b10f43c652d9803e4b6296fc2a105e14b760d18162a5b7020403f8deca5b300cc1c5524d806a00cc92652d78022005c0f752d584e20afc7e8519587ea319287fc275041540de291903709f51b9e373861123291b9e87f866a83db016437381eca5471aac9514d558cba3552969c44707f94b463208635094d4b3e1fc84fa9afb120425444a39fe6128a66ac0591dc1105620a8cd49adb03940748d7c8313096c6b641878312061a966c5e1051d41fe0ce907e878301741e052cba06a0822964c58718454b1e0cb8090a58b10c41b28394868f0d441a386a8a58703c421e8415014e008c1fe51a9a3521da2647c507191d4b060728072a57f077487352bd8d9a01c295dc55f2555102e2e9840a85fb057c32082fca5730c5446851a98eae2342818c1191071239628a81212351234614e82f090e74aec330890511ca1984439802911a2199425f837f0272044c95c829b206245da95cc89722962282439c88310e60dfc43a914b10f9239695c88f5257634c428c865311ca41ae259906aa577197448652b98052132c46852b780ce18fc31882daa56b363c2bb8da6a567141c27d52b185420c5416152af860e0bea956d1b92557177c2df52a98b1e3e52690c42b1a414a8e32e92a2a36f142c8db52418a2a49024fac30713e9384e0708e129b130f0c6c44c818a0a3202911c50b244544263269108a54f197c35582e509b54636135918c86af03c41ab4ac784c22b1a6cac05f1b294a9638f86cd00de001c0fb51d180fe41d2675c23323a108d6675914e84671a24119823523ad474639686bb0ed2406c8e88342a34719248d14fdb8c923f6a145c28b0512036a951c4c50ce94a8608c914e89b7136c33b529f80ae0e2280ed01d229d311e2688c4698fb31f4335529d84e239d25c2c5c90ba62e1279ec0991e794a6e04380890a014a662549269094d4a5e92c8f7ea52b45f4949c64119414a46319863502214a3e18480870192032c60c91ee829f03840a7528d8cca12a2945c63f0c620b62944c4c7120516362c68642a50f11cc2465285834a0cd2932d26516ad4a0e151925286db19941b64c818a423202272c475235d086e35c821b09c94a06113833ca4fb1a0433e8b32a4eb19fc3408b229dc3022493a4e15834a0bf2707c68524f938067008f3f1c2a08ac7774e019c02089c1178e0e9c03)) (q (ReplayFast.packedGroup 6 0x99421c80630aea23aa609c0630aea1ba43bf91ea8bdb16c42f6489d84ca49ca171c573113a373c1368da1052a168c1718dd4913b15cc2bb8ce51bc909a66ca8394816b0da493480b5031b4e8c6e740b58896372424f92690ae601940068c15182240fc6ee80b50aea378c2be85810fde379413491d116ee372c6eb804d010e0be403c9261208502d681f8ddd085e37944648de280db416c694400d801a22746ae400d801a0eb405a8ddd0aea4f146ec806d1b9e035c1da8ddf1bc6308c24d85730b0237846f28dc9182609a45bb91d11bae06846e5400d816a3774006842d033e3782006c0b51bba063461c8dd7034206946e48d071bc200346ef91170dfa1d8c70d400d801a4eba61cd3cb1b9201b46e780b51bba15d41338b76801b02d46ee857500da373c9e7807f000600346e581a11b92375c62d8c38a79f378c9e28dd901ae4f3c6f293d18b02308a9e7c0b51bba15d40368dcf00c2063413490db0d9601c40028cff1b9115d60738574a79715cc9e28dd901ae308c6f153c59b9202d46ee842b00da373c9ce819b033a35746e58dd701ce152a9d7c1411ab902d605a93ce982710dc6098dd8816b02d40ce8dd6982710ec2198de51826376a8c6d3af1b9d02d605a8dc898270dc446440b580da373c15e818d025a01b46e782bd04ce063406a86fb02a6416c60982131ba602d46124c1380da373c15e8c0f86c637424ccc41308d51c760728575a73a3572181c0e525c901b69ce806c845b4e5c6eb41ab8b0e081a036cdc91aba06746eb819f1bc2066c6e580d500da08149e882b71bca1c7421d826b0df615d40a980e5231901b60ce8dd70336372c03680d701aa033c0648c0f182607440e58dcd1ba20c0c17690af0356245c4e281790e261c44345876f045a266485b824a80db01b444ecde3018630f2036c18d01aa35740368ccd040e082c6e693cb1ba20adc10a8de5010209946e98dc9278a30946ee889d01ce066c683910e80db37246f185831bca161c6ec84391aba01b46ae80c301aa08140e58dcd042a374c14a93c59aba375410a83591ba501b66ec8de50ae6063415b812d0dfa1dfc1cd839d00da004400a93c5221d4f4606a9189a312081a9e7d03f1ab94f2e6e682151bc64f2c6e953cd8dfa1dfc1cd518da31a374a8cec3d523394f2e06b80c301aa160c60b82950bee0c2c5f853c9839633e29e3c0811ba115d6082807f031a03542ba53c584ca374240ac2b7040907be0f78773000e20529e1c0e707814c3e2798d37261d4f0612c93bf81f2374a8f5c57323d504be07a826d025e37525bbc19500be0af400790db221e446400981fc801f00340078b7685bb095c136826f1b9e375c0e282bd05ba07f27f0cde501b203142178439087610d46ee8dd91bc2376c1d383a51fc2157c69b852108dd3f861d290170a423f828c4c5831bc5419e0e18261042207da62acc5500e532568339188913b3054608842b085a37645238de08e8309641138741113a32529dec1971b913dfe1398c15182200c408693bd0c863dfc330820ca77b00c41398589272e08329ddcdd5213e37329dcc3c71bc54ede24d8ddea76b0f1c2c3870f07554ece03280f501b514fe1d883b31bba14fc6ef53b18102098c86d53af84c237429d6c1f518aa01d267bc36f19ed4eae3008dd2a75303cc6978d5d2722085401f939ea74f0d246ea53a5877e01e29d1c5871bc54e863008ddca73f039c039539d827637529c8c3b1075e4e446ae539b832a37229ccc447261d4e5e1658dd4a72b0efc9a0511f8102447a1ebc3d71bc54e4e10782131bc637346ae860107ae37729c8cddf028305046ea473581d209a410983b10e691e36209878ca71f13dc80b538d833206446f084f71b9548069008dc8a717435c1cd53898c0237929c3c2eb19294e161de88c8963f19f458f4b3183b22aaa572cb5316620c54572538395c62d3c18a8b2ca703127424c8642948f127c250903488f711ec5714a3d94ae291c2598a3c99130c1c6444b3b9676258c08c8a7ea6ff49646504b1f8cfe1a0458f537da64a2fe29bdc02307554de637a90e30fd54dde02c838e9fdf037c7f75375809e0492992c0530ca24c929b9c05702494c961b59324a6e33f3c129536f8c9e0ba468a531980a64c629b6ccff1b2a4dae00a83949b5f3bf479382111b5d322618081a105f513be0d184ef20f5139e2398c8909cd4da6296927b01b54d9e0868162a6cb2b3458b831516794d8e4d7899b13b54d8632e84c10ce94d7e3408b04882f105c27692e8a6bb008401a838ca2af04648ab8ff6a22311d4888535b82323fda9acc28126ad22ee33f868111754d5e32391d8a6ab0224043927b0a061a8c31e85c2a4f71a1406680c90112021c93d5353810a1a5c34d8252a6a3177c75b4fc18bc23f02856c089215934f62ea8d3ca69f0a54449534d8d0247629a5d0d725894d261518d3e9ac7021c15183009ac31d1c8b64d5f9ac24d246af82271ac54d26114822b1b09215606680cb011221526f3c475097a12a26cbc0870fb9360e18382fe8fbb0c1417f431d8fba0c746f34d619ac2360c1178d96a68f00d401982aca66704742618142a007172c8014c658066120c63292dd09f54cae183826f2026068406d5317860e47d2933c30713ea479e12980ef014d459e43385be99db194446a8cec97a7301c5e98d4aa1d3) (q (ReplayFast.packedGroup 6 0x37640c68de50aee0b7400682b70ff2375216ecdc901fe09bc6e88dd7057a41b45d341f796ee375c6ea834922c106360aa8dd31b92065c2c680ff04e216449e38cfe828315dc9c9814082ab1c749e38dc90b1a065c0a9c0ff19fd05063be92d7073902d601581551ba60504012800d0e3a054c06d80031bb202d407bc42b1a5d02d605a8dd7005605546e98141004a00340a28033003e03dc15b912d067103de03f8dc9031e05546e9871d01ed02d60aa80b51ba505560c68de51b9201fc0018dd90b1a0094015800d04e216440a980db01fa3774215907482a706346f28dc9031e01fc0018dd900be1634213844908861ba46ed8ddd0efe0d949c88394816b050438e80b51b9e37242a580031bb20094015800d084e10ac69780da82831c740c68de5016a373c0a292911b92063c0018dd90b1a03fc00682771bae374415e82ed02a605040aa84370856137c6f08ddd22521204890418d816a373c6e4818f00fe000c6ec858d0aee10e418e82dd1ba61c741eb81f71aba0af40c68dd685bb0c740018dd9016a373c2bb8dc905ba374218ec0031bb202d46e785771b9203fc012802b001a0d7c2bf80dd0aea1c741ac80db1bba374c15e8441087a375c6ea8de11bb60d24530831c8aff000c6ec8439016a373c2bb8dc9031e01fc02f858d22a21ba482d877f0afe374c9c988168aff372405a8dcf03ee375415e8dd706be00343fc41f7800607dc6ec435f8006376421c80b51b9e15dc6e4818f00fe163407f82b7221e0d660018dd91b9203fc012802b001a03742ba80db1bba110421e8de118ae376a05ac031016a0d6438e88991ba50d660a280b506b200c4381814086b3000c6ec80310872379413a854f041902d601880b504e64e5c10240b5828a4a4401880b50aea1c746ee8dd30e3209b461282a706b20b6205ac5731bae378c2bf8583016a000c6ec8de503ef10e40a0cdc900fe063c07bc0ff0b1a443a05ac0031bb2379421c8dc9031e01fc02f858d01fe00cc01882b70e0e374c38e820522de1ba406c8dd1211a1dfc176815509be34dc8248ddb06ca0e72003c43f1bb9000e05a8d5d000615cc0038dc90b1a00cc012802b182a30440a08dcf057a375c07b80af032e063c6f08dcb089604340878c831ba2374c0e2821303ee42443638d9500e903de6e480070282373c6ea82bd1bae02d46ae80f7000615cc15b858d001a06341af8dd30ff30d2419b435f9b9202d46ae80030ae6163407f871d042622e4952418d84de374c6e8871d0426447a0a0d3a3000502d600183a50066007c05a8079018e402c2408141094d03de0c680f71bad06360018007056e372401882bd1b9e163c7f0820481ef06346ae842700060094015800d01ee036c13b8fe081ef4ee407b80b51bba10b46f0418d831a000c0038dc91bc6161c2c08dcf1bca0af4109842f1bae374c1af8ddc831b02c405c80030ae637242c680ff222e401c952818c87c33724012802b001a0f82001c0330ff20eac00183b91bb90f861f080fd1bae46f415e8dce80071fe46e4802500562d046f08003032a375c6418dd3181b18045f58de4800700cc6068d5d0aea000c2178de51ee34e146f14c0d80661fe41df83aa968315d401987f9075637240cb842d00064ee46ae400380661fe41d583ad1b92163407f911719fe401c00192bc8ff337242c680ff084e112c222843f1bc2376c6ee8197010615d467f40079b92163407f8007084e112c222843f1bc2376c6ee8197010615d48874007803e410c0038ddd0ff2433c6ae47f98ff2374c38e803320860eac2b9858d1ee2401c976818c8ff3001c6ee803320860eac012802b001a1fe407e83e3181a3f82003c03320860eac2b9858d0aea48346f0849b1bbe02d46ae90cb1ee20ed46e986fb200e2d0482d86cd1b9e01c400381fca19748346f0849b1bbe16347b886fb200e416c1da86cd23d6432c6e7520d8aea00cc82183ab0ae612046e4858d01fe30546088197085a443c03f800f1b96373c086858aa3d74b246f14b41806200343fc826d1681432e1098c39000e07d27b8cdc901fe04aa3fccdc900be163407f80331ee209b41378dcf1bae37440ca80810ff2436c2ba8ddd219646361e18de2a1970eac2b9909920db41b46944f71804a00ac006920c9b2b0eb43f78de2968336546f2858f040d1c1e136803110291c0e15b82088a9f0a9c7b8431b968208320a9c70702a645e43819119038a0af43f581f504fa0c6a1ebc71d0aee153c6e6860107ae377240bd0cb102d0d7e1af8dd48b230094015800d01ba15d406d84431bb9162e2c585910c85462601882068b1b463412b8031040a46342c68de504d608b22c6d18d04ae00c48c445898b121632896d1e91ee1410e1de8de296d3305460881d103a64e046ef8021259237940638445074217145b480791ab92da61da8b689c37168c6f14d95885e10e421a8ddd1bb2376c04483e2992b4ec46e847c9832a1f2464a8d078aea3054608807107620ed46ec8de31bbe219c9c047c9832a017c2ba80030012001401f81271b9a1bf485f8fcf0efe15cc3e48dd90b1e3794672c42f04d6436a62dd39b1bad30e610992c09827117c203855109be146a606c271225923ae47581991bae4e9c60648eb876215d421c806304ca020410e86e9200e1dfc60988eb0aee373c6d082b71b924dac5d348eb8102) (ReplayFast.packedGroup 6 0x37742ba8dd302aa01a4003805d001a436c88c8d29056e0e5c6f282710156036c0f283491b2d0e5e6e980071ba209841488ddd0aea4e746ae805d06be020486d91191a520b8c0aa8069001a0e5c6ed808901b609bc6eb82bd1b910e5e6e980071ba209841488ddd0aea4e746ae805d06be020437487650bd90d7e6ea8dd317f6316a171cdd1038a09849ce8d5d052237742ba8dd302aa017406c8427089611142268de11bb637949de808122a245e41af42919ba600346f18155087e0b8c6e782911ba207141e1846f016a049c6f28d89000e0a5414792cd04de08946eb83970e361c7c8718737113a1fac6ed8dcb052e37942be92bb1a364e3c26f87df1bc10e5e147939d1aba30548338d291b9a0adc11e8dd521820ba2171c26d0b0e423a148cde302aa10fc1e180b5052236220aacde305c605541cb83cb08d602d4148c41b05210e5e2fb8de302aa0b8c1cb8ddb0aff0f2c4cc43979bb205540938de508720b8c003836503520e5c3bb90e3051e08946e881c5113906a69ce8d5d075a0ecc237854d1bbd05566e88dd9000e37742c881551b9e15fc6e441558b223764003939d1aba37742c68ddb23e21ddc46082e31bc60034033886704da218c0aa91bd0b8a0c8c6f2808704ca16c43f08dcb0352053445f45918b1a376c6ec8ddd0b2217de8af8dce8b23001c9ce8d5d23e21ddc87181c504c206a40558de518b6227413791828b1b37646ee842b273a35741d88575000e01742c68dd1052a09bc6eb8c5b27164ec22c6c2e3001a02248de8dcf1bb2001c6e48dd10aff10ac9ce8d5d0aea01746ea83491bae316c15e93b1223234a21f1d15304a50b8e06c8fd51ba90a4660a8c1106a63752003cde3052202ac6f280071b9e15dc6ec85731846036414a4291800e373c2b98de305c6305c1488de501b215dc1eacc231bb10b8e6f183e305c60ef46ec42e3800e373c14483d51bba08942b98de30aee10ac1718de50afe37422c4d32d00e515fe6f08575273a357402e808104c207149d38dd7033217cc8a885a911210f8e2b985a51bc5078e10881c1007e4e7c0f187170d9d0f562b98de3001a049c6f285771bb210fc1f183c3005e0eaa003c5731bc609b46d080071bba30942d28e1b07aa40ba003c5731bc63744006857f1bca09b484780071bb24e746ae88eb05c637822bfc26d182e0a5418593710bbe17ca003c26d273a357419080068a9707e41f4c03f18a90f8681a820687af01e4387937a86bf0a44112889c86b337942248ddb089e37849c883650106018c2ba84271ba209649de908686430c842268de306732da40d543218642003484743219b4203f46ee831d9baa0adc16582c91b921f246eb42dd86d2378c30093851bc908b66f185811bc906366e481952401054e01f871d00e61b1c3958cd31ba1049e0938dd31bc63754221800d273a03ec6ae81530426373c0aac2750b06423a0a9c1f71bbe1c74221818d1ba21b1c39581551b9e09d40a941f781f6110c8ce418da73a3574221807507664f446ec4155801a42447de83630ae6372415e8dd704ee0d2c2fb85a9158d054e2c18ccd0bee37446e685a919a504be1b49384824f378c2218c15182203f413883cb08d602d46ea80fd184a0d4c2f08290816b11ac287846e80db40e46e5400f800600b400e802f0112376c6f184311bb216041e190b08007000c6ec80b51b96003c21b8431085637846ed8ddd09ee3f1a007c025005600340078de100da049c6f2844f01b634bc0018dd9025e373c9c8802b004a049c6f2800f1bc248ec6e98153273a35740c485731b92163402f806d02aa4f1c58e819517d6375a0a9c1271bca04bc6e7800f1bc20094015939d247635741098dd2824f01b40078de1024e374c6e4812f1b9e05542c680031bb215dc0fb4127800637640978dcf001e3784036802500564e741998d5d0e6a3772036c12f1b9e000c6ec8dc90b1a054c036818d1bca15dc5bb8dd704de374c6e893930c023ef46ee87230efe3eec689406d81b204bc6e7800f1bc2000c6ec8dc901fe02bc2ba871d1bba374c1f08271024e37946e886fb0aee01b20c6c12f1b9e37242c680ff04ee375c6e88195057a1de20a9c12f1b9e003c6f080b51b9637242c680ff09ee376c0418153031a379413b8dd7032a0c820c6c0b51b96003c6f084f71bb6137c0978dcf000637642bb83e90b6237420a9c0d9001e37846e480ff015e15d438e8ddd1ba60f8413881271bca374437a88c1031904be0978dd1010216341368dd30e3a37241398dd7032a054a0c6c0b51b96000c6ec84df09ee1f846ed412f801e378405a8dcb021e04346e4858d01fe00c460a8c1102aa04bc6f28589278e083415b910f032a3dfc6eb412f831a000c6ec8dc901fe00c40978d5d076246242b9839b0ef6401c10282b7213208b2097c031040a04bc9d5418d801e3784012802b066637720aac0250056003406e857501b611046ee400f8062003c6e7815504e620540078dcf02aa09cc6e481970b1a03fc0c693c7221d063601882dc82ab003c6e7803102aa063438e8dd304da0b761ac8573040d06366eb80ff1b9205545d390bf032e017c64a4155801e373c15b80030a3202d46e5810f006244e4104400f9b92003c15e831d1bad003e0aa8dd3000637640c68de50aee0b746e481970b1a03fc1ac800f221d0c760aa8dd30006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199423a865107060efc1de925908024ccc9299035006d109e2eb85cd17810f9e74e8ff087ab32648194397820e05921afc107033605921acc0ed009f013c053434b899616ba19cc5c304a61124382429183ba0a4415a43218d0246ea18ec5df060e094a171c64d1f850b7679c8f0d0422371a169c6171f690b4630a8611174a2a74167c9f903ba2eb4157429190e215ba116c47f074e12a2111c0550096050a0fecf771e8a0bb476341f58ba24a720f7c08900ce09d45bf41e58112111c738400f801e385c70182271c2107467ca85be831b178423541558ba2155c30287e70ad5054e2618cae829b1d248ee414183ba27ea093c5df0b8503de1be80370ace02e61fa8c1c8157192c7dc406d8bc2215a009c2771d95003e0078f4104563bca007c22f04523b8a003c0531dc100162f985fb0892170a001c003000e4f046e84003800600146ec8127085e10a46f28ddb06e23dc2006c21320d1001607b80068007003c0098dcf00064e5c003939d1aba41046e68215277d000e00281410d8e1cac00780131b9e01b46e980071a5e003416882d3000637346e8800719a616a43008cef1bc9000e00380c1017e000c60a8c1101710036003800502821b1c395800f0026373c0368dd301ba03149ce8d5d001a37449dd81c30e8100160098dcf278e372400380dd273a357402e90a3000a00fc8878dcd056e054a009c00f00260d2c6ea401380da374c009800f1b92001c9ce8d5d278e02ac0cb8de11a5e05043639091029a376439a8de518de0adc607414d800e372469781971bc2003c300822d181905060038dc91a5e065c6f080dd273a357403a9391076a4edc6ec40ab80da374c6e4939d224a3572036c0f9000d004e003939d1aba084c9df400f9b92001c06e80c7273a357402e8dd7032a004c6e980fd1bba01b46e782bd001e378a036c0131ba601b46eb939d1aba454c6e6803f000e372407e8ddd032a037402e871903a237449d886cb1a0d004e036939d1aba004c10a8213015637340e58dce8027001c06e939d1aba01746e48dd7032a4f1c86d9119217e05346e782bd0282004c84c414d80da4e746ae814d007e37340a9c1cb000e0314102414d9b92375c0ca939d1aba017400380dd278e428a0a0c2bd03e902ae00380c5273a357410982051b9d01b66eb806d1b9e4f1c05581279a5e001a055cdc9032a4e746ae805d000e03743b986c7018e030405f8003182a30440558dd31baa0b2416780b91b9a4ea48f58dd88173072c67b40aba73a0c746ae406d856e37246eb8195000e0374063939d1aba017478382131bc6374c07e8ddd001f4f1c3b990db221e1b1c88c8005002601c40fe83b10ae60f52003c00f1bba02e46ec82dd000d003e09380b91bb21e0c0a08ddb1bca02e46ec843f001a054c0aa8dd10b6202ac6e781c5001e001c12d939d1aba084c0018fbd0e36438c460822305d611ac20383e709be053403641558282376c041815501721e0c6ec4155801e001c0558dcf04b64e746ae82130e3a01740f74153817246346ec41418172376421f857f1bc5003e05c8dd9028237740078fca828305046f080070156373c12d871d273a3574109818d1bae02e46ec8069085e10a46f28ddb01122fa2007c00d01723764034800f1bca10d46ed8fe12189003e0a08de1000e02ac6e7825b0e3a4e746ae8213031a375c05c8dd900d2003c5f44141800e02ac6e7825b0e3a4e746ae8213031a375c05c8dd900d20034216843b086637746f28ddb04ee431205cc153017205020a9d39d1aba001c0558dcf0426096c0a98ddd02aa1c7435983b31bbe04fc6ea41a9887a15fa0aac577024e37920a0c0070156373c12d871d02aa379421c814082ab054c0938ddc82a737440558dcf273a3574003821304b610ac38e83b10d6615cc39a8de502a6375c0aa8dc9032e2fac6f041558156373c040842b273a35741d8800704b6084c38e805d1639054e0558dcf010210ac9ce8d5d0762001c12d82130e3a01749cd8b1c8157001c05582751bca4e840a983cb1bc5054e6f180ab1ba209d46f28007182a30440a98dd90b0e107c14b83751bb617142d881551aea0db463c8dd482ab374413d939d1aba3734125821502a9054e0558dd1010209cc6eb82751bca095c003871d273a357402e843902a6376c3c6836b08263f142d4838b271a01648a88dcd22f2334a0a9c0ab1ba209d46f285b101b2001c9ce8d5d03ca4f246e681a902a507969ce8d5d042a4f246e64155844e2692055c067000e1c749ce8d5d00ba00340558ddd218a376c04181e51bb205542188365042a049c6e68dd51bca333484f825f0ae6375c6e481950d7907960558ddd00ce003421f80db005e378c2c383c3083d05560558ddd00ce001c9ce8d5d001a05546f0844101b637440938de50b6207941d681531b9a3334856884883cb11049ce8d5d08de14fc41e41558156377400381271bca4ef412f83650862020c38e939d1aba017486d90d7073a097c38e939d1aba017463486c70ae633349728dcc8157378c00380ab0b064e22055c0ab1bb2001c13d800d27560d6484740ab8b0e0ce42c3800d089a423a003d39d1aba374c6f18155052237740038dcf04da161c1904007852237746e9815500d200341718007085e10a46f28ddb04e2022406d400786be0b8c6e8826101024e746ae8dd50522) (ReplayFast.packedGroup 6 0x14640a282b902c6264c5dc8ab3166a193434088610e6212bc3888cc123ca2e6a539c4c3198125be23e84a7099625ba51ec99315662cd45cd835d8d020d724b7c47d060e129c2578163147a19bc3fa8a73095e0ae4183830f12de2c9c2618c3692df058c4b74a738c8e41345374a3d860e0ae40b18ab3095e19345dc8b3516da1a047d5496f8d02206a3ead29d13a91316504828316ad118e18a894e85730ae41f8c65d08fa148426284a685730c1c18782b902c60c2c1f88a6f06160c1c187816305720fc434d86a708c62c5c1f8895b0e3b1c7408c879b8c361864158471d8c9a122e398879b22ad0fc634d86a708c60fc4340848b152e192c387d22d2699122e5398a7914ea192c39087a3091629c45208a7b0e1e29f2245d2f30f761154258853887e30fc4231c65d08fa2cdc9b084c118b60f9c3348445074a308a1f8c6810b5e0fc49a28e7687e30a74326868126b61a2c7fb87710eca4d9419f42b98d361f541858307061e058c26682b885b318fc16c43ed9ee63d3c3008f7885730ae41f686a707e2197423e86a10d261a6c252852b12de46541f884a508c614642458a8115461c74543924313691c7632489b90e3a29ba4b7d3671819122e326927d12de122c51e44a588fa129251eca0317662f045b382830b19122e245899112b64d1414e90c6891749f42458a3d176e27ec5c881dd236128f632690250dd2116c4f1496f93c21ba45a7448b8c9a04643988ff70f36188414e848b160a12c4593435d8232401215cc3ed0cba1a6c5208d070571058e34d8c690b5e25bc290830f157e174c0b18cb91711058e185830f12de235c3508307061e2afc634896f0a4214ac51e866508fa1a9c94d86a5181e46541fa936702c60d740188025013617045f48f9505bd28f651e8c0e9a2726445db91651731341e23e8c23079e12a2677c665228212a251ec47d0abe46549b38a3c997325c45474c99982a2aaa64ac5cb170d321659e8e4f15012dbe5518e4f172125c65be897122ca2dca1b3c28308b60d9a4b7cc69061e1a9c55f85d312dd2a2e35086930b160b7a4b7c47d09f645f426684af190a0fd42e88b8112de2dbc7278a8a990b131c607c5d10b92303a63fc9cf0b96274263cd01d23c930de4ad8b1722ca2cd2252c4a509f5118e1f88c370a42154c23184a498d32afc2e9830f060e0c2c2e885c917062d3c23e8b95131a2cb45558ae3178204648ca910d028a1d1488392b8957f11f4353830f060e319455f8b3707ce0fd42e885c917812afe34986a10d4e0c1c1878c6506fe0fc455f8bfb88fa054c62b8b1d07ce266414b4abf86160ba463286a706160c1c18785d318d20fd4198837f044a130c0a98bfb0826044c20c8c792706172c5588b6b176e2f248e784b71af232e455f4c799eea3dcc70c81311b4a0ed47f74c6988fa4c340a94c658ba617445c14c5b8cba12a2133c26704c63c3a62bc47d2536130c0a98bfb17de315643990dc986b318c12544a588fa12925bbc2c706610c7e5bb831e982f393c4a84c15972a45ac4c64c1190e64362607c98915622ec45df9165172530363f784a897f730d46404b2b94da2c4c592895722ca2caa0b4c10d02d12fbe08e8123006d1f862ea92248d6b143435a471581f61c523c1c50f0f051c5e38b87e0869719841a54bad8ca244421f8c3f118c92e9e18392fa96ff02049844b778a0a40da186c30d1e79053e0c8814e8437422c10d4b69810a484a5afc0df25c12d0601d92f8963b130c9824adb84de41fa20ac43d08290d662838c84830b06141ac435f82f60d7a563c07d25b518be341862f0c6e17cc2cc844d0d0a405c8ef803881e303c499144e58ca21392550c37123411866325861894c3172c6a34a3d8d0a41ca4ccc2a5238523ae1ad8090917f4c040f348b981da318a44cc3b916bd224623a902325660592405c0ed1015015602a902c90cf09b473a486380a60dac20c838a869f10f44cc4345868a0d3c354485789ee3fca424c6331ac920f63fb8799154219aa40bc2730415205633787f50f8e1fdc32385749013191c2b5c7210e5a1e8c3fa866b0c2215aa30ec4b30c391fe626086688fc31f8404f47e789aa48fa3f0c5e11f7d1f7e0a58ada8f9334ec335478389b23f9a35ac4d10d691df62f08c7e8e2b110c00946b588ea36da2adc4c70955123e2cf91e0863f4bd42358552853f046424741e1a2ee41343fa4115975e052c4c94061978e17945e44043841e0704030822f008601f438d855b21de1c5435a831f1c26078414f85d3022a3fda3bcc66109511d9659e811912c91d262e889608477023c7d8823a8e83193c32e8d8b0c8515362a688088e6b11dc25e8521186e0dac252471fa68e0dca1f0d18b1aad0b6616c82db04e60f8238ec28326990b9e32e82e68e1f155c421466988ea32bc02b838b06d212a22fbc6690bee1c3c5274719a0520b0a387c4af0e1e1ab635690588e1f0a3c4d4870f14251c5e2ee8fbe8e1f077438381e719251c1e0ee8ffc8e071f948e946698cd217da374c1dd0bd919a633486bd850626a2359c47d193519a63ed8a2a8bef14bc51e45ed8c9a35aa2e6c0b90c7a46522d7c2e5099a3f8a15eced51dea0af473d4591853a43822c6c67d1d1515fe0298bee89131224334432f833a06f4062832e8aeb1aec30b856a8adf12c4326845b0a7f17442a44439873e)) (q (ReplayFast.packedGroup 6 0x98c0a3414980b223520a3d07b15de254445788b114ca2bc408c80db1c6635c47178e6109ce095c0a481471a3d045634d81ad0662131c35385530a3241ec08a8afd158229bc59a895b05363c5432b8d7902260ae208ac4c7029e0c0c18a8f15022a3b22181c4c715ae298c4a7814b1d923b0c24481330573046441a9364829f131c0a78133106a098e5a28a81167a1d9415c414f9d863dd4231814b168904b61838163061e06b483d84c7029e3b0c096830715b6053c263830702c60c3c0d6907b025a3aec764826304862b1c6fb80fd0616235c099813b1a623b3c7198e7309563fac62f8d7f263a017c1d180df217e0c0c76641ef824a050a096c30702c60c3c0d6907b098e053c1ad8ebd1d8604b412e825b1d920b2c759412d860e058c18781ad20f6131c0a781ef060e058c18781ad20f6131c0a7835b1ce60adc75e830b01ca04b476482cb1d66084c83488d7032e3b3a096c30702c60c3c0d6907b098e053c1ad8e7300be0adc1858195025a06e446b90bf1a623b3c2558feb07463b3475d843327610d6e263830702c60c3c0d6907b029e3af418583311d92097476181b911ae04cc09d8d311d9e12ac7f58c5f1c6639cc6bf83a30122017c0728ecd217e020c181c43321b507be09d8d7e829f0f7c0a7869b098e1a9c2a281ad1a624bd42978163061608942558feb07460c0c121823d052a095c1ad903f03dd0d6e3c18f8e83df051462f835b1046070c0f7824f1d4a37a46bb80df087507be37a86fd21c61d8c3f581ef1f250f7e0a7869b098e1a9c2a281ad1a624bd42978163061612ac7f583a3184e0c0e7b58f6506063a320a7c69b098e1a9c2a281ad1a624bd4430852f02c60c1c185814f09563fac1ef83a31f423a840c9824f0dfa1d8c19a827717c214721efc35b07be3a940c9843303de1cdc5bf87b287bf34c41ad82590d4a3fac1ed85c302c60c3c112818f049e1bd437e900721c61d8c0f7851b07be2dfc6e1813b1f150f7e21a83df1f4e088438a814b1051146e12786f5211a063c08281510a3610d47d38715003a00ac46e8879024a0464733451b84b2474407080f11c550d6e7a58e870607064c1ad414f898e15142978163061e08940a792c3048e146c0c8878310460c0c7a5835b1d0d208e7858e7f06b7138c219835b049d0c0e0e187eb0e5e1b2c85f8303049e1ece6bb813b1d251e0e7a38f051d42070c9bc824e8a373e4c7c7819309c610cc28d87b3217e093c74b414f8d36131c3538545035a34c497a852f02c6053c7c981931d2e12ac7f5824f07461bf47c7876303df138c219851a829f1a6c26386a70a8a06b497a81ef01c2053c3c18e9304ba47442198f8a8f07131c0a781631f8a3e0a1d1c69b0d4a1e0a0a7c0e104ba064413d869b098e1a9c2a281ad1a624bd429781630d4a04cc09d84ab1fd6053c1d1843b10461e0e86283710aa2405c3c185bf0be2107a411d2771d4236ec4118f3087473a946e188b71e69053e070825d032209ec12581cb2552346c1d1843b1cce3d2c0b7814e887701fc271843305ae474402e8d7687473a845f091d083df09747158e1f026604ec0018de91ace093c072900723a21b34219843b074638a471681ef1c11118e2318964931f199484b937e90c31a6c2a286b48f77037c5ec470988ea2eb42be87788177102421480ba891305cc386870920361e9c713435d8afa308a190c4751f990ae6838907882c7058c263869b0d4e058c290847d1b6d058e185816306422a020b1c6a706160c1c23e816305720d7433284890f7621844c7832186ba199418583070d4e058c15c865309121eec1908ac10536054c089912686431a0414e8a7d0641263e93f8a6e90c3191c198898f10c22a024c7ca3d15fa263c5614a3d8c8e0cc4430498f8d022d22430c8111a0a04cc0a947bb95662d5c59a8ae90c9a2afa362c11302a512261858307061e058c15c835d0cc219942448aa3130a2c9c5c88ab90d024d6a244ca3d1dba12243408c3714dd122624489651502321c59e44898d8a2044259936486bb0ae4183830f02c611f4353848909fa14644308a3d1dba11f41ae8aa314de2a5c340921c86bb1eec4c28b2706ba2e423ddcc370d02263c39687bb0fea321c29a91fd069645dc5cb498f92b625dc34084b31fbe45ca430c30b060e0c3c0b182b90d4e12247f8847d09fa218435086930986054c08e81231822044c770898f1fea2a2c540909515f92a2e18783071516250484a895a9517191c1838a8b14de298c55fc681062a2042545c30b061e471c0bc808b0f96092a430c51917722acc59a864d053a1a044308a7d895e45a4660498f998211f4353805706d64a6c3508e0f0d26315c5fd856706fe33ba4b7c11111b51cc681a880089130c3c183896f179e0ae42448a6f164e29cc61b448994fa0c1c187896f179e051418581630d0212244b28a810e6212bc2618c848e63259432387310e2233048f28b3c8913058c53e8647060e0c3c340872d0f7625bc5e7851909122a8c29a84af0966330454b448994fa05140b1898f095e130c3408e7703ae191c35d87990e5a1fd41878abf091225da4c7c68102c60c1c1878a7d1cee075c3238805220e0514468831312de14ac9b38bcf08fa12a46608abf130a118c4bb84b31516263a55fc6470e621c440ba9357150f022c13d824a94fb0c3c183896f179e) (q (ReplayFast.packedGroup 6 0x109420f8243006e07fc13c4247835a0c3c18582030a4a036c1a08edd11ae0c1c28c814f0cca058c35386a5094611449448641090211fc08a8d372092146c1658823084a107c12390bb006d146e76e83070406146400684af02c620a41ad4115920e0452251c307040606b4187830b0a4a036c1a0814f027604cc0b1907b001a12bc352849f0a3618fc1ba8111094609242a885c1120e04b2251cedd06160c3c46b85190cca058c18386a10d26128c35f8829883e208e5918b171666349c58746bf8c7e199401b91af1fea074c63f82df15b6168c425451b8406127c1ef833f0ed606b4187830b0a4a036c1a088d70cca003425781630d421a4c9288643054a208c1c0851b0d7d0e0633282c706e20a5c1c0925890471a84101849f0d26199432183df067e1dac1878163035a0c2c29280db0682235c1d392590a36098c2f892ba8a370c3c18386a50b86107c5c28b17060620f220fc6a70d4a02842124203835a199400684af0d4e1a84349869b0aa64bd469892d11fd612ac21f80db06da080c16f827707720eac2d391c48407080c1dc841e829f199400684af061e0c1c18586a10d2606b40dc851b03de1c5432092d1095214940a7804781b6011c0a141ef8036009403281ee8e2b328462192528a37199423a92fd106a437408e855511b60b621efc69306160c1c1ef87150a361ecc1878163106a044c57e82b10e9a1c444b2903316891ece14c829b053a370455a45559b82147492c451b8aaa0f7c38a830b060e0c3c0b1851b24ea20d4089864d0f660a748a78ff70e9a208c38890330e91208e5a1880f85a2449a3d9caf51fae2bda3b1d269120515561ef85550e2a0c2c1838163106a157c93a81130ec62bd45a5829d0f0717247fb47638c9a3eda38ac30b150114761b48b1c8a3720d4244c13310b910ee59c870713ad0f7e1858b3d06160c1c1878163001a0f7c5a284af0d4e1a6c2a98d3125ea1a8434986a5035a10ec32e92a30b5e12ac9688feb07860dcc1d188c90b7a12244b284e715ea2be455a9003138912263258ab1023e29ea21dc30b060e0c3c0b1800d168a0894244843b0a363f9453f8b3b20661c3480d92a08a3712d45758a7109cf052c08c8c78891300341ef84af08c71a6c3538553077212aa21dc963096a25721efc51902c60c3c183830b07bd10ce33382e887bf259457e8a81168a1d941aec14b09110d6e33286a10d264a2425492510c8211fc40081ff006d098e9cc901708a1092631e863f2512157c2b3811107560e0401b412d8b86170431f811584ea2002006c30f060e0c2c353869b044a131c0d6812d0aa614940dc81150b5e051c006824904c63f945328341182e2bba1a0c0cb25fa20d458e813306d20d6a131c30b060e0c3c0b184c7035a04b434d86a70aa6149408a8147001a41ec2198262858f154493784a88493233c06d41478cca019c03480d109520cd41a0400d835a1a6c35384c7025a154c29281b9022a0c2c1838163061e41ec0a384330b5e003406d891111d2223c727882e801b131c0d6812d0d4e1a6c2a98525022a16bc0a3830b060e058c187907b0866053c1ef8249093e10ec76e92750d4a003413d824315b609c4400863f0686346c2df876b0ee23fb43fb868b0cde2e12006c257098e04ec0d6907b056e0b1c483835d0632139c00682ed1c8a3a1c6ce8f4908c63c42006ce731afe3acc6b6800c89cf3af41768f3e86bb3b247c88e571d2e3d746d984631e550b1e34d86a7098e154c24f813b0cca0adc29286a10d2609e4163864306ba371479b8ed11d4e39a47d28f6d08c7039c01e8213101d10ee0b18307061e41ec3508693059209cc2c5843a849304540a3869b0b5e1994263830702c60c3c0d6907b095219041248801040610ee2d18f4c8493045433284c7095211fc35086932512494406581470d4e1a6c09685af0aa6149418386a506262b6c13982770b7e4c3c855833f0ed21dac3e387470fee10ec01b90bb03ae09243808fed1a1247dc5548ce3155910ee02c805304950f7e0d6869b0d4e131c09685530a4a06e408a830b060e058c187907b0866053c33281430876011c254929304e62122023c04700460e7c03c4047860e0f7c1118077008e49a410182d515b6092a21dc6650372131c19a80db25260b540178451276a3d32219c665098e4bf441a90dd163a04cc1b483df066a0b549648f4c828f045434d84c70d4e04b40dc85530a4a06b4183830b028e04cc915814f25fa2c741b483df118a036a1efc0cb06b749644c7414f86160c1c099922b061e053c56d833504e6494c15393751a46092a0a7c133061e1a84349928b05aa494409293751a460074433824a828f058c18384c7025a0c3c0d6907b061620d41818e331c5e398403f818f049e42fc803814715b60cd4725825704ee03a48e8842f1cd5051e717805f1cae051c6b8813b1ca5051e0738d2119ca396c735812f1cd1045626386a70d3604b40dc85530a4a14641838163061e06b483d830b0d421a4c198811525462174099813b106a051c0a783031c6635c472b8e2f1cc201fc0c8805d01ce093c85f900719ca348473593d11cb50c0e537895b02322c5a0a7c14f05720c547648f911d2e36cc12780e7007a401c3668d2100e23e341d6849f06d21fbc68e838c8573298c4a781191599053e7198e5708c60c540a58ad6828f) (ReplayFast.packedGroup 6 0x98c15087f505e215544378a5c85e321ec47a88db22ee2a7a150c7570f524b7c1788a5d0c4241848be426390f623d41898315049229720bac163153a0c2c05d8175022d092609184750cca2c742aa83690c7e1cc45f741758d02191c81983d50e1a1c4c38887990f861dbc0ba8a81067e0d0c18a8263152e32345314175896641e208bc30f128102ee1ad800d054202ec8cc8aa281770d6c00682a1061e02ec5b7893881770a840b18a9d06160a84540824905420d6c54b830f044a25044448117029619bc84987f50ffa1ffc18b83190e161ea43db877102ea31ac29c834301c202ea1bad259006e159c6e0435b8d4e1b1218dc01d25d50a8608986a702a60a84187830b0ec90a8612481130c8e058c353831b198a0a8408c835b0572052c5c5929d13d10d762e88aca86b70a84089831b0d4e331408c835b0ba227aa1adc1630226092418d86a7198a0a8408c835b0ba22e2a1adc00d061e1a941ad81dd19310d6e26587010e9e1ffc1ad86130cd50d6e38087450f4e052c79784e909d614641ed85ad1fd6170c68942a18226003418786a7054212bc6578985096625da150c30f02c625fc089830f0d4e054c15089768637058c187831b06b60464150897e86b71a9c0898153061e25dc0b186a70226054c5c7831b0492052c14e866f20421fd43ff81d70e161dc40ba8a8706850c6e333800d0d4e044c0a991fc8593038c05d42c7a3520cfa15cc681269a39dc345827b03ae1c4c125808b02e909e630185388493044c3538153060e29bc183830f04f2058c124811912a60a86239900e84930c1c18786a70616092413c830713921b9487642798d4e0c2c183830f0492058c0068113095e32bc13c8b110cfe2724150828326ad0a86183830f001a09e408986a7095e32bc2e88b1284f312cc4aa811914d5098e28c86030a6d0926089895114ca04640a98aee848740ac96f420388920ff20a3c657028d06ae1bf82428223052c0fe400d801a058c187830702222b0456b894f14c6052c0d581fda29e45fc3a641ab822620d415c411187be058c18781ab062a04444a08a9d1372052c3b392de82230a84088892b13f2052c95c875920360ac49508113106a27ba088c31502220a0c9a28bca82230c54088876922a9044615087470eae0ac496f8113029620d408841ab82c60c1c93a8a6f165a19344ea81dd22da406c10186ba829f0a0c4df41478542449a096c0650285011e042824a801b053c332800d095e14bc0b1830f060e0c2c34d81ad20f6011c243883521ba1ad458e83690a4a04b470383ab075a0dfc1df8341037204cc25c804f066a036c16a879f0e6600b484e86cd028e37e45af8d80828f0c6c74d82ed1d1104b60238b1d001a12bc1b48835023a199486e92fd08ea0c1c0b1830f035a41ec0a7830b0d421a4c4cc803701960cd409982d5035607f208ac283125102ae19a9294808f053c340830f008e250449587071319011e0a78163008e04440a5869b0b5e1a0400684af022a2acc54b84b51512118c28c80ab0ba22aaa08ac163008e0c2c183800d095e06b40a3869b0b5e3b740a7868107be1a9c352811913de0a0c08a855325ea12ac7f58453074633442e185c9173104561ef8047023227bc141869b0b5e2e6c474814f02c604440a5830b060e003425781ad028e044c3408525037243b49ab87690b921d5c5cc88d1062604b2088cb8f02322a72023c30702c60c3c0d6907b0616011c24082a7022204cc38a404786b60c2c183800d095e06b416481470d3616bc29285191dba058c187907b029e1a041ef88d703720d7406d804704c604541248279153a11cc0a587df1c6217fc71a404785920c3c0b1814f0d3616bc1ae81b906160c1c00684af035a051c29286810cca1a9432082990c7e12a40238b77025a405c16389410f062642163cedd058d011e332800d095e190425481ad0a4a06e41858307028e011a1aec82f11d223c4273888e86b70c3c9b942c982c60c3c0d6869b0b5e053c1ef800d095e1a9c352855325ea34c42558feb07463b7413182c784f21a0454e85c3154e0f5213cc29d05621d343889033101e2eba131c9411f3a08d2124ca9706ba2e3a0a7c69b0b5e053a123c70712ad053e18388c5035a003425783070616051c0dc814e848717442e98b0884071744596414f8616080c18788d7060e0f7c0b192750a4a14640d6907b029e199406d813306823b7412388110d160c4c3b88343025a098c124863d0c7e4a241ba81110485092613d8313029e06b4101852501b6003425786a10d260924011836d06b60b2435f827884931a843499251060e058c76e8203035a149406d85190487208c183830b083e090c92c8114825b0c3c18580db060e058c83d8665001a12bc352812c848f053c0d6830f061604cc101852501b60c1c0b1907b0cca003425786a5048e0c4c251812d825a0b1c1f982490b7e17c408a864107021142251c247062606b4187830b0406149406d83411dba053c09988d7060e14640b1907b0cca098c414851b0c7a18fc94483750222128a414c163040619940d6830f0616098c29280db11ae0c1c08a864108a21afc92c841f1a111afe1d385f28a371a84349925102c6080c33281ad061e0c2c13182470626149406d834111ae146400684af0a36008c1b4835a8a373b7406d83070947208c121c6a70d4a)))) (q (q (ReplayFast.packedGroup 6 0x1a84183811102d207f40b1831705e507f60fe9360862f1a6c18b85af135626c44d6814b04850c5e34d85af062e19fc3408a6883fb13342d7865d08ea316c0fe924d06310c5e141835b23ae0c5c14183430ed61d4c52f92b115490d6e1418a6706861da497985d114d90c661de9268862f19242e8904c85e70c1c1878933022224f40b4869b12260a0c2d78931062a306c9584263862a42f495841fd8cba11d426084a6823f192408f416981762aca088c0bb02d204445594173834641ea088c0bb02d20c1c59a80bb02c605a45d78173022202ec0b4817302320d6c5cd41ab8ba22e520b4c26302d205cc0d5867f06161a9c0fe81110226046459b843a83fb06ac0b98263029605a40fe86a702262cdc0b48173023206ac131814b0c9a1a6c2d782b904860d72131c16903560034183830b0d36098c18b83190cfe0bca18cc67f1482193418c8fab06ce17444e74319938e1c1c581431795e619fc5208aeb08b6193429f8af484c705a40d5867f060e0c2c1318af50e0e2712131c169035619fc006830704c60bce4e687071649098e34d81690356290418386930cfe2754257864d050643b48ec876f0ba217243db8b03165212c422d855f162614dc5d6851925a105a60d5867f060e0c2c0b48a65135a29b414186490ba247620b4c1ab02e6052c34d8a41061605a453882430b5e29620b4c1ab02e600340b1830f060e0c2c0b48a7b06160c1c1878163001a05cc34d81ab029605a412185af14bd05a60a5867f0d261a6c0b482630c92174438742638cc212bc33a864914f212c42e8845b14ea413434586bb19a211d462d87090f021d743dc8393053215c41db873f05e505a6540814b0d36198435386a10d26098c18b847509822cdc62d93610dfe1c24630858702d23ab47598211026e35fa18bc6490cfe0c5c548847321e90c5e1b3826382961a6c12185af1355090e18a82428357058c183830b03562bc453b89d90d021c1c59f41ab8d3605cc0068163060e1a9c0d58a410b5e098c58c8acf13e22e7418a831684c7098c58d89f315a20a0c7b182350d8a2e2a131c64d0ba2098c4e592431601098e340934d1022053e18a814e83571a6c53486810b5e296c18a8a9b0ba2192440841738616058c187817312be24dc05d897d060e254c34d891f0b5e251c18a831712f105ce05d800d061e1a6c0d581730b5e260a0b9c69b060e0c3c05d81ab063219fc0b98a4112b2262c2e8933f1ced05ce185830f017605cc0d5881d074620ac4b5826312ea3a7c1b3892887471a6c2d781aa84c71a9c350869304c50c662d7893e83570c2c183830f001a05cc0d589551272252418a892113020c5e141885883570c2c183830f02e619fc0d5893312620c54489893b050617444d941ab86160c1c18780bb02e606ac4ac894d062a193433f81151f860a862e8898a83571a6c353830b060e0c3c0b9867f148206ac48b829d054106ae33f830f060e091c0d582d18e0e252a150c91b124617442b78ff70e7624720d5c3150c9a0c3c0d589690506116c19e858d0eda262495d86c30c1506ae33f870682e719fc49a814792321d243748960822f2c740d58c8c8177051c08b8173053a1a0405d800d02c61a948a787450f4e441c1508317224e184c32a82d102963fdc63984eb07b616b45db8bf317690c5e8a7874f0ffe19b2150c00d061e261408b80bb02e6453c3a787ff0cda051e08b8173053a1a0405d800d02c60c3c35386a10d26051c1508319062e33141bf8ff707460e0441285d710410e8e4a285d712950e0625f8c5506fe0dec1c1811d06ea342218bc475103a207c18b89428633453c3a68711053a1a048198ff70ba22e92150c117017605cc8a7874d0e220a840b1838120660c621c0c0bb022e0a84187915902e60a743408ff70ba225ca18cd159171d0c5e58e8c8d04920da44cc9268854300345d985d1022e05cc05d909482e70c1c006817302c62c6433f82a116490bc63238fd88543174440442798c8e122a0bac6571f3105ce18381730176045c187800d04f205d42598667139207d4595427982e60c1c08b80bb0616456457741ab86d249a20b9c163060e045c05d830b0d4e1a84349817315e219fc0d582791cba2ad213cc163060e02ec08b86930d421a9c185817315e219fc0d58ef7116222bc13c8af70caa35e43d982490ace2bd42e58af884f31a4c35086a706160c1c0b988b1115e098e23a89990493054c58e836917dd06ae45888af08ea12bc25b8caf15d60dfc1bd8aed15ea2fbc2eb914b16922bdc4cc8ab482e70c1c187895b022e02ec0b9817582ea0d0c85987690c2a43420bacef70cde1ff43db827882e7058c1838117096e05cc45d88b303560dfc13d88b5117a175c9ab4173822e02ec0ba827b06861da43b5874702e505d625784b7001a315408b80bb02ea0cfc3b4870b0e8e05e415a808b03ae092a0d5c163060e021445d88b304960dfc0eb88b5117a175c2f64175862611d43538caf02c60c1c08b80bb06161a84349824902ea05e404582630cc249d458281ab27062d2440c8abc84c7047418386a10d26493402a824a83570c1c0d541758e1a406c0b9c7f71e01045e1838a6f022e00340b180bb02ea098c54c8a9108e6052c246879d0e2605ca131c117001a058c0ba8a99029621ec1858a7911ea1a9c350869308ea054c08e84c30246) (ReplayFast.packedGroup 6 0x45dc3ff8771220a006c033833d0626009416f402991fa232c4278283109e04b400d802905ca232c060888503ba0cf43b480cf8f8e1d1c30f8dbe8183213c2e8929d111500a600d910500ce0c4c33180258c82136200dd105025a04cc00d813f0271006e012801b1156232c06780c1037a14bc096813f10820a0c1a1876b0fee21bc47180d100522382068c59f01a501a618780688037006c0d9802680d3028c032c5e104a9009e4398069099643646da40258b1a06cc86a401b8866121c45588cb019e030418b890d09ba06f4297802900360a0c149401b890e006c012812500ce0194013884f03e635a410a81eb1c6d00a600d8025024a034406082950052232c03384bb1c7a07cc7b088328977019c032829303e63a046c68f17020200f425d879f0e66427436691170b7702bc038431791560c5c2c644d797aa2d7a18bc8cb019e03040de84d7104e211c18b88828b5b175c30e458d85d204b2219c4330259136603481ef89964a32096c4d90b5a16340f7910500d2019c265812d022621dc43984a9109205d444d45ada20a033c06084d3025a04840de44d980d216b458e858d0b5a16ec88284d9025a044c26c806906fe379c88a8653224e0a6c4508897229622922ddd10509b20dfc88a887d10ea452c441458d8b1a24322d6d10509b216b20f7d1050996121c69881ef036630422d6c1b303dd1636033858d10924adc8d2922a8b1b034406082951196033c03383371156213c1418dfc81a7034c068806900ce196c620458b8aae1e922b8c0570ff515be18082ff0c7e0a8c0d2880d255515563248fd68aa701847cb453f8c7e18d431d86410b3248c42fa453788b6116457f45239dca19cc777451b8c320ac430d86211985140e32f87e689e715743f1860689e3102415d4049809201e2276c5b11ea513ae0438ed684d3125c348858a80234db4008826889d301f40418df289cf13cc223926e89474f3488b448d920244d4485448b880e0ffa242c4290812117c36e809486db0db494b446f80fe1fc221dc4850875118e1a5847f210910ee2418036884318f44b7441f934e0a044ef43df984a036407e43d78cfe3f5a1eac42118c50ede093844925550eae02881ea87471a0459a4381838a098410f43678bbe159c2df435d860e21a21adc3c7276a161c01a83d7018a081a1a8c1a105f24d9a0c4c3b103110cd606180d708dd0c6676f8dff04523bb2179c5571b7d0b462b2856717dd0b1e3288c0285730c1417d42738ec63faa131c9fb01d62eca123c65d0b45090e51a89b901d7076c85240a988fa129a007c14519020514054824301e606740de83510b9a03ac13b827304de04f409d82470d46177c15c8fe324ba168c0f392f7001e26a2123c277027a1a1413185bf0b8213b42788631094d090e079819d00ca090c12380db011249ec9aa86a31d6e2fac2e0424787ee091c28085030d46113c2e0424787ee019431e82470d46170a121c0f3033a019428281bb0486036c044929b0c7a190419a85c30d4a350a121c3f704850ae631e85bb0a01098e13b8c77068d02a60a2806501e6142c1238263011202a431f86290c6216ec09d850b0d0a0d1c0ce806501e6036c13982db14a60cc2054c14500ca03cc131850b048e022400985cd015216fa150d1ff0661098e2858247033a140431e85c504ee004c93d81b71831091e06683f709fe14045f4863d0b8902a635285df0e7a04c405442438a0a148c27f42358102096486d40fd81fa11ba0b4c5f7146d058e27a8bcf09de125a0a7c1a3088e40ec01991ac828f18d431f8594822b04545c085db149904562ec85d7146504460ee85908177159c0ea400d829e0c1c18780bb001a256434081690c9a051c088811523b104460a7830f01760a84006c0bb02c6053c0a38169060e003411a811121e627da11ac2350296051c05d814f060e274c8798169028e003408c82b503ae4a1c3ce87710e260d0c5438178846b05a400681190176058c0a7830723ca1c3480d8799250e04469508b20801b08d40068307029e02ec59a400d8d261a9c0068111029e051c05d816302d21a0414e8243175223b44fb824715aa19640f98315058d091e08b815302260e047fb424382d2051c0a5800d0176053c32681110d4e1a4c12182b915d2244408b838102a508d605d8b9b029f05a408883070d421a4c34d81fd029e08d41238263162d0b1e38c833e84c71a6c1858307022205a40a386930d4207f40a78235048e16bc0a59365058d091e273811908e63fa408c8839056a16bc4dd81dd221908d60a7867f028e0c3c34d86930d420c1c08881fd02d216bc11a824705a2245211ac2351239091e14d867f08e60bcc18c8263048d0c66383898685e7249432c82f3124508d63838972829f051c0b1830f0d360c1c088814f12a625ec48f85af04c6251a0a7c69b0d261a84183811103fa051c0b1814f16222e344f4869b0b5e098c564414f828e058c34d830702d204642d78319046a4a843a38769029e0cfa18ccab713960c5e1418f62828f051c0b1830b1689051e18580bb028e04445a8867f02d219347eb8b4c828f04440a3830b0d361a4c350830703fa2cf20a3c4730cfe0c2c187816902220c1c34d83170632139c0a3431995ee16bc55a8af505361964179431781760c2c5ab4169861605a454042f38ba2188a0b4c69b0d26)) (q (ReplayFast.packedGroup 6 0x2ac42e38b790966195c33587ff0ee21ff43db830f106e075c81e931310b1202618a87e716f2408c5b884b310c11f9e18a86570cd61fd43e387f70fce2ec42eb85748fcf211c18a884f20461f9c55885d70966171c32b866b0ffe1dc43fe87b7061e20dc0eb93131652202481e8820909f408c32b884f0966437c393484f862a2ac432b884e90c32ac45bc86570cd61ff43db91db24121a0442cc82110122c2a427c66b0ffa1edc8a2927d23c620245db4847862a2d52421c08504a521060eb88368e6b0dfc39a45b19b5236c42d88d98907b039c038482f82420c1c69f882f0c3920ce183882f8552404c6448396904b047c57143158cfa172483e4025a2da009441291dd062900964d2802513a120ae4ff91dd14951f9e3f38b9290532e4c4f6882783ba45b2412c65722da1b0410791fa80db1364036482393364d8c0ed8a0c8e8b45c43a24821973e2e841778b748fc300ac3f042ef89660bba190c4bd06410b4e30782d2903f0eb46924749a0ee1d2240ec5d1223903de18380f689d301fc27448198c9a33aa19cc3390b7d15d632485748b5b1a1c2d647f98cba1fe22fbc0850bed0b4e34482d28a9708442a548158bbe499a407c6811ced203632e8aa08b1b47bc2c64745804a2ca218ac315143d0f9e1f383ff01ae33743a248098a6a146460247fb8d2e1a6c126441181161042163c5c7058e342237fc4cb22f5134e16092e2828f190431a86d9028d125e26986ff092d1fc6380916d15751f9e2eb8b708fc719f43e990df1c4240c44c847e1860e00cc00f858c8a7f18b429f47df972e12cc5da47d995be12cc56647d38cfa2b9a3b2c76504991f361f38cc08f87178416347bd89861c3a3d9c61d02a51cee23a850709f6140439d852b26cd086e10d92fe8f5334f44ca47a78d0219f450f4767863e1d9a3d2c4d124a51e6633e8a068f07081c136824c8f03031406c846c8ecf187462347318e6200e23b2d16304a11d8e33284750e791d6606380d703791d4e3de92508e93134c37f8cc08e8b323c22383e788ee141c1f3473f931a293c0478b828e7b19443218691092d1cee328868508ee190a398c6df04351c669858036865b0cac19680da8e2b0034129470f8a261c3c24b837d0c391c3e1c2831e8ac3158c31e85610c3a125a1d5c24d075609422bfc57f08491c2e97e838a8dbb11dc36e43758d060dd211dc5db04751c262ea93588dff0dec30e46e5854e0b6a36ec6510d0a28fa35fc67d17811ace1d28b1c8d4b0c1c95646938a26054a33dc521015119b65b38a890ba24a744f1462396da03445b38ac50ba241f22f8c5ef0be2036a310c2511fea0eaa30fc64920ad0dce1b987ee83c3191c0f044eb818a3f72145c157051501a68b681d7216e01a2159c30f056507ee0fd824c85e721c4179401b803613aa210c01b08410db600d836c88c7006c23142d180360b42124c01b04910dd600d83748683006c1a040558036015230ec01b17dd0a8600d82a08873006c21c41e58036079230cc01b11b5184e00d90c4800f006c003460b803633da2ffc01b19a9004e00d80128bef006c99545f580364c5a2e6c01b24c1171600d93688b5b006c7cd458d803647d2145c01b051515be00d923a89cb006c85744e18036139226cc01b1dc10c9e00d832688c3006c23044d180364962267c01b23d112ee00d88f288f3006c73a443b8036320a219c01b18cd0cce00d833286b3006c5f440db8036036a01bc01b006d0c7e00d8478862f1f643e942fd81a64aaa177c5ad0c22184c3e68842856717840518252852b12cc40d4177860e15ba07bd1b9024d034633f8b6102ee11dc33e8b6b11a64d7c068919502c2006c1c280f681a319fc5b0817726be2d6c1598b6508ce116417780d120de0c5c17e40d196b6034433e8b6b052a4d7a17ecb6716da19fc5b0817726be1a2483791b5095e2052177c2b308ce2d6c5b284590cfe2d840bb850708ee13ec8da84c10b4e3532159c67f16c2148433f8b6102ee141c23b84fb09a246d214acba712da28b404780ad185905de5ae8b67070e05dc9af867d16d6034433f8b6107ea0a545d38a2d12da186c3448617151204640ef888105650a5618482fd236d05de33e8b6b0cfe1acc5b041398c7a3072068c67d16d619fc5b082ef063e19fc5b083590a0e11dc0688b65052a19f45b588d326be2d6c22c84c1236a330483785010226015c4b6814502c2034c0bb813886b30bbc33e8b6b0cfe2d841c3831f8bba0fd405c85c10abe2faa177c2950cfa2dac33f8b610d660bbc1ac8317898246d2177c67f16c219f45b586b3070d04e60938a2c81a319fc5b085210cfe2d8428282950d5619f45b580d108ee133c09c40d18cfe2d8414a935f01a20bd464040d18cfe2d84355867d16d6193c33d80d1070d0a5633f8b610c36183c5b68295095e0bbc8fe8cc10226449c54442ef85de19fc2908b6085df0a54257867d16d619fc5b082ef062e47f2177c295095e19f45b5867f16c20bbc5ae831788ee0d6464d91b485df19fc5b0867d16d6121c6558386852b2d9c5b6868910290a4e00d843b259e00da09ccc9b063d04b632180d380361382068c5091159030646f922f0fc1009e2ef86a88037441400d802680cf083c5f3401b8376006a014c4df07f9009618a928105dd006e00d8665025a006c172890d00522414465884f0506) (q (ReplayFast.packedGroup 6 0x17da075c1e1204607a4075828b052a044447681dd053a2df45b98b87096615642e5899e853b0774213829d0ab2267c7da865706461f6214ecbb705de2e6214ac1e901d62e0c35f8bb3172a109c14a41e183d203ac14581e1053a280a0f0c1e104f24a742138c9484f32e0c35f8bb3084e206c83e8727096e2b8c32a88f516cd07864b88427253a1afc0f0898c83d307a40758279053b047c5034279851607d40f4c28b01d606dc5c184270d7e26340f486bf03c309e45ca40eb851620ac2e8830310560a2c14e80eb0616174432381e10d024a744fd904b10621e2c361841083c320ac145829d01d6078418681110ca20c2c28a85df0d062c9c4ea845903ba11241a98ef91dfa0f2c23344498bbe09540458cbc82231e6c22489e702222c3a224c44913de0bbc4fd479b8bae279c5be8b0f16e6077491a41e1853a20ac14585d10fba1e6c3ea929d0d0207844fd88d120fa281425b89c30d66278a3eec81501d51e6e4b88449125627bc8b289fa8893175c94e429d90560a2c07584490fba0a748e585d10faa1a0494e89ef21861b9c3cd429d8fba03ac224882b0516174414e4303a53a279a14ec3030d020a7494e892b26b627ba181c9d506060774875482b81d620ac5d98c6511922cb4340907d10361c9c57184b7096619545b38b9511eb1acc5de48c9861a2052415c28b01d631943ee8b2d0d020a742248b9526b6206c7fb898d0dce472a3eec0eb036e2052208c5df24521164208430d8bbe27d418e830d010a027407b8327076e18fc069815b06011cfe684872685172aac547828b0e7e2a8c17792068e7f06dc145c0eb051615ae558811f15551126328873e85172a3c55585d70c8e205453786810ad503de07b87dd0d4a1124145473f8d06177c41540eb8e7e03ac4338d51253a26a2169c2d3119103ae39f89b901d60b4c43388c98c8e3fe4169856d0c221c9a39fc1b111921cfc5278aab1406076405682e11bf523ce433872c91db27bc4fd82ef13cd232646488ec91e321c487c48c9919203ac47982d323461fd447848f381d60b4c433907d143123265558ae31192293a478c66b1aa2388a476c9a9140635444dc45db9946331c1088c068bb317642ed48eb810e022427f48e980a6094a45ec665090248ca3c1c8bd0f05121607184848f9b080416f42d98c7a18dc16c43e78f9a33041b583e691c711d426186652465238693c800491bb07fc002479b8f360bc246dc1191fd240c246ac5d32451104613d841104a9234e77d8dad042a3d5a468c81b119f1a044ea48cba1d21eea40ac81500a60c72464c1d9106d22f60ff81fa8bb3175c2ec899c8bb726842ed89e4915f065c475412d8d0604b220fc8af083d15f62be89029177021405f80cb20b922de016802f0ad11186219846086c70d8c8728380916b1bcc25348af850622ba459cb8117460f745df416599120592458cff5185d0c5e1ee8316915f09fc51444218c7e10822aec5d50ba2268218bc5b3062e1572230c4611fd91aee8c886ba915b09ec8a648ab84ee434c94284fc914f19fc5d742fb8c924c6a0d0c2fb066e0bec0d09012914b0a5c50e85bc9143028401b489b8baa174452645b18ace16c244bc759210516de01285f324ca154a2d8c5b70b6121ee06c910a87e715941f945fb818a031c2fd45b78be6034c2db80cb10f5223e8f3824c8aa716842a944a58a42129241ccb7b1071222e2e985d1170122263558676910b1a0c45648838c92229a440c67f0d022c8243ec1971d8921ee2b285b11ffe17ea1f9c3f3183921e622385c090ef17945de487587ee3112439c6811659219e2ea85d30ba228ba430ca1d0a6513b62768eb488831104235485986d2402a427c6830abe2eb2423c033071920e65ac845916c520a68e680392116411c8b147f38fe620a21d8c3b11b1d20ae286900c90533df48918dac87633c741d88f20800b00142df48278b623f4400285651ffd16c62df85c10112034a115ced51c0a08ac78744ed89da084c2d844ed9e7613b47ad4825807a00ec00147f38fe636ac1d78da68fe70ecc7cf47e381b2440a3d3c0fb08d9086639282188eaf1994263867a80d333cc30c85cc804b00940348ae68e8b12d472741e983d20bc218ad197159501a641280258cae209c33587f50e8e01a418a8ab10536449c0898745004a1d5c4c49031106a2e4a3abc29b0cae449c089866b0fea1d1c6a8892d206220d451d4025804a195c33587f50e8e283c4154745862a01a44138ab1004a0a6c32b9127022619ac3fa87470e8a027c3ab898920621a4c5c947579aa2290c49691650d2628ea012c6570cd61fd43a387570fe61d443ff877100491d1618a80691562209c5188745013e1f8a3a2ca31106e195c33587ff0ee21fd43ab87470e8a1e9c83e4827862a209c5a545758cd61fd43fb87c70ae9209e18a806914aa289a3f3c08520a901a618a8ab1053601a43f386570cd6449c3fa87471072209c08c8828904f262432b866b0fea1d1c4138ab09073195c558829b224e044c3494827904e249a410c1d71fb51f9e03483151a121f8e32b866b0fea1d1c558883902261f9c3f1907c8fcf195c33587f50f8e1fdc539907d0aea48e2034c3150cae211c33587f50ffe1d1c3b887e700d22ac2404c5d117611f9e18a8b870ba61f9c83e91e318ea49f23f3d023062a211c3f38b711012) (ReplayFast.packedGroup 6 0x5bc71f8057002e088405b8eb101da38140b78e3f0212087c6478b06816f02dc00b822102da0d4478d8f0f043e3c940cc80fb1e4210b406e810d1e2603d46c7805d05ae4ec2086c017044205b4787808106a23c6c133821f1e4a066413d8229021a03cc6c7410d81f63c8410f8f25085a005c31f86350c8224546588cb300d6017401d93c30592361c0868f1e844303b470280f91e2603cc6c7891512161f5a10fc0fb1e42087c217842b12263ca210fc01701f63c8410f82211e46126c78e8e8301e6363c6909007049e3ac40d783508443087c11084af002e18d432080bf009a12a41b484cf09a24112110c21f1b1e005c48a80c7018603142198e0516be1b1c84e8e83049e3ac41a882f9036a434a10fc0c7018a02fc78d80ed1c0a03cc23c8f1304ba087c0ca8e82843f363c01d807d002e245406e83c11b0e073467c4017802e02de0768e04802f02dc05f80c7002e031423c8f1301e6363c48a890c81df10a478f40b7817e031c00b80c508f23c4c07d8f211232101c00b80fb1e42102478f836b11d23ac491385a925d2139c20b80bf018e031423c8f1301e6363c48a85b91e1e096411480b701de088205bccb119660bac1768f1b068e22aa00bc0fb1e42031c6588cb31e4a005c2988f23016e3c7479383c5093a12641b940b781f63c8479284590186031406384331c0a03e4789890b0186031406380fb1e4210cc70280f31b1e03e478985311e4610b448a82bb0dae435c3658917073615cc1e785a4802f3c9405b8f1d01da381407980f9002e121478f401781e6363c07c8f1301f63c84216891501ba005c22f879121de242c15d401781f23c4c0798d8f01f63c842168915018e101c787836b07fe16a400b80ef81de1cba00bc22904b2018c10f801710be08d40cb8e8285af2454077c6cb16bd02de3c78f2505ae02dc6c780f5120e3c4a05bc0ef1e3e02dc07d8f21085a245406e87730d8e1b443d8875f18251dce48a8b5e81df03ec790842d122a1dcc3c986cb120e3c4c07780f5120a381248bd25516811dce48a80fb1e42037422f84091c0a03bc789825f0ee50b5e16b878f9c0a03bc78980fb1e4218047948f270b0217ea16bc0fb1e423c94216891501ba01f4741805f032e0b5a3b9cf29025e3c9a242cd8f00763c4c07d8f21122a242c24242d78ee60b5c3c784df08be101c204891692373c4c48cc6011e51245648a8f26922f154478f4915922a04bc48b80f91e25245e79480fb0c023c8248ac0fb01e60ec2489cf27025e3c72486cfef121708a4787490784b23c3a482cb5f1b1d24066298c510d5105de0af8176915b079c1478ef28e271dc43898343115a05e20bbc1771809146e325851a91fb17ec7e8876491eb104c7e2834f08ce2cbc1c392d92142335a476ceb70be109d62f98275000923ae7998f67042636f2474c4f725a51e6e324879a8b1719542c5917691bb020460444d983ce328c1fdd2f107f6285c8e08a1087f7280450b8a4c8047008c46e83fb0d0e1364831803889b3008c019803509b123763438079018e411497f44db8d56136a468c7970e8e451a313c27f03e6189c8ee427d84fa23423e6c6410c661f32468c9db04fe28922ffc0f3187904363218ff5021a17fa464c0ed22c5070603180830862436a021c1c10086083c993482390464d8c53d81d914491ee651c919315251eae02c88e88d7702140448424893f127c3f744498ba21aea09cc3f5027211222acc5591f5a1eac3dc8d7285e70bcc87d48b3866200e2444c64d226103f600680fd04a915ee2ab857a8943128424f8ff491072cbc67c423581c208d243ec8dd03a1211e26687d0857f036415f4831803e211a1bcc37907f920ae32f8888886f3c7421b8f248d831924360427d85060a044d0423b84fa08ea23bc37f0e9211dc0108ff5111d1b9633286e48b672efc45985b2904f0464553481b8a1a09223eec709022d1f6632689b48fab2634555811917291e6e325864d15251e2693c882682cf0a3c2d38ef281574a9c06680cb0192022404384cd0b5e1a3434c869b02ce4d24055470988ea2664124438b97ba0e2a362c5571105159615192ae84e7159413946c1823e3fec98d8ab103be2942213c683084d09062f0824104f11afe04282508bef11fc01b45cd86fe045a013c683004d125e89a8ab0863f0c7c24b4575809a0e320f0c50b244607820c9c19310fa39ba0c9c18f03263a5207bc0f706b915562f88d1888930fd48db4327806a3d42181d181064d0bc60f380ea82230c1c4fa831d07e6021405084cf0b1a21ec08842ef8d8a05d214ec5d105e109e613c8303170502ee15480ba84f30c0c177829d0aaa11242ba82788893342414ec2ef0b9a15542e98449053a044c332847509863234539819f2465112622485f7102a0c0c0758647270621cc40845f788920c0c4c68a4f011e130c8ea811319822e9433f87088b9b0bbc2e985550aeb20d4089829c8aab0c0c55542ef8ba60c0c4c68b9505de2aaa224c0eb06062d3a1ebc00d06210c0e1eb85d106062a3a21cc31304f61b02213c55f0b99104626f855087af175c178c6470aea1844307905685df046414ec2f10c1e186c89341898426062205ec6850d06405c05e41fd8c9e07f214ac64907ad0a4e21c8b1c8517192c3c442698ca209a20f4c6810aa907864758292831310ac0c4411181de))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc08d848705da0412077c3af01de3c72084c1071e463c840048e3f0082005c78f84090212363c08583ad2681042e0048e3f00823c847918f1f081204246c7801718ba4e5478e4109876a03ca083cf2101c6002471f8041027a363c00a8f1f081234ac07986d7076242fc24d8f25009300240248e3e81eb03d420c801718c60024211841906d6014c1c740f581ea130c66440f580a610641b584bf071d005607a83ad07760f441e48f1d1b1e3c845af842b002903d60048e3f01ea03bc24d8f251d06065c04890070d9a2d7c09e8d8e81eb03d4790843d0826153207ac0f51b1e130c08240f581c603d478e842b001238fc0208071002b1b1c8448395002a3a0c69090070112002471f8017263a016c78d8f2503ca0d64137891a820b332470280e301ea0dac78e842b027a3c7404480171d0612ac481844703ca095c00891d1032a3ac478d84f710ae004c69b40f588a63c741d783b1027a3c8a077c3ad002e03d4077810a81eb0eb400b8f25020a4d0407a4105875a111400b81050aa2137c083834f1e41041e0048e3f002e10b474188af08ba03fc702817d18c50416222841308323c8470280e3085a3a0c07fc07d001238fc00b8101032e33fc12b801a81eb363c07783ad001238fc01e8eb101ea101c20984191e4238140718e8302de05c404940f58aa2323c1c340ef875a005c24d8f23076a3c847e2841309ee320423440dd86d601341e6828c812b04048974049a58e3a0a004c10d0092005c00483d50a1e141470280dd1e3a03bc04a8f1f1f8a105c9028f211e4a10dc79480e306be3ac40c98e8308de04142f584a281df037478e817b1e460ebc1d981351e4103760048495021a03fc9b9409585ae043400b800907aa38140bd804f81ea3c8a004c04f1e42002478e817b1e4640fc6c783b3009e3c8481f8d8f021a03c4702805716be1b1c366909d0e6602542438125020e08d204ac17b1e46342c024404f80123c740bd8f23021a005c1d780950f261b2c06e8f1f009e38145af82d6809f1064027409580123c7404a80ef02f63c8c1d7842b00ae012429781311b1e039c22f8407071d03be0bd8f23075e10ac1b58f1f01ba1e4c16b80490a5e039c077834708bd03760bd8f23075e4d2a04acf1d02f63c8c1d7842b021a01242978017012a0dac1be8f1f18c6381407180dc812b121c78e817b1e460ebc21580490a5e12e43cf87a121121e4c9628f1f0956148422392d30e0a101c70280e308bd002616b804900123c841dc885d024100260048e0506d205ec0248095080e102478f85511e4e0ef4252409582f63c8c1da8b5f0da21d7c06f80490a5e117c2148f1f0112243404a8f12801305ec791810d002e013c0788419080e3c8478f84290212363c07383b501de1e4c3c886cb11824bbc03880751daa00248ad83e524ae04bc276410980ae005c9d240ff802e03fc0838e831d62063c0848e050452445c37e875f01de042e9a08d8e81df04340788f21002e013c0bd8f23009214bc07383b501dd042674181071d620da408483ad077e135c6c741099d06041c758818f0216042407f817b1e4632c46599117200e1b340988d8f16be0ed47908f27087e1fba0bdc4c7009104d681f8d8e81df101c20c80ef08bd04360d9804881f310fc3aa40f396be037c610404981f201241d683c9079a0ee46c78f1d1d0604d478f80f3258a38143bd80f1200e060408641359b1e3c747918267044103e679080491d0603e4215825881f3015c07c82f91e3a04d40c78eb102f63a121a3c4091c090be61148048826b04d47918f2100920eb400082c90d8e04c441e8d8e85db0f4c79342c9a11242741ca8015222d096678e8229877a3c9a0b8c6d3049d04d626580488243169c7934049826a05c478e8f230092363c1148259200e03e4090823484cf10742098e0501ea3c7a114c1711e3a03e494f836b0451096636683b31a422d7c790841d1c0905c602b80f911290486083817b26e503e6089848701f23c842618f2304b23a0c16482ed1b1e039c1338121150a259c25c879f0e664274366824f16be4bbc748817084cf099c78e8369092a124407c8f2105da363c07384c31e46096474182c9196232cc2988f25089649a480582f91d62093c80386cd16be4bbc7028ed5010a12843d942f980ae021c0bd810709762f3a176c2590093005c02442c9802e0ed40248d8e84cf099c07c8f211d060b2416bc1311b1d0b266909007049e0d7c758426789863c8c07c8f21075e10ac1c9801720ee3a0c255852b0a52036c12b81311b1e039c62691d1032a3ac478d817b179e0c9473e425988ea239407c84c31e4e0ef478e837f075a3c8c7908487002e013c702837b07a6363c69080f5200e1ccc78f84b90a623c9447482359d62093c7414221802e08d207cc0f9002e088411ac43d08d9088611083cd1b1e03e400b88991e3a124c79182299e3e03d40c28e048443119c07cc01701f23c7421f8e6c843f08bc465410d849e3ac207cc4c31e4610742098e051e3e04c46c780f5876603ce1b2843121ee2d7a06ec4091fa502de2038386812b10bc2168f290ade3c9200bc0c70186031421980f91c0a3c4c48580b70dae030c06280c7086638140798d8f0076005c07d8f2101ba13c404a8f1f080e1b6a05bc0c3018a031c2198e0501e60b5c6c74017844202dc75880ed1c0a) (ReplayFast.packedGroup 6 0xc411482a7244200f40068783100210ec1184207899612044228237065200c410382e10dc908de1539210846b330445e422b806600ac018861d1062132c099822a846317841d5422b854e00cc00f8031005618743328d7d24d60e941c64229874235f42fb84a882cb07340b29018801f0b746d0800e844336841264219818a45d20fcc8f122e107de02c838a80cb0e1c1c6805300c9065692484cf0559029605280a7001a0d82008c1f3053619642ab81dd1b7e1f143e787510eea1ca416182c50af215ec10b819504d617a414280108327064c96c41ed8c921f62011c02324e107967968daa83871c1c4f141c19b262ac20cbd1e31a12442413c8bc705f620143ca85b2832700c4015870f1061064632d8464831f0c3c013417b86fe0f9a02dc5c900b505c680d87f71dce0aba0b7c1d9101d05b634c8cae82cf1a5c1294091842a0242046c30f011905462af827281570b94055410d8c62043209ac371088a46b43f6412b8be6154a090c6851051046e2ef8338821b18a416c410b8baa08da084c55f0b61041e117823123a9041634c868d0fb9040e59b869926c104061ed840a81ff0ad40eb871281eb0cb42b240f3860e0682078c2910c2e1c1a077ce510ce63982073c50d0ff1038e287877c81bb49e40e440c1941626ac4cb81df138102ce1218a031662293a058c37d0e3102be2f892ba812b13e43794093860a0c9417f409181ca334c01f8812811b0274128406f9b62084c7ad4063a56a36c202fc3130f9901762e881dd0dd2186c873405b8bca0a0c279404983ba0a0c2e88fdb043100f6024803d002a013e2e882d28093090c01e404580a6225201ec0152212079c147827d009201142d185a70ae6016c17482b7009e04cc09d8e391cf23614080803d075a4cf480386cd00e202bc0588fb309460f0c774404fa212005413e882306861dac3fb866b0c1e013c8ec405b84fa079c1478ee510460d0c3b4876b0e8e1fdc335861500b6044c02e405b99ce079c7728e4700b6098c25987b906fe23ca02dc1e70366016a02ec2b11555016e13c837f0fa9013e2ea8a4e808b0a3c13e8f5905d20adc0f38ef310460d0c3b6813302761b0c7268e8f1b460114080812b200e1b3402789a100de039c7d4404f851e09f47ac8e8f05d200540f38ef31046013c2b982b70276368c1a181331c9a040409586fb20b607e478c82cb1ebe065485f805f0eda1b0c52781d901823ea443f80e719c9013e0f38ef306861dac3fb866b0caa29244fe8aa4809309f400a866f0ffe1dc402483431045012613e81e7051e059c77983cf1ddd0106287851104f1005614781e7083e0fec649889b22121a2c00a80410ee2237c5264041851e079c20f83fb1926226c7fd40178bda125a00ac9df14fe1c1c5a6400f9ede371c10a8f0c801303141389342800300241148000801300546c7805d0002003c78f8f27025e3ca421a80091e42039c00b849b1e4a3a0c0248197217e23747874017802a024a004c001002e10fc23584071d06005c00080411c0a10fc0078f1f1e4e04bc794843500121bdc7924009802a363c06f80091c7e00f40cb80ff01223ac437a816f2641010620e8db8803319b45b640158082000678e800f1e3e0d942188e830002013c1ce80150dea23041f285a9003215cc2f940199e3a003c78f83650862000400c8015801e3c7c78e8e830002013c96283ad06ca10c400a80091c7e04040318083002e016c127931d1e4a3ac478d808d1daa011404a83e50f0a1adc0e18f0e812b005c0438359001e3ad2027c0091c7e04040078f1f06ca10c400b87770ef6230480383e500b6093c98e8f251d623c6c04383591d6900567418f1d001e3c7c0048e3f1b1e00f402780152589013e0048e3f1b1e00047418101001e3c7c78e836508620eb41d883b31e463c9c0fb86f71e4a016c00cc6f511823ad41f240158ef61dfc80386d10b760242000ce8300023c842038f1d002e005470280191b1e04f41e68441095500660078f1f012a013a00ace8300023c84203800f1e3e3c7421880091c7e32c465980f102fa3ac40c780151e2640fc6c7803d01ca00647918095879230a200cc3b300e20b24363401581e2014c12283568003101c0048e3f0202003c78f8f1d06ca018c04180170812381402988b91f92202c0b68eb1031e005407380e91b1e3c4c09e823f1e463c3c76a80010386006200ac18f001238fc0808f1d001e3c7c04a86f5217e42340e0815104ae138c792819f0866113c00a4095831e00240488e3e802b3ca41328f0e801f003c07a80151c09003e00780f51c09003e00780938012050a007c00f0083005c9ca400f9e46002478e80dd1e420ebc78e8f23001238fc790800f01c605b40b78eb11d06024c2cd8f250a620102049c42b001238fc00b8cb10a5e010479284f703ca151c2a0853d02e6095c019801125a63fcc0ca888505ea3c6a020c42b032e0252007c0091c7e003c0808e82801f002471f80411e42041c791810901de003c6c78b5f0d921bb408d84870fae0894079840703da022c115400f802e4e5479081071e46042407780091c7e01040498407020a046c37586f101661d840078f250a6212e2007c36b001238fc47492e924323ac426f81030322003c78d410582120dac0498407009a121c176838881273c8408480e3001238fc02080930dae)) (q (ReplayFast.packedGroup 6 0x307a0a8c117111a0484184886d00fe01f404088c3081e3cbc3ad81d9080a042c41d412b821617547d841218472492a08dc5df0605045e3ed890e81fb160c7ca40cd8cce00f2042c0190e6a178425e800f010a218c20980cd07d6405c25540cd810a022400c837d0e6a4bf441a8007001a11d4328868301fa19842af884f019a065207ec019010a104c0078863011212f439a85e1106a001c00682970b42188c29982d104a21b8c08d40858032178441a8151010a03f416885c281fb001c007902300321cd441a81510242149c1cb84bd001a4bf41be80850542360c292809b01b6045c3e185e10a1a0094932812b0ac2198441a800f0ca2492407e90150011048600c84bd06fa1cd42f08835001e001c23a84ab094e04849688feb0cc221ec41788a50b6d0546003811700321784006850d0ca2109429d8320822f1a1c4594019822e124c007812d204612ac46b813102661fcc00c412d86d246ca08bc4c3106a408c0078475022e1d64090c4ab10b2129a08bc19f106a33048089023037903f6003800d175a0ab40e6824c819b3fd42b3811a817b18841264069801a1f0c00787f8808f00d402a400fa046011c034850d0a0e003c3ac9000801f12fc0348507001e177c1bd837f1fd6080a02ac5df0ace080a023c4bf0d5a003c1bd84750706408c1bf80690a0e015413c888b114e0d2c0234069801e177c1bd838306fe331408e810900d21d241014069801e177c1bd902300d20dfc006865106ce170c10183f708ee198447e40558bbe07ac0e78202808f2f1c17d8bc2801f003c1bd8383001a163425f8475108a408c0bd837f008e0e0c034800d111e1a5c0fe8196808f003c1bd8383001a16340348475070619445d5865d0ca60dfc81184bf02f62c7c0eb8047170a198432e8bc70d8a2f0a023cb1f0e7d00462678300801f408c25f837f000e003c92d8047017a12fc007925b008e0154811837f04f20eb4003800d01fa00b406580cd1a7e045c2fc863f0d5a343442690ab178e22a447c8011110d03f608e84bf06f60e0c03480070c3a133c27080fc822f469c6808c3481fb240c40b81d480ab0e0c811837f001a03f4662404788ea0d2c25f800f24b60dec1c1902306fe001c006811707a604b402a8835198a29cc2968047019a1f8c999812080ab04b425f800f24b60e0c811800700aa05443f18331037614b20a8c83303d5015608e811706f601a423a865120ee091c02a412d822e003c84d85a28243059401b4117801e045c6da8a73106a12fc92d83832046001c006852d0fc607ac6c88164822f04c425f800f20a60dfc1ec84ab066615143c040478a5a404443d8c63069222fa007c19d001e0efc1de837f08ea0e0c8a0837b204601a4003800d0ca241440238031039a3fd425081cb0cba2244809904519d2318c45f8cc50266495c05fca09053a280a023c38320460dfc3b3831f006e4ccc4648d7b2601003e1df83bd074a408c1bf800704f2003c05f802d0196011c9a9820d066e4d841a48daf109902fe003837f20460e8400780bd074a17f41c1800d017e0c7c07ec6a3111d02fe1d2837f070600341de837b099e408c13c83bf228201a43288031111e0c0434b889126c2291c03082dd141102f68228ce91869003e811837f04f20e841d285fd077e0ef423a8007034a0d5432e8061001e2822034c4bf06fe001c006868f0d224c2c811888f0d061a148e680390d0e048467486df077e496a003c069017e003458e8c8d0896001c08b83a701fa1a3c34280bd24e2356c8d686bf034a1c2c1a0846081fb199423a86511fea414c6c8860a800f2c742618069017e001c33284750ca20dfc1a5839f116218dc05e812d0e7901a6003847500d20d2c07e86510cca02fc0a88133052501a60348c8d163a112c26180bf001a11d459792d906360da4124861d006e49a4351826900a6200421d825480d3130c23a837f0bc22f741c2806882a3021445b90b90c8503f625f837f017e001c332800d08ea1944662837b0ec6173c3518691070600ac42184e101f901a60068843017e199423a8493095245f41b4926900d202f4126406988ea19441158068825b061484540fd8ad222c4010888e817f0a9407e881b017e032c0dd934e81fb03f415282a70346032483b88e281fb130c006930b0d461eaa003c12d054a0a9c0a88123025a0a9c15282a30c7e177c332800d0ca220d40e3838503a2081c283873b19b64c0c43a8059198a001c13c825501fa177c34186b110720d4c2d38f86840f2c7409682a3038e074431f8385106a177c00685510b7a178c02c838300a604bc13c825502062204445883904f6442430442038b7e080c2e141d1801a027402c8bf0838f04b415382a502a3177c00681511086068e28e803682a304b415281ea825b1a0c6e085670bbe199400684750ca2408c261815100560e0c0f58843025905ce35887c28057132c332820709020d54115854f0066007c01580311afa08a41dc82310d3a194434f81c703a2215c21290a90d3e1a742a7803310ae10940d1802b0cca026c06d823502e619ec73e423586561f820e8c2310ca2071c3148665006212044228355054e07445f58d1883a318a434e866503a20b7a118c4810456153c3328355034608c441a8234846308ac3328d7d077a081c0e38d91090221142a7889f0ea61774015801f0cca) (q (ReplayFast.packedGroup 6 0x24610a92c080e70eb400a8cfb194634cc10a80e5007e01cc363908925c63504048878c83930ee40e1405783860ee402b40eb9946005467d86a10c9e1a7412a8c33007a0fec17884071c25015e0e381c3075a02dc00a869f0d421a5434e81c919f6328c699821501ca00fc37385891202350402b80ea839315cc99d41c78c9e301c2d19315038702dc32781c30b4e328c00a8cfb042a19441c3841d080e087c61941c38c9e169c60341a38796354a0c0c6e71201024667085a9012105366c881e7002a1a84328869d0dce0e645eb877b1a46401c128824f03022f7a075c65106d6104c1c740b780b2005435086510d3a079c193838f083a094200ac14d01d602dc00a86250c5a0b6c1a48662829b03ac00a814d0b0e193c31581ef0b4d053607580b705c23452075c1a3053a2aac5718841016e05340d1829d15c621bc3fa8747155619445ca9031131a0acc07541a38c9e070c68a85a7034600520e1c64f178617445598a0903ba02dc31683490572164459a414d8c9e07040a68ab314122ba452b91710e961e8c5fb414d83ce193c1fd8bcd113619145008aa9149a053457041c1853a2b8c05981bd906e2aaa05bc1c3037a070415f869d0d421f9c8c2864f002a18a4315826f276630940e483e324ba02dc63786fe8387193c0de82e91a06070431692af24ca0a749c141c18c9e0ba40f380b3192d06f6316916104de09b440041a38c560d2a05bc64f007a089432880d10b4e352c6198c07103e176c05b88ca802b193c2d180150346070414486290d3a00140de41c18c9e136200ac64f0346005431492d5255606f632785f300c235620d1c62903461a7447041ab8bca2f020d2c8771775068e2f98d5903462f1414e88768347179414e8bc08343034450e8bd2833b49e4434407f89aa01fa068ca8901a22d9a0afc15f0101065e3d18390832b2a0c551411b8236157c1db40d181a2070a070c0e1045e0a1a0c2c28f1dc905ee32c91552052407a0b8c99521da28320b7c08918390596154901282bb070453d415188e214d20a7c89320a609044214065a33e019209cc19d1a01007600e802f01964d240d0863f0c6a16b42c680c9066d006e18384eb0eb2006c809412b8baa05ba06bcdbf10e2035a036cfa91501013e02087f50c8e1cb433f80808083010402788350226001c33586150c2201b45278d730f9e1d3c00382b1142501b6020804f106a044c33586150c1e18440368aab0baa187a036c5d51fed013e095804f008219bc25b86b30cd9013e3358655053a2ef2020c66b0caa183c3088041177a174430f40418cde0104036866b0c1e013c02fc1ab02b9013e25a81c316cd01060a8814f009e017c0068041074a19bc2578db5251a18ac31c85470d51017e0a8814f0bc206cc13c404f829e075c02793510919013e0eb804f03ae0e9409c866f095e2d3c501928d155605c402c876b08c6017c8aa415d972a27bc94e8a9682a319bc335860f02a212cc5ca89ef02b71c1c54b4151976627ec3838aa2829f04e40664143853a31ec095413985c206ec33784af0cd61954329866723fa1f7c1d288451b6a35f423e847f252621246ad82011ffe01dc0d89373028504ae14e8bb280ab015410e41218a6e2c9a08bd1490d7a28aa085c5fb0be60d3c2e140d78e0e0774901409f9aea0882041d0ed0ba207747ed876881032e9454e89f90e0e185c30d82ce80ff197c90f407d8c961a2a03dca8d127e023c508406da41e2a2202ac05511fe21440fa888c80ab015408b88cd18e21c443b790ed10a10156416890f022e048402a88cd00da20fc03e808110da2234326812a80db01b402a809f0272233447b886d010601f4040810b0e721e2c0c2406d80aa21b4461807f01022234866885080ab015403d807f0106408c0a74055834e015406b830f0a2e01b40c5807f00fa04cc6f8406d81ae01540368edb02a23402036d30702b6015406b830f0c9e1c5c0ae806d00b2059a0aec4130106057206bc07b01ad054603e808105ca382a03dc05500fe01f4040807b02be37b203dc07b00aa0544041807d01020fd470641518106020447f87b5121101ee02a88f700f62364274807f00fa054422c83f70f4e37d203dc08311ee01ec02a815d80fa0204706407b8b3601ec8118055061e48f41fc937717e1053e46188ef11ce31ac3d7875d081e223202ac0a300aa035e03f808301ae23da02ac0550a1623dc0a780a302ba116446c415d80fe020475c414f882a3fc202ac14f0d2e01540bd88f702ba06540af80a302c9065604e81098212170a0c2c40d11b1060e084812682f723dc051807f0106035e03e88d9204623bc473840d0f5a31aa02ac0a30b3601540bd407b82be059202ac055029e166c3468697013a028c03d922303c20fdc08481cd0e8101ee0a7859b014601ec346859b0aa2193c32e912b095a0de406b88c680f7028c023809d00f6056c406803682b3026404e80a302ee055c0ad89f5015e011c084878880ab053c0c1859b0d2e0274051836b0ff601540f082bf07f9015604c80a300aa0d9c0ac83f711da3f420c1c59b014605ee47b88d902a2057c406840282cb23640a8c909010601f420687870f2a441c2e9807f010216d475f88c2829f060c187864f029e08e4354412182a20c3c090814fa14e020c0408cd90fd2053c66f415180fa02040a890a7226e) (ReplayFast.packedGroup 6 0x17e0d8866700aa06cc811803d053a190402f8b4f02870a74074c33f0ed61fdc23d8c7d0629017e18992af270501560d9902302860a740d98bb3204606c402f80410ffe1dc43fe87b70fea1e5c29c8151085a0a7447d8b4f06860cfc074825d0332015439b88030a3d015e14e8056843b0e846da420d889a32d2103cb15212a2a520f1c6850a0e078a083c10710324752083c23302f21c34388901b0ede0ad40838342832f0c1c8d581fa819f2f0c55985cb0cfa065c8ae85a9019d080e00680e4840324ac46d847307e2020200ec823137a276c4d7923713b9005600a801c83fb005451f40bd802a02f20fac0150e3d041600a8104826b005409a418f802a063a0f8c015093d07be00a84a083c7005438441e1802a109a013c015004d076e00a857e83b300542c241d5802a22120a3c015028d074600a836c8393005438b41c7802a1df20e1c0150689070600a860a837b00542d641b7802a461a0d1c01518c1068600a8fc0830f00540c34189802a4b2a0c0c015097505d600a903482d7005436c414d802a352209ec01519e5049600a836e822300543f740f5802a3fd2075c0150a85039600a86a881c7005432140c19112485406040cf9b262f22048c5df1ac6159407a835910f1019e2848080807f0a7401f805780ce2b8a01fd02300ae034401f80671296297c3a28aca807f2d3c55580cd004a177c187803f2706033c23d87f50ffe1d1c3b887f1067a075c82f403f804a4a3c04884b51596195c01f8836812311ec3fa8b95004a05dc905808080af070402b829d01a202440d880e304f2075c07284b7106e2b62072c27903ae0a748808ae281c706c414e809100ae038428982ef15c5038614e8c14812306dc357830b00ae0a74571829b0cae20dc89381d702261f540488278819f12d45ca403f83ae27d421c803e8173005407140b783ba033a048cfaf188d01d60ed8a228063159c01882a902ca02e489d406780ae20dc0eb827902ea044c14e86930fa9015e14e8aaa807f00942ef830705fe044418e815904f1005600a8057095e00fa00ad3371e06005409b80570d3e1a8434a869d0301015e00a813b002a04f4688403f802a18943159338802b024402b80150c9e02dc2b98067007e2fb46678cad18da3ef484886c700ea0eb42d38cfa807f193c03380b70ae6024402b80150d421a7401f81e7075606fc0708c6d01ca32fc99390910d8e01d41d685a71a95039600a8c6d01d6034434e80150d42079c1d581bf004209441938d910ae601d43639091264e0392075c64f075a169c40f40e18d3a0054350803f03ce0eac0df82510c9e019c05b85730122015c5fe8be70c024c9c6038c0b0e46169c2c0877f075a0382033c0b70ae6024402b80150d42193c34e806703ce09440758125180e169c1d68c07263e0f3c9928bf518022fe41b2814d17b5049634e80150d42079c1d5802104a20c9c6c8864f18da084c65f8cc70b4e03961d68cc70ae619440a4932526ee32dc65d80a323e204943bf80e5187503ae34e80150d42024403381e70756008412883271b2202dc2b980570c9e194467a8bed18da33ec2d383ad19da4c949bb8cf1014647c4092877f187e0396368925e807f193c0488067016e15cc02b80150d421a740b5803f17fa2f9c3009329180e302c39185a701ca16043bf83ad04aa03865fa92e326f900fe05b864f0122019c0b5857300ae0054350869d18da00fc65f8601198e332c2d380e50b020eb412a8cb718621b1c84491f1264a32ea01fc0b70c9e0244033816b007e15cc994871b212243bc3638c39075a03842d3931901d505ae2b9809100ae2f8c6458c9f0312180464e8ca30b02329a033c16b00ce2f8c1098c8a80cf0854033416b802a2fb464882111959039605b85730c9e169c1d680e50122015c00a855d02d62fb46488cad18da152c61883fb0cae1b1c3e49091216905ae2b9860101662f8c6458ca70312160464e40e58122015c00a8bfd197e33d464f8c6d04260fa499440b78122015c00a864f0b46301c67d8d4b198e18046ac81a1075a193c2d18d4b002a33ec10986011ab2180c12d8c6d19c202dc0e280e503ae068c5e38a011aae1f3c3a7816b056e4eb20b5c64f136e005467d936f06761c040b541a38c9e168c67080b70be616a43e08363231e06f2072c0b7002a1a84327869d194609340f1829d07f5024602b80150d42193c34e81f10122168c6038cfb1a9602dc9e48ca3049a08541fd89a3134218042c540b7844a079c00a8cfb1946089c6704091816e015c0d181c301c2039405b80570121038602b864f075a169c5e9409183ce15cc04885831a9634cc651821524c50246327803d0676079c2b980910c02329c10a803f18b234d2048cd4f1a5a327c12f8215007e024436386cf21121d0c97180e11a724c9461541c3816e015c2c3858f1a9618046ac40e5816e015c07281a3980e160c605860117f9039605b805701ca34b469985830c0234d2072c0b70ae6015c00a86a10d3a068c2c18d4b17a64f2412a8ca3264a00fc04880e51a81068e05b857300ae18a4312864f0b26169c1d680150d421a749e48255264a068c64f8d39007e134c04841a38c02329c6a2803f0122039616091f0816f0054350869d2792093400a93c901663242039c3230079015e0e183c90386068c0e381c3016e015c0e483cb00e5)))) (q (q (ReplayFast.packedGroup 6 0x490400a84c10d5a04b424a841308360cd4072823905ee0c42047c1e7011e04cc6c3408f8bce11d432e84c1000e06240b58175019608b430e407b9abe097418c401d9342265c4ca8a611349005632e84c108ea005403f9360802b003c32e81e709821ab4147847502460dfc4338113000e1a3434c869b06f601ec0478671026e211400a81890f66212c05d81ed0b1a1e6400e80c106261ea2047c07b0d320dec34d868d001e19740f384c10d5a0a3c23a837f10ce001c24787d103120f4c6c380150f6602ec3cc86c1140501ee32e84c108ea01ec3e8807f877a12a203dc68d001e19740f384c10d5a0a3c23a837f10ce001c3388137108a062442581ed119e493c408801c80e7048484a81948057032411c400780e61a642d78073000e1a44332847503fa01cc28a814d0d4e01ec03f82a3191a00ac70a92e68057130c03985150056064a03fc51509de323203dc0730a26001c28a80ad00e6144c00381150a2a087c03d80e300fe067203dc00703fe01ea03fc1df0132053203dc0730a26001c08a8515043e053433f86a700f617b4074407ba21201ec5ff867f011e050c6fd82e1024e08ec0d2407b822a052c6f5880f00f501ce03980ab0a062c7403f83bd020903562d38f0880e701cc0a9811d163a0da4091800703b603541ba806481ab087c46281b90b2206aa067c25f0a9101ce0038072807b06c401e40998cfe17b2014c0291bdd024e120824d049d00f6030803c811b096c8cd4061836602340b78151043e192404c806103e2024c358818f036e046c080824e812701840f880990125018604681510cfe0184070816f07ba087c33f816f0c92102a030c099043e02340b785d700c20c242ef830105fe0a6418980d5044e036c0bb81d720be0b8a04cc08d00c2055c0af80cf0abe177c05783b70b86026401483270639033e0af8145011a087c070902302de09a40a7408d81ee019606780e080c301840b780650391018610e821f04f202340308154811b087c07b816f0bae08742ab8151034e09e404687e50f8e35ca046c2210bbe181446a85e304f6023417e40f78bbe1a1c051851703923b6c35881c301ed024e12b8093036a091c12485c484f311640a8425783e2057c1848257010202241bb85710021095e0af81f104ad04f606d911b01b9023e09e808f028503ae06d811901d508be70e8f55045e3be2139c2e7112d09ae10f81dd01b500fe08d803e84d311cc2ac4071875a01c2133c3ad072903461d780d084cb0ecc068425f88b6034212ec3b501a1096e25880d084b3137c296408189fa020212bc4ff0101093e2808080849b0fe404042498a520202123c52b01010916290808082c305840404241890602020f8c50b010105362838080823711f4040402d829a07c200ac02d002903569a8811a8013035400442078ba23aba017c02f040d02be9a880ae82730d3409c422d8cc208b2055c7db01550886184822084733fc429640098196002211bc649089108062e88ed88163144c05840f79b2e03da0a3c63b028d07e64f789c3040226e20c3c1f9030d08d608f80e084672044411423190c20342115d163102908a622a80d0844f3aa406d4221855647b2103c0350f7900960128206843f00945e140cf804a033a03dc02500f508760128bc683ff00941fd41e3804a20e20f0c0251115076e012889a83ab00941d141d1804a131208ac0250229018601280608373009443541b7804a486a0d5c025110d069e0128910834b009457d419d804a24ba0ccc0251489061e0128adc82ef00945ab416f804a2e220aec025166905460128bb8829f00945cd4143804a2c3209ec0251441049e01289d281d700944c940e9804a2842071c025127d03860128bc881bb009452b40db804a2aca066c1ab034902a61418ac281430a0c50a406583621ac202fc68301c60edc093926f060e06dc09340578abe05bc06280d50aa9013e2ef824d01ba094a023c683027a0782020d053117500fe27d8080804b199c0238665007e1d5c0dd80250a8e14f401e800d010a009c02785470a7a003401385451f5e178422880e507d6028444a83bd077e1002012c03f098e06b40dc80470eae156c7f581bb004a015c1eb805f029e0194020804f9a12013a020c047007e1d5c2ad84c7035a06e47f5917d0c7206ec012805707ae017c0a78065202e4b4464680410ffe1dc43fa87970e8e1f1c332850f0bc203ac7f681db014208740e880db03fe42ec40081d706260cfc59e8965228e0572032c5df0b8611142a880db0832067202fc03f0376033202bc025008e00fc3ab81ad0cca131c45a92d10376199c180803c80ab0e94032403f807e011c33280250986001c6468475033e48cc83b81e30dba173413c4047804a015a01fc29d15560384012c02503620a745a7805503660a74811830903624e0c07440258362199c02a81b3004a00fc28b86b103a900fe02f81b100aa00fc0d9829d0996009481180470c7e18c42af91f302a24e0c0bb8143167a2d1c8358519015105de02a803f0366132c0d3923282a3015401f81b30996069c5299232808f015401f829d008e21cc0a8805f099621140d8866703661ac401291f310aa1c9c272817710cd011e0a881b10cce0154012928f008e13920bbc6830bbe061c0ce4047807a05dc2ef804724f20eaa0a8c1b10cce015401283b70079) (ReplayFast.packedGroup 6 0x1be47c28dab04ca3dec2c38001025e3e242b98149112a3be40f28053216a387484886c70f75013e2d28f86808f00d42fa403d805e045c0c2402b805e079c0598117051e00ac02f4027807a26e40138a030ba21c72013c02f001e24ac02389b90c9a278403280270d36003418489a91a7a16bc9274027804e281c4dc8047125601942e48a030c9a4192026c25b019d009e023892b00ca013c4dc8a030ba2009c0eb85ec804f011c013804d13f60acc4f384590516022c0b3404f937226a42ea804f14050196007865d10a619fc46787990612057c8fc809302ca15c40de4061805e079c0598117051e324a02fc02f03ce02cc08b828f1ddd011e023805f1255011e017800f00a21a640308191140a26e408c86a70d4627843268a0307c21744023824303ae279c3898ed300cd018601789b902321a9c351804d13f6278412d806113ce019c33f9079020e1e744d4874f01fd018612d8229053e409c29c405f809a27ec28b81f113ce017c2e9808c80bf003c0f880510d320644502829514050146266800e809f02cc2f6404d801e4a9c00381b303f1011e2eb871c807b001c4f7403995462ecc0a0932e80672e540178b3d152e020c4f7403190ba003a017c7db001d00b6007820b02d618f47d14029861247bc2ef831d061a056417f4025a42a2b6200bca63155e26e418b8a8e802b2a8c49087071301003e00380db001e00540ae400f85d6005c0078024802f06c400b40258052146c0124017829e005c06d802901d6146a00bc029029e005c06e803d02ba036c09580be802f074400b817703aa115c03e40298ba2087a005c673001618dc2cf865b0daa034437088f5007232a4899859c803f0eac0e587fa8033093c90c8080802f019400c835d060e005c8d591608033014c0308065002e00641518301060e46ac2ef88a3003e043c023810d0009007e1518301060e46ac89e85df1146034c0c18005012a011a00cc065002e0a8c18083072356177c45180610032007c0198161005a029c0638028805b01942ef88a3002e00641518301021e159404d832d01220fbc10685c080330184183801900620fcc45040198546159416685df00be034c0288196802f018403285df11460c1c00b863f0556170c01682ff005e0064061809725ce0934267402f855233e418e402d802e18fc95583b70bbe170c8d38ad3015e00648c2835c8033106411540178bbe0c1c07992af1912031468082770eca0d7420c85c0802b00f400a80db017e03c410f4015800e003e075814e800f003c261800708ea0c9c0fb8007001e0c9c8298015002e169c261821f0c3a073c0e681cb003204c48d9811f0bc203842df810b046100668e2862f1759005e0f38007802e06ec00a800f005a078c2898007001a087c0368152800f0054007802d000e005c0dd804d043d005e00a821f023e03843418019002e20d4089813c802f00540ed84c3005a114c00781e30a2600bc2ee91132616064c35d82d1016201a400b4019802a0064006808502e5013612f804c805b013c00a821f001e00b428984c32616064c209841b023e0424070406d80da08d2016c04f001e119c0168015003220d4089813d043d00b600a80db0d5e1ad4122867f106a044c0168015043e1924403406d8bc2210c16882530832170a034c5dd0d06133c68c80bb09c209d200bc21f03aa005a027c015009e09ac05f404f801e005406a404d9546061c0cc402d802a0782007c4bf08ea211400a800f06fe045410e821f0b46155c00a821f0c9207fc0f3856d194a3fe200bc1ff1ff5005623a84c10cba0054081807f002a040c2d2847509821de400a88350982444c2338103166e1a44441814d0d4e1a6435184750d5a04bc1b484110716313c0268053058e1c5433f828f0166005c13e852300573bb412e8d84803b067c12c4015802a13043568007003a00ac355850d01ce1ad40e380690a4a0cc4011402b88ea1304015877909821ab400e802b008204740918475248219741d384a7005a06040b1402d88ea197426084a70d5a00740158041074e0ea408e81230c3200349208015000e004419892710346013c036802d22821784431825280db030c8c280a5049500b612c814d047100ae23a80150cba1304015802f253100ae00a865d0982169433a86990cd1007626086ad051e01e40f681e7023a048c23a80150cba130435680070912007433a86970d32157425384a90cd2112c1b490091436060419888cf249e08cc77f401d805604c400e402b891201e423a84c102460054089865d000e1a440a685130cfe129c254844b005a096406485a50bb207b4356822d099e1c8434580c100e61b0c3b8806d02e1007623a865d0982129c260801508ea16943bc84c1003a3f8c346807908ea490400a85a509121ab4091800708960da409781d90056133c2758273248e493c1f6401d802a11d492085a509120474091865d098219a425384a9045a112c015801d0302106482792dd04710076260801508ea169411684890cba129c254844b005604bc2be86690ce201e42ae81ed03ce048c35680070436044404c84cf119e493c68c8233003a01ec700402b810e02240154079811e02cc03c813303ce09fc772408f89821ab4147407983ce048c00a865d09821ab40038475011e04dc03c84a90fa23b948d3835b057a028204cc44b08ea)) (q (ReplayFast.packedGroup 6 0x70200ec079010601fc0048087001a1a6c3468697003a18f405e401d801200c403c808300fe021c006869b0d1a00442cc81f500aa0004099807902da020a004c001001a01e4041869b0d2e02940998699003a02fc05880090ac600840be8cf902cd00860c5809d0841007603c8083001a00c400880010266003403c80830d361a5c052801d02fa027421080a3035e00c42ca8599089a004c003807901061a3434d8697014a10842cc82ff03ea0e3a00ec07901061a6c006869704a100360038001027600e490b803900f2020c03f800d01b20e9400e400d807200c41d28079001a01e4041868d0a7e049434b8205005a00842b18d17071e104c2e14039806201e4041807f0d1a00e48418219088610fc01685968073000409d806501863db47b4825d1b4500c60428000803f0a0414189948003014400040118d361a5c00f826d22a6003a006c59717ca17bc68b40058ba2146a000c027000a004406480af017e0194047800d0d2e00f40008031155e4cc45de403183e600e4018403d96d24dc201cc2d525064202018ca6300ba2b8a00ccaaf0e0e2ef2008c005006200e405680c6800b009c0028079011201a4025807f0072001c00c828304be01cc008825b207e01ea00cc005011201a403c804b00fe001c01c80271eae339c12d80a8800b00145578019004e2ef414185d119ce1ba2002c0bb0b4a00f40138049000207cc002804700d6010c03e804b00ee1fec013800103e601ac02180cb064e1e92023c04f004e012400080051b0e018c13b803d004e07cc065805903d6011c03780ab14c62b8c1798ac080df00f40378edb013501be193800726ed013e1de85a48093023434d8697003e00f2002c005019a333406180b31dc90016013800103e60014027807d005e3d62002c00507a61692021ca6315c601240214005804e361c03785f300b207ac01e81cf0bbe0012037c02724da495c000806f00c603441de80c5087e286a068c6011f960042031c00100de018c2bb90c8807b079c059803c819b082c666807d0ff6012a064c069011101ee93693c911a5007603d84a90956007408d40c784be0042062c01104ba367a01ac25f006902a60ad8b94805f00bc054400f805e07ea005c02f0016003a020c02f0081006e017801a818700bc08b40c1805e22b205fc02f057d02ee3e8800e816300bc8b040af805e4612056c02f07bd02ae415800e814f00bc1eb40a5805e1f9a050c02f10f5027e0178758813700bc2754099805e0cba04bc02f270502560178822812700bc8d34091a182003a047c865001d02367f1800e81131be40074087805e1f2a042c2e5001d020e33a800e810319c4007407f8d56003a03ec65f001d01ee32e800e80f3196c0074073805e2cf2038c02f066101b60178a8080d3167c0074065805e0a3a029c673001d013e33c800e809719dc0074043805e2b0a01dc02f169d00660178b528007000c09980108007000c7248019007635bc02181cb1c82084c013404399f2006201dc03b07a6398a001c00f005e006401d8e630b3e3f3c7208043047a004496a8e65064e000c6b783c70f7e012c72c826f0b1a0b942bb8ae51ca9000e00c8043047e000c01d882501be01c4017800f0076398c00c83270b3e4b547328fcf1c82010c72181c5047e000c15f82250d8e1b2439590ef0702227415d85a90916397a00cce3b009e009c72480071896014c0ee8019152d014e017800f0076398c2cf92d51cca010c5de80cd0bbe459c72082110aee35bc1e38e58809f009c71d803b1cc608541e98d6e808700bc1478e4903ce38ec013802f0506208a01dc00f1cc603bc01d8e5904ca17fc6b7403b805e398c0278d6f008600ec00381491c76009c10a82bf1c91010e003802f1cc6161c7208573009e35bc0978e6506d23124625838d233e0e1c0298e3b080e000c1088043216a392438d828f21de089415d404f86d2001c2ba403b801e03bc1328c231cb100de184815f05fd00d67c88f671e6636f475188eb025100662e8860d002f4bcc3f24011801e00bc02780170b3e004477c8027016600647c4803703ba2ef45a780cd050600d201bc00f005e00647c4804f002e004477c80b3004e167c5578a810bca0a0c55880359eaa177c8b3800103ca15dc1e38f7a8033003c0178027009e005c2cf80111df24b5400c8f5503ba491200cc00f005e009c02780170b3e004477c85f325aa3d54107827d0002177c07e90ff03a621f200bc00f1aaa013a008c00f009e132400884ab009e0ef47c34011801e013c264885d0cba0044687859b1f02005c0f7822303d5005e0f382250022013c6878f7b00b210c41b281eb04ce06fc0e580f50eee3d0c00084f521c609849c34011801e211c0088ef9016600440278027002e00041e981e4802f003c008804f091e005c0068036802f003c0088ef9009e137424786970d46177c2f086770be618cc32f8f890412033401a81dd0032005c5584037805e1e0c04f4011a0a60c9c6c881e700b2004401b81bf03963d0c032803b004d01961e9804e807700bc112804f1d8236ac8df8f55230a08fc87e8e1d1ee6037c01d87eb228601c2027c00f099a003c027865b0cee1a5c34d806510b601a4129800f005e013c032865b0cee1a5c34d80691df2216c26d8f85051e098c117825b000e05a2034d33503cd0196003800f009e) (q (ReplayFast.packedGroup 5 0x1c002898d00620004013800b000a2b8c006817b00b6075c189809700522f02003c001004e43c400388d10065002e0188027000a0004527862715c50016000805d004d00060138aab000a003c000806900c202cc11b8aae800301b4007801f000a000402f80b31426080412e800a801f0014001806900da2abc40e87cf0f8e1dc43f282070bc61794558915506261a940f48a6e8007001400185a480172fdc6cd8074801301a4002c00b0ad6001c013800b00da0a0c54b864b0062298c55585d1000a4c445374005800e002c0138aab00121744007806d152e00c400285e3002e081a007c027001601b414180310d121a0453780611556001418385df0bc633f430382710fca2084007400b8022185c013800b01ae00ea005c01100c2010433e86810c2e19fc005802700620a0c00a80d7165a2f047b18005131a00dc04980a10025005600380328023001c01380110e0e2e52008c0270022000c00c40118016009c0188009001a075c0ee803b0506016c0bd8f6317820c4c04b80291319003601381f305363584392821705064afc01d400981860022005c00b0062009c01786890d021f4c560806115c6001405b8702801700c4013870715c5002605980c0800b0d9c2ef83070d4a04e41d5400180a60002001c0070006002403483868007000400480690276001c00186390c76002c09a80450e61000e00080090042000c002850f001a04ec00a800100d2004200ac5e1014e0242002c0010042000c003800d001204ec043809b010a026400e8033000201a4029800504b64d741028034800b2a8c5938681002a4a8408c874d0e2205e40458bd10495000e0008007001a002403480810f3602140118087013e026c00e81c7060e006c03380330cfe00ac0018aa3023200b40028024805b172440440038cfe097c12d8003104e033a015c0151c4a0132011c001001201a4006813b0102014c05c802a80430004004808103420076000800d001201a409d801180a600aa006c00700020024029806901f6003407c86f70955003600080fb001201a4040800d087e02d4008818d038e0214038802304050046008800901f6171c00685812392313c034843f2106015c0d68612802300040618e9908a6079c0088001001201a409d86b901f6003421f80b50dee020477881a9083620c477580e5007e138c755819b02fe4b9a008c5ab01290036000800900d21bdc02984aa8017002c0004009800204fc03c80830d3601fc0068009010e027c04d801d0022006e1ae913f0865004603c808300fe00c40068011003a002404d809f010e1a6c34b80a50d1a17e40a385950036158c07682551b22) (ReplayFast.packedGroup 0 0xc0048005177a00049988026800b001c002803a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35126 : (runProg 6 (evenMask 217) (s35126,get4 s35126 0) p35126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h90 h98 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,(R (R Z5181 u84 84) u114 114),Z958,Z958⟩,⟨Z1921,Z6014,Z1921,Z1921⟩,⟨(R u56 Z2888 56),Z6955,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4292 u90 90) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6276,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7216 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u85 85),Z5524,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2346,Z6532,Z2346,Z2346⟩,⟨Z3443,Z7547,Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z5036 u114 114),Z683,Z683⟩,⟨(R u98 Z1751 98),(R Z5741 u114 114),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2645,(R Z6777 u52 52),Z2645,Z2645⟩,⟨Z3653,(R Z7754 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,Z5233,Z1047,Z1047⟩,⟨(R u98 Z1968 98),Z6060,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2947 57),Z7016,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,(R Z4346 u114 114),Z292,Z292⟩,⟨(R u57 Z1248 57),(R Z5399 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2232 107),Z6384,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3206 126),(R Z7279 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4914 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1579 u63 63),Z5564,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u107 Z2428 107),Z6588,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5067 u84 84) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1796 107),(R Z5824 u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6832,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3727,Z7837,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4150 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z5291 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z6128,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7102,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4418 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1360,(R (R Z5430 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2271 107),Z6432,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3333,(R Z7357 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5628,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2487 80),(R Z6666 u52 52),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3547,(R (R Z7641 u52 52) u85 85),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5096 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1849,Z1849⟩,⟨(R Z2769 u85 85),Z6877,(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5323 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z6200 u75 75),Z2058,Z2058⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7163,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1426 76),(R Z5497 u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2308,(R (R Z6486 u52 52) u85 85),Z2308,Z2308⟩,⟨Z3384,(R Z7508 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z4985 u114 114),Z644,Z644⟩,⟨Z1654,(R (R Z5686 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u121 Z2547 121),(R Z6719 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7713,Z3610,Z3610⟩⟩,⟨⟨Z885,(R (R (R Z5126 u63 63) u84 84) u127 127),Z885,Z885⟩,⟨Z1888,Z5968,Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6898,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,(R Z6024 u52 52),Z1928,Z1928⟩,⟨(R (R u56 Z2902 56) u64 64),Z6967,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1210,Z1210⟩,⟨(R (R Z2157 u34 34) u46 46),Z6292,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u62 Z3181 62),(R (R (R Z7236 u52 52) u75 75) u85 85),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4719 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R Z5536 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),(R Z6542 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,(R Z7559 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z693 80),(R Z5043 u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u98 Z1760 98),(R (R Z5752 u63 63) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2652,Z6799,Z2652,Z2652⟩,⟨Z3675,(R Z7762 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6080,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z7023,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,Z4364,Z296,Z296⟩,⟨(R u121 Z1279 121),(R (R Z5406 u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6400,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3210 126),(R Z7308 u85 85),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4919 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1584,(R Z5573 u114 114),Z1584,Z1584⟩,⟨(R u107 Z2438 107),Z6600,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3515,(R Z7596 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u107 Z1808 107),Z5830,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,(R Z6842 u28 28),Z2719,Z2719⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4176 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R Z5298 u114 114),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6149,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7123,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4442,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,Z5465,Z1369,Z1369⟩,⟨(R u107 Z2276 107),(R Z6444 u52 52),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩,⟨⟨Z606,Z4959,Z606,Z606⟩,⟨Z1637,Z5634,Z1637,Z1637⟩,⟨(R u80 Z2493 80),Z6680,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3566,(R Z7678 u85 85),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z830 1),(R Z5105 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u98 Z1855 98),(R (R Z5871 u63 63) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6884 u75 75),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4240,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5332 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R Z6220 u75 75),Z2078,Z2078⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7168 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4588 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5508 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2318 u46 46),(R Z6496 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨Z650,(R Z4996 u114 114),Z650,Z650⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5701 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2556 u114 114),Z6735,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3615,(R Z7725 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5149 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1897,Z5980,Z1897,Z1897⟩,⟨(R u56 Z2831 56),(R Z6913 u75 75),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R Z5206 u90 90),Z973,Z973⟩,⟨(R (R Z1950 u34 34) u46 46),Z6030,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u57 Z2939 57),(R (R Z6980 u52 52) u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,Z4313,Z268,Z268⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5375 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u98 Z2171 98),Z6358,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3198 126),(R (R Z7250 u28 28) u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4732 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1547 u90 90),Z5543,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2390 126),(R Z6554 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R Z7574 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5053 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u98 Z1764 98) u114 114),(R (R Z5773 u63 63) u127 127),(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,⟨Z2659,Z6811,Z2659,Z2659⟩,⟨Z3690,Z7787,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,Z5264,Z1089,Z1089⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7063,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4372,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5414 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2253,(R Z6410 u28 28),Z2253,Z2253⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7322 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4937 u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1601 u127 127),(R (R Z5580 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2459,Z6644,Z2459,Z2459⟩,⟨Z3522,Z7619,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5080 u84 84) u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1825,(R Z5839 u114 114),Z1825,Z1825⟩,⟨Z2735,(R Z6847 u28 28),Z2735,Z2735⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u85 85),Z5303,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z2024,(R Z6162 u52 52),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4510 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z5482 u114 114),Z1378,Z1378⟩,⟨(R u76 Z2281 76),(R Z6452 u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3359,(R Z7393 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z621,Z4966,Z621,Z621⟩,⟨(R u80 Z1642 80),Z5645,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2500 80),Z6688,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3572,(R Z7690 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R Z5111 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1859 98),Z5930,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6889 u85 85),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3784⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4260 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5340 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),Z6240,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,(R Z7179 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4648 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u30 30),Z5513,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2326,Z6510,Z2326,Z2326⟩,⟨Z3420,Z7519,Z3420,Z3420⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5011 u63 63) u127 127),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z5713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u34 34) u52 52),Z6744,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3619,(R Z7734 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z917,(R Z5165 u84 84),Z917,Z917⟩,⟨Z1902,(R Z5992 u28 28),Z1902,Z1902⟩,⟨Z2864,(R Z6922 u28 28),Z2864,Z2864⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5221 u63 63) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u98 Z1957 98),Z6040,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2943 57),(R Z6992 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z287,Z4328,Z287,Z287⟩,⟨Z1235,(R Z5390 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2217 107),(R Z6364 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3202 126),(R Z7262 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z459,(R Z4908 u84 84),Z459,Z459⟩,⟨Z1556,Z5559,Z1556,Z1556⟩,⟨Z2401,(R Z6568 u28 28),Z2401,Z2401⟩,⟨Z3498,(R Z7586 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z5059 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),(R (R Z5785 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2663,(R (R Z6819 u28 28) u85 85),Z2663,Z2663⟩,⟨Z3710,Z7823,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R Z4136 u84 84),Z35,Z35⟩,⟨(R Z1101 u30 30),(R Z5271 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),Z6108,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z7084,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4390,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1352,Z5424,Z1352,Z1352⟩,⟨(R (R Z2264 u12 12) u43 43),Z6424,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3322,(R Z7338 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z588 76),(R Z4945 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1605 u127 127),(R Z5611 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6654,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3533,(R Z7632 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u98 Z1845 98),(R (R Z5852 u63 63) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2748,(R Z6867 u52 52),Z2748,Z2748⟩,Z3757⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4200,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1132 7),(R Z5315 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R Z6184 u75 75),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3033 57),Z7153,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4551 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1390 u75 75),(R Z5488 u114 114),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u76 Z2286 76),(R Z6472 u85 85),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3376,(R Z7499 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z629,Z4977,Z629,Z629⟩,⟨(R u80 Z1649 80),Z5661,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2512 57),(R Z6710 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R (R Z7695 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨Z875,(R Z5119 u84 84),Z875,Z875⟩,⟨Z1869,Z5960,Z1869,Z1869⟩,⟨(R u62 Z2790 62),Z6894,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3803⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4284 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1177 u85 85),(R Z5345 u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u121 Z2117 121),(R Z6256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3121,(R Z7204 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4688 u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1485,Z5517,Z1485,Z1485⟩,⟨Z2339,Z6524,Z2339,Z2339⟩,⟨Z3427,(R Z7526 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5030 u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5734,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R Z6767 u85 85),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,(R Z7740 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z941,(R (R (R Z5171 u63 63) u84 84) u127 127),Z941,Z941⟩,⟨Z1914,Z6006,Z1914,Z1914⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6930 u52 52),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z961,Z961⟩,⟨Z1922,Z6016,Z1922,Z1922⟩,⟨(R u56 Z2894 56),(R Z6957 u52 52),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5352 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2126 121),Z6280,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7217 u28 28) u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u85 85),(R Z5526 u114 114),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2347,(R Z6534 u28 28),Z2347,Z2347⟩,⟨Z3445,Z7548,Z3445,Z3445⟩⟩,⟨⟨Z687,Z5040,Z687,Z687⟩,⟨(R u98 Z1753 98),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2646,(R Z6794 u85 85),Z2646,Z2646⟩,⟨Z3663,(R Z7755 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R (R Z5234 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u98 Z1969 98),(R Z6064 u28 28),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2948 57),Z7017,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z293,(R Z4348 u114 114),Z293,Z293⟩,⟨(R u121 Z1274 121),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2236 107),(R Z6394 u52 52),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3207 126),(R Z7283 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4915 u84 84) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1580,(R (R Z5565 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2429,Z6592,Z2429,Z2429⟩,⟨Z3506,(R Z7593 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R Z5068 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R Z5826 u114 114),Z1797,Z1797⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6837 u52 52),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3729,Z7839,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4162 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,Z5294,Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R Z6132 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),(R Z7113 u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4419 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5442 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6436,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3335,(R Z7358 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z4954,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5630,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z6668 u52 52),Z2488,Z2488⟩,⟨Z3550,(R (R Z7647 u28 28) u85 85),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1850,Z1850⟩,⟨(R Z2770 u85 85),Z6878,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4228,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z6208 u75 75),Z2067,Z2067⟩,⟨(R u121 Z3059 121),(R Z7165 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1427,Z1427⟩,⟨Z2310,(R (R Z6488 u52 52) u85 85),Z2310,Z2310⟩,⟨Z3385,(R (R Z7510 u52 52) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z646,Z4989,Z646,Z646⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7714,Z3611,Z3611⟩⟩,⟨⟨Z887,(R (R (R Z5137 u63 63) u84 84) u127 127),Z887,Z887⟩,⟨Z1893,Z5974,Z1893,Z1893⟩,⟨Z2825,(R Z6899 u52 52),Z2825,Z2825⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z968 u84 84),(R Z5193 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1945 u34 34) u46 46),Z6026,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z6972 u28 28) u85 85),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z247,(R (R (R Z4310 u63 63) u90 90) u127 127),Z247,Z247⟩,⟨Z1222,(R (R Z5367 u90 90) u114 114),Z1222,Z1222⟩,⟨(R Z2159 u46 46),Z6350,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7238 u28 28) u75 75),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4720 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5538,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),(R Z6544 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,Z7561,Z3452,Z3452⟩⟩,⟨⟨Z703,(R Z5045 u114 114),Z703,Z703⟩,⟨(R (R u98 Z1761 98) u114 114),(R Z5762 u114 114),(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨Z2655,(R Z6804 u52 52),Z2655,Z2655⟩,⟨Z3677,(R Z7763 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R (R Z5246 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6082,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z7031,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,(R (R Z4366 u63 63) u127 127),Z297,Z297⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z6404 u85 85),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3302 126),Z7309,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1590,(R Z5575 u114 114),Z1590,Z1590⟩,⟨(R u107 Z2440 107),Z6632,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,Z7601,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5073 u84 84) u90 90),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1814,(R (R Z5831 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2723,(R Z6843 u28 28),Z2723,Z2723⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u85 85),(R Z5299 u114 114),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u71 Z2021 71),Z6151,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7124,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4466 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5467 u114 114),Z1372,Z1372⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6446,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3353,Z7367,Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4960 u114 114),Z609,Z609⟩,⟨(R u80 Z1638 80),(R Z5639 u114 114),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2495 80),(R Z6682 u52 52),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3568,(R Z7682 u85 85),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R Z5107 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1856 98),Z5890,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2777 62),Z6885,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u7 Z1149 7),(R Z5333 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R Z6224 u75 75),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7169,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4636,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6500,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,Z7516,Z3412,Z3412⟩⟩,⟨⟨Z651,Z5000,Z651,Z651⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5704 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2581 u34 34) u52 52),(R Z6738 u28 28),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3616,Z7727,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5151 u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1898,(R Z5984 u85 85),Z1898,Z1898⟩,⟨(R u56 Z2832 56),Z6918,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R (R Z5207 u63 63) u90 90) u127 127),Z976,Z976⟩,⟨(R u98 Z1951 98),Z6031,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2940 57),Z6985,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,Z4316,Z269,Z269⟩,⟨(R Z1232 u120 120),(R (R Z5376 u90 90) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u98 Z2177 98),Z6359,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3199 126),(R (R Z7253 u28 28) u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z440,(R (R Z4905 u84 84) u90 90),Z440,Z440⟩,⟨Z1553,(R Z5545 u114 114),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z6560 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5056 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5775 u114 114),Z1765,Z1765⟩,⟨Z2660,Z6813,Z2660,Z2660⟩,⟨Z3691,Z7791,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4126 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1092,Z5266,Z1092,Z1092⟩,⟨(R u7 Z1992 7),(R Z6094 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7064,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4376,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2254,(R Z6412 u28 28),Z2254,Z2254⟩,⟨Z3318,Z7328,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4938 u90 90),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1602 u127 127),(R (R Z5583 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6646 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3524,Z7623,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1827,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1827,Z1827⟩,⟨Z2740,Z6852,Z2740,Z2740⟩,Z3753⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1127 u85 85),Z5308,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2030,(R Z6164 u52 52),Z2030,Z2030⟩,⟨Z3018,(R Z7133 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4512 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,Z5484,Z1385,Z1385⟩,⟨(R u76 Z2283 76),(R (R Z6456 u28 28) u85 85),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3372,(R Z7489 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z623,Z4971,Z623,Z623⟩,⟨Z1643,(R (R Z5646 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2501,(R Z6694 u52 52),Z2501,Z2501⟩,⟨Z3575,(R Z7691 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z853 65),(R Z5113 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1860 98),(R Z5947 u52 52),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6890,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3786⟩⟩,⟨⟨⟨Z164,(R Z4266 u90 90),Z164,Z164⟩,⟨(R u71 Z1172 71),(R Z5341 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3117,(R Z7184 u75 75),Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4666,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1472 u30 30),Z5514,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,Z6512,Z2332,Z2332⟩,⟨Z3422,(R Z7520 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5015 u114 114),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,⟨Z3620,(R Z7736 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z926,(R (R Z5166 u84 84) u114 114),Z926,Z926⟩,⟨Z1903,Z5996,Z1903,Z1903⟩,⟨(R (R Z2872 u120 120) u127 127),Z6926,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5224,Z1032,Z1032⟩,⟨(R u98 Z1962 98),Z6048,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2944 57),(R Z6994 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z289,Z4330,Z289,Z289⟩,⟨(R u57 Z1239 57),(R (R Z5391 u90 90) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2220 107),Z6368,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3203 126),(R (R Z7263 u52 52) u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4909 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1574,(R Z5560 u114 114),Z1574,Z1574⟩,⟨(R Z2423 u43 43),Z6576,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1790 u43 43),(R (R Z5788 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2664,(R Z6822 u85 85),Z2664,Z2664⟩,⟨Z3713,(R Z7825 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4139 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),Z5273,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),Z6118,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z7090,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4392,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1353,(R Z5425 u114 114),Z1353,Z1353⟩,⟨(R (R Z2267 u12 12) u43 43),Z6426,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3323,(R Z7339 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4946 u90 90) u114 114),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨Z2482,Z6656,Z2482,Z2482⟩,⟨Z3534,(R (R Z7633 u28 28) u85 85),Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5088 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u98 Z1846 98),(R Z5853 u114 114),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2751,Z6870,Z2751,Z2751⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5319 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),(R (R Z6188 u75 75) u85 85),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3046 121),Z7154,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4558,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1391 u75 75),Z5490,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u76 Z2287 76),(R Z6476 u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3378,(R Z7503 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z631,(R (R Z4978 u63 63) u127 127),Z631,Z631⟩,⟨Z1650,(R (R Z5662 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u57 Z2515 57),(R Z6712 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,(R Z7696 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z877,(R (R Z5121 u84 84) u114 114),Z877,Z877⟩,⟨Z1871,(R Z5962 u75 75),Z1871,Z1871⟩,⟨(R u62 Z2792 62),Z6895,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3805⟩⟩,⟨⟨⟨Z194,(R Z4288 u90 90),Z194,Z194⟩,⟨Z1182,(R (R Z5346 u90 90) u114 114),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6260,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3124,(R (R Z7205 u28 28) u75 75),Z3124,Z3124⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1495 u85 85),Z5519,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2342,(R Z6526 u52 52),Z2342,Z2342⟩,⟨Z3428,(R Z7527 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z679 80),Z5031,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u98 Z1740 98),Z5736,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2637 u52 52),Z6772,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3647,(R Z7749 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z942,(R (R (R Z5177 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨Z1918,Z6008,Z1918,Z1918⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6949 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z6020,Z1923,Z1923⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6961 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1201 56),(R Z5356 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2128 121),Z6284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7220 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4706 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),(R (R Z5531 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2377 126),(R Z6535 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z7553,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5041 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u98 Z1756 98),Z5748,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2647,Z6795,Z2647,Z2647⟩,⟨Z3665,(R Z7759 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4100 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z5241 u114 114),Z1076,Z1076⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z7018,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,Z4350,Z294,Z294⟩,⟨(R u121 Z1276 121),(R (R Z5403 u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z6395 u52 52),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3208 126),(R Z7287 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4916 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1581,(R Z5566 u114 114),Z1581,Z1581⟩,⟨(R u107 Z2432 107),(R Z6594 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3509,(R Z7594 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R Z5069 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6839 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3732,(R Z7844 u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4168 u84 84) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,Z5296,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6136,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2965,(R Z7114 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4420 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R (R Z5453 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2274 107),Z6440,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3341,(R Z7359 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨Z1634,(R (R Z5631 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u80 Z2489 80),Z6670,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3563,(R (R (R Z7650 u28 28) u52 52) u85 85),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1852,(R (R Z5865 u63 63) u127 127),Z1852,Z1852⟩,⟨(R Z2771 u85 85),(R Z6879 u52 52),(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5327 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z6212 u75 75),Z2071,Z2071⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7166,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4586 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1430 76),(R (R Z5502 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2313,(R Z6492 u85 85),Z2313,Z2313⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z647,(R (R Z4990 u63 63) u127 127),Z647,Z647⟩,⟨(R u1 Z1672 1),(R (R Z5692 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6724,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z7719,Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5142 u84 84) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,Z5976,Z1894,Z1894⟩,⟨(R u56 Z2826 56),Z6900,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5195 u90 90),Z969,Z969⟩,⟨(R Z1948 u46 46),Z6028,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6976 u85 85),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z259,(R (R (R Z4311 u63 63) u90 90) u127 127),Z259,Z259⟩,⟨(R Z1229 u84 84),(R Z5371 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6352,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u126 Z3195 126),(R Z7244 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4730 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z5540,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2386 126),(R Z6548 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R Z7566 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z705,(R (R (R Z5046 u63 63) u114 114) u127 127),Z705,Z705⟩,⟨(R (R u98 Z1762 98) u114 114),Z5763,(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,⟨Z2657,Z6807,Z2657,Z2657⟩,⟨Z3679,Z7778,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4119 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R (R Z5257 u63 63) u127 127),Z1083,Z1083⟩,⟨(R u7 Z1986 7),Z6083,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7033,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,(R (R Z4367 u63 63) u127 127),Z298,Z298⟩,⟨(R Z1282 u90 90),(R Z5410 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6406,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3303 126),Z7316,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4933,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1591,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1591,Z1591⟩,⟨(R Z2451 u127 127),Z6634,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3519,Z7613,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5074 u84 84) u90 90),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1818,(R (R Z5834 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2729,(R Z6844 u28 28),Z2729,Z2729⟩,Z3738⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4184 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1124 u85 85),(R Z5301 u114 114),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u71 Z2022 71),Z6152,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7126 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4467 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,(R (R Z5472 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6448,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3355,Z7384,Z3355,Z3355⟩⟩,⟨⟨Z615,Z4964,Z615,Z615⟩,⟨(R u80 Z1640 80),(R Z5641 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2498 80),(R Z6683 u52 52),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3569,(R (R Z7683 u52 52) u85 85),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),(R Z5108 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1857 98),Z5899,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2780 62),Z6887,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3782⟩⟩,⟨⟨⟨Z160,(R (R Z4251 u63 63) u127 127),Z160,Z160⟩,⟨(R u71 Z1161 71),(R (R Z5334 u90 90) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R (R Z6226 u52 52) u75 75),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7176 u75 75) u85 85),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4644,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1461,Z5510,Z1461,Z1461⟩,⟨Z2323,Z6506,Z2323,Z2323⟩,⟨Z3413,Z7517,Z3413,Z3413⟩⟩,⟨⟨Z652,(R (R Z5001 u63 63) u127 127),Z652,Z652⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5707 u63 63) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2582 u52 52),Z6741,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3617,(R Z7728 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5153 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1899,Z5986,Z1899,Z1899⟩,⟨(R Z2851 u63 63),(R Z6920 u85 85),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z5209,Z982,Z982⟩,⟨Z1954,Z6032,Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z6988,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,Z4319,Z270,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5380 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u98 Z2180 98),Z6360,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3200 126),(R (R Z7254 u28 28) u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z446,(R Z4906 u84 84),Z446,Z446⟩,⟨Z1554,Z5549,Z1554,Z1554⟩,⟨(R u126 Z2393 126),(R (R Z6562 u28 28) u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z7581,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5057 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2661,(R Z6816 u52 52),Z2661,Z2661⟩,⟨Z3696,(R Z7792 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4128 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,(R (R Z5267 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u7 Z1993 7),Z6100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7067,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4380,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5418,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2256,Z6416,Z2256,Z2256⟩,⟨Z3319,(R Z7332 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4939 u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1603 u127 127),(R (R Z5586 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6650,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3530,Z7627,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1836,(R (R Z5846 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2744,Z6864,Z2744,Z2744⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4192 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R (R Z5309 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2041,Z6168,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7140,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4524,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1388 u75 75),Z5486,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u76 Z2284 76),(R Z6460 u85 85),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z625,Z4972,Z625,Z625⟩,⟨(R u80 Z1644 80),(R (R Z5649 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2507,Z6700,Z2507,Z2507⟩,⟨Z3589,(R Z7692 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z859 u85 85),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1861,Z5956,Z1861,Z1861⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6891 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3789⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4270 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5342 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6248 u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3118,(R Z7185 u75 75),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4670 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1476,(R Z5515 u114 114),Z1476,Z1476⟩,⟨Z2334,Z6514,Z2334,Z2334⟩,⟨Z3424,(R Z7522 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5019,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5728,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,(R Z6757 u75 75),Z2630,Z2630⟩,⟨Z3642,(R Z7737 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z938,(R Z5168 u84 84),Z938,Z938⟩,⟨Z1905,Z6002,Z1905,Z1905⟩,⟨(R (R Z2873 u120 120) u127 127),Z6927,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z5227,Z1044,Z1044⟩,⟨(R u98 Z1963 98),Z6052,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2945 57),(R Z6996 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,Z4340,Z290,Z290⟩,⟨(R u57 Z1242 57),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2223 107),Z6374,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3204 126),(R Z7273 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4911 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1577 u63 63),Z5561,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6580,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5062 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1791 u43 43),(R Z5817 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z6825 u85 85),Z2665,Z2665⟩,⟨Z3715,Z7827,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4144 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,(R (R Z5276 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z6124 u85 85),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7096,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4400 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨(R u107 Z2269 107),Z6428,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4947 u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5616 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2484 80),Z6660,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3545,(R Z7636 u85 85),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z808 80),(R Z5089 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u98 Z1847 98),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2766,Z6874,Z2766,Z2766⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4212,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5320 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,(R Z6192 u75 75),Z2048,Z2048⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7155,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z334,Z4560,Z334,Z334⟩,⟨(R Z1392 u75 75),Z5492,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u76 Z2288 76),(R Z6480 u85 85),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3380,(R Z7505 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z632,Z4979,Z632,Z632⟩,⟨(R u80 Z1651 80),(R (R Z5671 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7701,Z3596,Z3596⟩⟩,⟨⟨Z879,(R Z5122 u84 84),Z879,Z879⟩,⟨Z1879,(R Z5964 u75 75),Z1879,Z1879⟩,⟨(R u126 Z2806 126),Z6896,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4290 u90 90) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5347 u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6268,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7208 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1496,(R (R Z5520 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2344,(R Z6527 u52 52),Z2344,Z2344⟩,⟨Z3430,(R (R Z7529 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z680 80),Z5034,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u98 Z1743 98),(R (R Z5737 u63 63) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2642,Z6774,Z2642,Z2642⟩,⟨Z3649,(R Z7750 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z943,(R (R Z5178 u84 84) u114 114),Z943,Z943⟩,⟨Z1919,Z6010,Z1919,Z1919⟩,⟨(R Z2877 u127 127),Z6950,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z6022 u52 52),Z1924,Z1924⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6964,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R (R Z5357 u90 90) u114 114),Z1203,Z1203⟩,⟨Z2136,(R Z6288 u52 52),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7234 u75 75) u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4707 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),Z5534,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),(R Z6536 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z7557,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z692 80),(R Z5042 u114 114),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R u98 Z1759 98) u114 114),(R (R Z5749 u63 63) u127 127),(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,⟨Z2649,(R Z6796 u28 28),Z2649,Z2649⟩,⟨Z3671,(R (R Z7761 u28 28) u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5243,Z1077,Z1077⟩,⟨Z1977,Z6076,Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z7019,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,Z4356,Z295,Z295⟩,⟨(R u121 Z1277 121),(R (R Z5404 u90 90) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6398,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3209 126),(R (R Z7288 u52 52) u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4917 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1582,(R (R Z5571 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u107 Z2434 107),(R Z6596 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3512,(R (R Z7595 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5071 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u107 Z1805 107),Z5828,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6841 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3733,Z7850,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4170 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5297 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4430,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R (R Z5463 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6442 u52 52),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3351,(R (R Z7360 u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨Z603,Z4958,Z603,Z603⟩,⟨(R u80 Z1635 80),(R Z5632 u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2490 80),Z6672,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3564,(R Z7674 u85 85),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z828 1),(R Z5103 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1854,(R (R Z5868 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2772,(R Z6883 u52 52),Z2772,Z2772⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4239,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5330 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R Z6216 u75 75),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,Z7167,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4587 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),(R (R Z5505 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2316 u46 46),(R Z6495 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩,⟨⟨Z649,Z4995,Z649,Z649⟩,⟨(R u1 Z1674 1),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),Z6727,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,Z7723,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1895,Z5978,Z1895,Z1895⟩,⟨(R u56 Z2828 56),(R Z6910 u75 75),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z5201 u90 90),Z971,Z971⟩,⟨(R (R Z1949 u34 34) u46 46),Z6029,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u57 Z2938 57),(R Z6978 u85 85),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z267,(R (R (R Z4312 u63 63) u90 90) u127 127),Z267,Z267⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6356 u85 85),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u126 Z3197 126),(R (R Z7246 u52 52) u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4731 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),(R (R Z5541 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),(R Z6552 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,(R (R Z7568 u28 28) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5050 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u98 Z1763 98) u114 114),(R (R Z5767 u63 63) u127 127),(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,⟨Z2658,(R Z6808 u28 28),Z2658,Z2658⟩,⟨Z3689,Z7783,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4120 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5262 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6084,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),(R Z7049 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4370,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,Z6408,Z2242,Z2242⟩,⟨(R u126 Z3306 126),(R Z7320 u85 85),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4935,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1600,Z5577,Z1600,Z1600⟩,⟨Z2454,Z6636,Z2454,Z2454⟩,⟨Z3521,Z7614,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5075 u84 84) u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1823,(R (R Z5837 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2732,(R (R Z6846 u28 28) u52 52),Z2732,Z2732⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u85 85),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2023 71),Z6160,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4468 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,Z5481,Z1376,Z1376⟩,⟨Z2280,(R Z6450 u85 85),Z2280,Z2280⟩,⟨Z3357,Z7392,Z3357,Z3357⟩⟩,⟨⟨Z620,(R (R Z4965 u63 63) u127 127),Z620,Z620⟩,⟨Z1641,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1641,Z1641⟩,⟨(R u80 Z2499 80),Z6686,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3570,(R Z7688 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5109 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1858 98),Z5902,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u62 Z2781 62),Z6888,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3783⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4256 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1163 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),(R Z6232 u75 75),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7178 u28 28) u75 75),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4647 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),Z5511,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2325,Z6508,Z2325,Z2325⟩,⟨Z3415,Z7518,Z3415,Z3415⟩⟩,⟨⟨Z657,(R Z5006 u114 114),Z657,Z657⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5711 u114 114),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2584 u34 34) u52 52),Z6743,(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3618,(R Z7732 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1900,Z5988,Z1900,Z1900⟩,⟨Z2863,Z6921,Z2863,Z2863⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5216 u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u98 Z1955 98),(R Z6036 u75 75),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2942 57),(R Z6990 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z285,Z4326,Z285,Z285⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2185,(R Z6362 u28 28),Z2185,Z2185⟩,⟨(R u126 Z3201 126),(R Z7261 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z458,(R Z4907 u84 84),Z458,Z458⟩,⟨Z1555,(R (R Z5550 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u126 Z2394 126),(R (R Z6564 u28 28) u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3495,Z7584,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R Z5058 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R (R Z5782 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2662,(R Z6818 u85 85),Z2662,Z2662⟩,⟨Z3708,(R Z7796 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),Z5270,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6104 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z7082,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4382,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,Z5423,Z1341,Z1341⟩,⟨Z2259,Z6422,Z2259,Z2259⟩,⟨Z3321,(R Z7334 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),(R Z4944 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1604 u127 127),(R (R Z5607 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6652,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3531,(R Z7628 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5086 u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1841 u34 34) u52 52),(R (R Z5849 u63 63) u127 127),(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z2746,Z6865,Z2746,Z2746⟩,Z3756⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4196,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1129,(R (R Z5312 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R Z6172 u75 75),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3022 57),Z7141,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4539,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R (R Z5487 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2285,(R Z6468 u85 85),Z2285,Z2285⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩,⟨⟨Z628,(R Z4973 u114 114),Z628,Z628⟩,⟨(R u80 Z1646 80),(R (R Z5652 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2509 57),Z6708,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7693 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z864,(R Z5117 u84 84),Z864,Z864⟩,⟨Z1863,Z5958,Z1863,Z1863⟩,⟨(R u62 Z2789 62),Z6892,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4274 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1175 71),(R Z5344 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3120,(R (R Z7203 u75 75) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4671 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1479,Z5516,Z1479,Z1479⟩,⟨Z2336,Z6516,Z2336,Z2336⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5020 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5731 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6760 u75 75),Z2632,Z2632⟩,⟨Z3644,(R (R Z7739 u28 28) u52 52),Z3644,Z3644⟩⟩,⟨⟨Z940,(R Z5170 u84 84),Z940,Z940⟩,⟨Z1911,Z6004,Z1911,Z1911⟩,⟨(R Z2874 u120 120),Z6928,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z5231,Z1046,Z1046⟩,⟨Z1966,(R Z6056 u85 85),Z1966,Z1966⟩,⟨(R u57 Z2946 57),(R Z6997 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,Z4342,Z291,Z291⟩,⟨(R u57 Z1245 57),(R Z5398 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2226 107),Z6382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3205 126),(R Z7274 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4913 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1578 u63 63),Z5562,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6584,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5066 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u107 Z1793 107),Z5819,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2700,(R Z6829 u28 28),Z2700,Z2700⟩,⟨Z3725,(R Z7828 u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4147 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5287,Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6126,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4408,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,Z5427,Z1359,Z1359⟩,⟨(R u107 Z2270 107),Z6430,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,(R Z7355 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4950 u90 90),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5626 u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6664,Z2485,Z2485⟩,⟨Z3546,(R Z7639 u85 85),Z3546,Z3546⟩⟩,⟨⟨Z811,(R Z5094 u84 84),Z811,Z811⟩,⟨(R u98 Z1848 98),(R Z5858 u114 114),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2767 u85 85),(R Z6876 u52 52),(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4214,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5321 u90 90) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R (R Z6196 u28 28) u75 75),Z2052,Z2052⟩,⟨(R u121 Z3048 121),Z7158,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4562,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1393 u75 75),(R (R Z5493 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2295,(R Z6484 u85 85),Z2295,Z2295⟩,⟨Z3382,(R Z7507 u85 85),Z3382,Z3382⟩⟩,⟨⟨Z635,Z4983,Z635,Z635⟩,⟨(R u80 Z1652 80),Z5683,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2544 121),Z6717,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,(R Z7703 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z882,(R Z5125 u84 84),Z882,Z882⟩,⟨Z1885,Z5966,Z1885,Z1885⟩,⟨(R u126 Z2807 126),Z6897,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4291 u90 90) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5350 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6272,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7211 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z387,(R (R (R Z4691 u63 63) u114 114) u127 127),Z387,Z387⟩,⟨(R Z1497 u85 85),Z5521,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2345,(R Z6528 u52 52),Z2345,Z2345⟩,⟨Z3441,(R Z7537 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5035 u63 63) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u98 Z1749 98),(R Z5739 u114 114),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2643,Z6775,Z2643,Z2643⟩,⟨Z3651,(R Z7751 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z954,(R (R Z5179 u84 84) u114 114),Z954,Z954⟩,⟨Z1920,Z6012,Z1920,Z1920⟩,⟨(R u56 Z2881 56),Z6954,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35126 ok35126)
